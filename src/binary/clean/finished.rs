//! Typed implementations supplied by another crate. Register names here
//! refer to the lift, not the nominal C ABI (which LTCG frequently changes).
use super::{forward::Forward, own::Answer};
use quote::ToTokens;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use syn::{FnArg, Pat, ReturnType, Signature, Type};

pub(super) struct Boundary {
    pub kind: &'static str,
    pub signature: String,
    pub names: Vec<String>,
    pub pointers: BTreeMap<String, String>,
    pub changed: BTreeSet<String>,
    pub answer: Answer,
    pub result: Option<String>,
    pub sizes: BTreeMap<String, u32>,
}

pub(super) type Boundaries = BTreeMap<u32, Boundary>;

fn reference(ty: &Type) -> Option<(&Type, bool)> {
    if let Type::Reference(r) = ty {
        return Some((&r.elem, r.mutability.is_some()));
    }
    if let Type::Path(path) = ty {
        let p = path.path.segments.last()?;
        if p.ident == "Option"
            && let syn::PathArguments::AngleBracketed(a) = &p.arguments
            && let Some(syn::GenericArgument::Type(inner)) = a.args.first()
        {
            return reference(inner);
        }
    }
    None
}

fn text(ty: &Type) -> String {
    ty.to_token_stream().to_string().replace(' ', "")
}

impl Boundary {
    pub fn forwarding(f: &Forward) -> Self {
        let slice = format!("[{}]", f.element());
        let mut sizes = BTreeMap::new();
        if let Some(size) = f.capacity.and_then(|n| n.checked_mul(f.width)) {
            sizes.insert("esi".into(), size);
        }
        let capacity = if f.capacity.is_none() {
            "edi: u32, "
        } else {
            ""
        };
        Self {
            kind: "forward",
            signature: format!(
                "fn write(esi: &mut {slice}, {capacity}arg_1: &{slice}, arguments: A) -> &mut {slice}"
            ),
            names: f.inputs(),
            pointers: [
                ("esi".into(), slice.clone()),
                ("arg_1".into(), slice.clone()),
            ]
            .into(),
            changed: ["esi".into()].into(),
            answer: Answer::Object {
                ty: slice,
                root: "esi".into(),
                nullable: false,
            },
            result: None,
            sizes,
        }
    }

    fn replacement(signature: &str) -> Result<Self, String> {
        let sig: Signature = syn::parse_str(signature).map_err(|e| format!("{signature}: {e}"))?;
        let mut b = Self {
            kind: "replaced",
            signature: signature.to_owned(),
            names: vec![],
            pointers: BTreeMap::new(),
            changed: BTreeSet::new(),
            sizes: BTreeMap::new(),
            answer: Answer::Unit,
            result: None,
        };
        for p in &sig.inputs {
            let FnArg::Typed(p) = p else {
                return Err("use the receiver register".into());
            };
            let Pat::Ident(n) = &*p.pat else {
                return Err("expected a register or arg_N".into());
            };
            let name = n.ident.to_string();
            b.names.push(name.clone());
            if let Some((ty, mutable)) = reference(&p.ty) {
                b.pointers.insert(name.clone(), text(ty));
                if mutable {
                    b.changed.insert(name);
                }
            }
        }
        if let ReturnType::Type(_, ty) = &sig.output {
            let result = text(ty);
            b.answer = match result.as_str() {
                "()" => Answer::Unit,
                "bool" => Answer::Bool,
                _ => Answer::Word,
            };
            b.result = Some(result);
        }
        Ok(b)
    }
}

pub(super) fn read() -> Result<Boundaries, String> {
    let mut out = Boundaries::new();
    if let Some(paths) = std::env::var_os("OXIDISE_FINISHED") {
        for path in std::env::split_paths(&paths) {
            load(&path, &mut out).map_err(|e| format!("{}: {e}", path.display()))?;
        }
    }
    Ok(out)
}

fn load(path: &Path, out: &mut Boundaries) -> Result<(), String> {
    let contents = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    let mut rows = contents.lines();
    if rows.next() != Some("entry\tsignature\tevidence") {
        return Err("unknown finished table header".into());
    }
    for l in rows.filter(|l| !l.is_empty()) {
        let mut cols = l.split('\t');
        let id =
            u32::from_str_radix(cols.next().unwrap(), 16).map_err(|_| format!("bad entry: {l}"))?;
        let b = Boundary::replacement(cols.next().ok_or("missing signature")?)?;
        if cols.next().is_none_or(str::is_empty) {
            return Err("missing replacement evidence".into());
        }
        if out.insert(id, b).is_some() {
            return Err(format!("duplicate entry {id:08x}"));
        }
    }
    Ok(())
}

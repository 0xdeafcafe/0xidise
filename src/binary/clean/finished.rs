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
    pub required: BTreeSet<String>,
    pub changed: BTreeSet<String>,
    pub scalars: BTreeMap<String, String>,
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
    /// Ledger methods often operate on a private view of a larger guest
    /// object. Keep the guest layout at the adapter and the method's
    /// mutability. Two actual guest owners are never interchangeable here.
    pub fn bind_owners(
        &mut self,
        id: u32,
        inputs: &BTreeMap<(u32, String), String>,
        owners: &crate::owners::Table,
    ) {
        if self.kind != "verified" {
            return;
        }
        for (word, ty) in &mut self.pointers {
            let Some(guest) = inputs.get(&(id, word.clone())) else { continue };
            let element = super::own::element(ty).unwrap_or(ty);
            let private = element.starts_with(char::is_uppercase) || element.contains(';');
            if private && !owners.types.contains_key(element) && owners.types.contains_key(guest) {
                if let Answer::Object { ty: returned, root, .. } = &mut self.answer
                    && root == word && returned == ty
                {
                    returned.clone_from(guest);
                }
                ty.clone_from(guest);
            }
        }
    }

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
            required: ["esi".into(), "arg_1".into()].into(),
            scalars: BTreeMap::new(),
            answer: Answer::Object {
                ty: slice,
                root: "esi".into(),
                nullable: false,
            },
            result: None,
            sizes,
        }
    }

    fn scalar(&mut self, word: &str, ty: &Type) {
        let t = text(ty);
        if matches!(
            t.as_str(),
            "bool" | "u8" | "i8" | "u16" | "i16" | "i32" | "u32" | "f32"
        ) {
            self.scalars.insert(word.to_owned(), t);
        }
    }

    fn replacement(signature: &str) -> Result<Self, String> {
        let sig: Signature = syn::parse_str(signature).map_err(|e| format!("{signature}: {e}"))?;
        let mut b = Self {
            kind: "replaced",
            signature: signature.to_owned(),
            names: vec![],
            pointers: BTreeMap::new(),
            required: BTreeSet::new(),
            changed: BTreeSet::new(),
            scalars: BTreeMap::new(),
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
            b.scalar(&name, &p.ty);
            if let Some((ty, mutable)) = reference(&p.ty) {
                b.pointers.insert(name.clone(), text(ty));
                if matches!(&*p.ty, Type::Reference(_)) {
                    b.required.insert(name.clone());
                }
                if mutable {
                    b.changed.insert(name);
                }
            }
        }
        if let ReturnType::Type(_, ty) = &sig.output {
            let result = text(ty);
            b.answer = if let Some((pointee, _)) = reference(ty) {
                Answer::Object {
                    ty: text(pointee),
                    nullable: result.starts_with("Option<"),
                    root: b
                        .pointers
                        .keys()
                        .next()
                        .cloned()
                        .unwrap_or_else(|| super::closed::LENT.into()),
                }
            } else {
                match result.as_str() {
                    "()" => Answer::Unit,
                    "bool" => Answer::Bool,
                    _ => Answer::Word,
                }
            };
            if matches!(b.answer, Answer::Word) {
                b.result = Some(result);
            }
        }
        Ok(b)
    }
}

pub(super) fn read() -> Result<Boundaries, String> {
    let mut out = Boundaries::new();
    let mut adapters = Boundaries::new();
    if let Some(paths) = std::env::var_os("OXIDISE_FINISHED") {
        for path in std::env::split_paths(&paths) {
            load(&path, &mut out, &mut adapters).map_err(|e| format!("{}: {e}", path.display()))?;
        }
    }
    // A verified body can take a resolved row where the machine supplies
    // an index. An adapter describes that boundary, never a new body.
    for (id, mut adapter) in adapters {
        let body = out.get_mut(&id).ok_or_else(|| format!("{id:08x}: adapter without body"))?;
        if body.kind != "verified" || body.names != adapter.names {
            return Err(format!("{id:08x}: adapter must match the verified input words"));
        }
        adapter.kind = body.kind;
        adapter.signature = format!("{} via {}", body.signature, adapter.signature);
        *body = adapter;
    }
    Ok(out)
}

fn load(path: &Path, out: &mut Boundaries, adapters: &mut Boundaries) -> Result<(), String> {
    let contents = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    let mut rows = contents.lines();
    let header = rows.next();
    if header.is_some_and(|s| s.starts_with("address\tname\towner\tfile\tstatus\treplay\tcases\t"))
    {
        return ledger(path, rows, out);
    }
    let out = match header {
        Some("entry\tsignature\tevidence") => out,
        Some("entry\tadapter\tevidence") => adapters,
        _ => return Err("unknown finished table header".into()),
    };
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
fn ledger(path: &Path, rows: std::str::Lines<'_>, out: &mut Boundaries) -> Result<(), String> {
    let mut files = BTreeMap::new();
    for row in rows {
        let c: Vec<_> = row.split('\t').collect();
        if c.get(4..6) != Some(&["written", "equal"][..]) {
            continue;
        }
        let count = c.get(6).and_then(|v| v.split_once('/'));
        if !count.is_some_and(|(x, y)| x == y && x.parse::<usize>().is_ok_and(|n| n > 0)) {
            return Err(format!("{}: equal without matching cases", c[0]));
        }
        let id = u32::from_str_radix(c[0], 16).map_err(|_| format!("bad entry {}", c[0]))?;
        let file = path.with_file_name(c[3]);
        if !files.contains_key(&file) {
            let code =
                std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
            files.insert(file.clone(), code);
        }
        let code = &files[&file];
        let marker = format!("// original {:08x}:", id);
        let (prefix, tail) = code
            .split_once(&marker)
            .ok_or_else(|| format!("{id:08x}: no source marker in {}", c[3]))?;
        let owner = prefix
            .lines()
            .rev()
            .find_map(|s| {
                s.strip_prefix("impl ")
                    .or_else(|| s.strip_prefix("impl<")?.split_once("> ").map(|p| p.1))
            })
            .and_then(|s| s.split_whitespace().next());
        if owner.map(|o| o.split('<').next().unwrap()) != Some(c[2]) {
            return Err(format!(
                "{id:08x}: {} expected impl {}, got {owner:?}",
                c[3], c[2]
            ));
        }
        let (comment, tail) = tail.split_once("pub fn ").ok_or("no method")?;
        let roles = comment.replace("//", " ");
        let (inputs, returned) = roles
            .split_once("->")
            .ok_or_else(|| format!("{id:08x}: missing replay roles"))?;
        let (head, _) = tail.split_once('{').ok_or("missing method body")?;
        let signature = format!(
            "fn {}",
            head.split_whitespace().collect::<Vec<_>>().join(" ")
        );
        let sig: Signature =
            syn::parse_str(&signature).map_err(|e| format!("{id:08x}: {signature}: {e}"))?;
        if sig.ident != c[1].split('<').next().unwrap() {
            return Err(format!(
                "{id:08x}: ledger names {} but source has {}",
                c[1], sig.ident
            ));
        }
        let mut b = Boundary::replacement("fn method()")?;
        b.kind = "verified";
        b.signature = format!("{}::{signature}", c[2]);
        let result = match &sig.output {
            ReturnType::Type(_, ty) => Some(&**ty),
            _ => None,
        };
        let mut aliases = Vec::new();
        let mut roles = BTreeMap::new();
        for pair in inputs.split(',').map(str::trim).filter(|s| !s.is_empty()) {
            let Some((word, role)) = pair.split_once('=') else {
                return Err(format!("{id:08x}: bad binding {pair}"));
            };
            if word.starts_with("0x") || word == "stack" || role == "any" {
                continue;
            }
            let word = word.trim().to_owned();
            roles.insert(role, word.clone());
            b.names.push(word.clone());
            let mut reference_type = None;
            let mut required = false;
            for p in &sig.inputs {
                match p {
                    FnArg::Receiver(r) if role == "self" => {
                        let mutable = matches!(r.kind, syn::ReceiverKind::Reference(_, _, Some(_)));
                        reference_type = Some((c[2].to_owned(), mutable));
                        required = true;
                        aliases.push(word.clone());
                    }
                    FnArg::Typed(p) if matches!(&*p.pat,Pat::Ident(n) if n.ident==role) => {
                        b.scalar(&word, &p.ty);
                        required = matches!(&*p.ty, Type::Reference(_));
                        reference_type =
                            reference(&p.ty).map(|(ty, m)| (text(ty).replace("Self", c[2]), m));
                    }
                    _ => {}
                }
            }
            if returned.trim() == format!("*{word}=own") {
                reference_type = result.map(|t| (text(t).replace("Self", c[2]), true));
                required = true;
            }
            if let Some((ty, mutable)) = reference_type {
                b.scalars.remove(&word);
                if required {
                    b.required.insert(word.clone());
                }
                b.pointers.insert(word.clone(), ty);
                if mutable {
                    b.changed.insert(word);
                }
            }
        }
        let returned = returned.trim();
        b.answer = match returned {
            "nothing" => Answer::Unit,
            "self" if aliases.len() == 1 => Answer::Object {
                ty: c[2].into(),
                root: aliases[0].clone(),
                nullable: false,
            },
            "own" if result.is_none() => Answer::Unit,
            "own" if result.is_some_and(|t| text(t) == "bool") => Answer::Bool,
            "own"
                if let Some(t) = result
                    && let Some((ty, _)) = reference(t) =>
            {
                let root = aliases
                    .first()
                    .cloned()
                    .unwrap_or_else(|| super::closed::LENT.into());
                Answer::Object {
                    ty: text(ty).replace("Self", c[2]),
                    root,
                    nullable: text(t).starts_with("Option<"),
                }
            }
            key if roles
                .get(key)
                .is_some_and(|word| b.pointers.contains_key(word)) =>
            {
                let root = roles[key].clone();
                Answer::Object {
                    ty: b.pointers[&root].clone(),
                    root,
                    nullable: false,
                }
            }
            // A labelled bundle returns its first value normally, followed
            // by the register outputs in the order of the lifted call.
            _ if let Some(Type::Tuple(tuple)) = result
                && tuple.elems.len() > 1
                && !returned.is_empty() =>
            {
                match text(&tuple.elems[0]).as_str() {
                    "bool" => Answer::Bool,
                    "u32" | "i32" => Answer::Word,
                    _ => return Err(format!("{id:08x}: unsupported primary result")),
                }
            }
            "own" => {
                b.result = result.map(text);
                Answer::Word
            }
            out if out.starts_with('*') && out.ends_with("=own") => Answer::Unit,
            _ => return Err(format!("{id:08x}: unrecognized result {returned}")),
        };
        if out.insert(id, b).is_some() {
            return Err(format!("duplicate entry {id:08x}"));
        }
    }
    Ok(())
}

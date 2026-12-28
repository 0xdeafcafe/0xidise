//! Which owners have virtual methods, and which function each one leads to.
//!
//! A place in the table of functions that has one implementation is no choice
//! at all: a call through it is a plain call of that function. Only what is
//! left goes in a trait. The tables show the implementation if the type itself
//! has one function of that name, in `places.tsv` or in the symbols.

// before-save
use super::Binding;
use super::own;
use crate::binary::methods::held::TABLES_OWNER;
use crate::binary::methods::{IMPORTS_OWNER, Method};
use crate::signatures::{Place, Shape, Table, snake};
use std::collections::{BTreeMap, BTreeSet};
use syn::visit_mut::{self, VisitMut};
use syn::{Expr, ExprMethodCall, GenericArgument, parse_quote};

/// Place in the table and owner to the only function there.
pub(super) type Direct = BTreeMap<(u32, String), u32>;

/// The field that holds the virtual methods, in place of the table's address.
pub(super) const METHODS: &str = "methods";
/// What the name of their trait ends with.
pub(super) const INTERFACE: &str = "Methods";

/// The trait with the virtual methods of an owner that is a struct.
pub(super) fn interface(ty: &str) -> String {
    format!("{ty}{INTERFACE}")
}

#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Virtuals {
    /// Owners with virtual methods that have fields or functions too.
    pub split: BTreeSet<String>,
    /// Candidates for a methods field, with no single implementation for
    /// at least one method.
    pub boxes: BTreeSet<String>,
    /// Owners that are nothing but their virtual methods.
    pub traits: BTreeSet<String>,
    pub direct: Direct,
    /// Name and type of every argument of the methods that stay virtual.
    pub arguments: BTreeMap<(u32, String), Vec<(String, String)>>,
    /// Only names supplied explicitly, for use as naming evidence.
    pub argument_names: BTreeMap<(u32, String), Vec<Option<String>>>,
}

/// The functions of each type, by owner and name.
pub(super) type Functions = BTreeMap<(String, String), BTreeSet<u32>>;

// end before-save
/// Keep the resolved table entry on a call until the final bodies are known.
/// The marker occupies the call's otherwise unused generic arguments.
pub(super) fn call(receiver: &Expr, m: &Method, slot: u32, args: &[Expr]) -> Expr {
    let owner = super::surface::ident(&m.owner);
    let method = super::surface::ident(&m.name);
    parse_quote!(#receiver.#method::<__oxidise_virtual<#owner, #slot>>(#(#args),*))
}

pub(super) fn entry(m: &ExprMethodCall) -> Option<(u32, String)> {
    let GenericArgument::Type(syn::Type::Path(mark)) = m.turbofish.as_ref()?.args.first()? else {
        return None;
    };
    let mark = mark.path.segments.last()?;
    if mark.ident != "__oxidise_virtual" {
        return None;
    }
    let syn::PathArguments::AngleBracketed(entry) = &mark.arguments else {
        return None;
    };
    let GenericArgument::Type(syn::Type::Path(owner)) = entry.args.first()? else {
        return None;
    };
    let GenericArgument::Const(Expr::Lit(slot)) = entry.args.last()? else {
        return None;
    };
    let syn::Lit::Int(slot) = &slot.lit else {
        return None;
    };
    let owner = owner.path.get_ident()?.to_string();
    Some((slot.base10_parse().ok()?, owner))
}

/// Remove the markers and keep boxes only for owners called in these bodies.
pub(super) fn retain_called<'a>(
    boxes: &mut BTreeSet<String>,
    blocks: impl IntoIterator<Item = &'a mut syn::Block>,
) {
    struct Calls(BTreeSet<String>);
    impl VisitMut for Calls {
        fn visit_expr_method_call_mut(&mut self, m: &mut ExprMethodCall) {
            if let Some((_, owner)) = entry(m) {
                self.0.insert(owner);
                m.turbofish = None;
            }
            visit_mut::visit_expr_method_call_mut(self, m);
        }
    }
    let mut calls = Calls(BTreeSet::new());
    for block in blocks {
        calls.visit_block_mut(block);
    }
    boxes.retain(|owner| calls.0.contains(owner));
}

// before-save
fn functions(binding: &Binding, signatures: Option<&Table>) -> Functions {
    let mut out = Functions::new();
    for (&id, p) in &binding.tree.places {
        if !p.owner.is_empty() {
            let key = (p.owner.clone(), snake(&p.name));
            out.entry(key).or_default().insert(id);
        }
    }
    let owners = &binding.owners;
    for (&id, c) in signatures.iter().flat_map(|t| &t.contracts) {
        if c.class.is_none() || c.is_static || c.constructs {
            continue;
        }
        let Some((class, name)) = c.original.rsplit_once("::") else {
            continue;
        };
        let last = class.rsplit("::").next().unwrap_or(class);
        let owner = owners.originals.get(class);
        let owner = owner.or_else(|| owners.originals.get(last)).cloned();
        let known = || owners.types.contains_key(last).then(|| last.to_owned());
        if let Some(owner) = owner.or_else(known) {
            out.entry((owner, snake(name))).or_default().insert(id);
        }
    }
    out
}

// end before-save
/// What the tables say about a stack argument of one function: its name, and
/// whether it is a signed word.
fn argument(
    binding: &Binding,
    signatures: Option<&Table>,
    id: u32,
    word: u32,
) -> (Option<String>, bool, bool) {
    let input = (id, format!("arg_{word}"));
    let contract = signatures.and_then(|t| t.contracts.get(&id));
    let declared = binding.names.get(&input);
    let name = declared
        .cloned()
        .or_else(|| contract?.typed_words().remove(&word))
        .or_else(|| {
            let ty = binding.inputs.get(&input)?;
            Some(own::snake(own::element(ty).unwrap_or(ty)))
        });
    let mut parameters = contract.iter().flat_map(|c| &c.parameters);
    let signed = parameters.any(|p| {
        let word = p.place == Place::Stack(word);
        word && matches!(
            p.shape,
            Shape::Integer {
                bits: 32,
                signed: true
            }
        )
    });
    (name.map(|n| snake(&n)), signed, declared.is_some())
}

type Arguments = (Vec<(String, String)>, Vec<Option<String>>);

/// The arguments of a method that stays virtual. What every function of that
/// name says about one is taken over.
fn arguments(
    binding: &Binding,
    signatures: Option<&Table>,
    functions: &Functions,
    traits: &BTreeSet<String>,
    m: &Method,
) -> Arguments {
    if !m.parameters.is_empty() {
        return m
            .parameters
            .iter()
            .map(|(name, ty)| {
                let ty = parameter_type(binding, traits, ty);
                ((name.clone(), ty), Some(name.clone()))
            })
            .unzip();
    }
    let name = snake(&m.name);
    let own = functions.get(&(m.owner.clone(), name.clone()));
    let all: BTreeSet<u32> = match own {
        _ if [IMPORTS_OWNER, TABLES_OWNER].contains(&&*m.owner) => BTreeSet::new(),
        Some(own) => own.clone(),
        None => (functions.iter().filter(|((_, n), _)| *n == name))
            .flat_map(|(_, ids)| ids.iter().copied())
            .collect(),
    };
    let mut taken = BTreeSet::from(["self".to_owned()]);
    let one = |word: u32| {
        let said: Vec<_> = (all.iter())
            .map(|&id| argument(binding, signatures, id, word))
            .collect();
        let names: BTreeSet<_> = said
            .iter()
            .filter_map(|(name, _, _)| name.clone())
            .collect();
        let name = match names.first() {
            Some(name) if names.len() == 1 && syn::parse_str::<syn::Ident>(name).is_ok() => {
                name.clone()
            }
            _ if m.arguments == 1 => "argument".to_owned(),
            _ => format!("argument_{word}"),
        };
        let mut free = name.clone();
        let mut n = 2;
        while !taken.insert(free.clone()) {
            free = format!("{name}_{n}");
            n += 1;
        }
        let signed = !said.is_empty() && said.iter().all(|(_, signed, _)| *signed);
        let declared = said
            .iter()
            .any(|(said, _, explicit)| *explicit && said.as_ref() == Some(&name));
        (
            (free, if signed { "i32" } else { "u32" }.to_owned()),
            declared.then_some(name),
        )
    };
    (1..=m.arguments).map(one).unzip()
}

fn parameter_type(binding: &Binding, traits: &BTreeSet<String>, ty: &str) -> String {
    let (owner, mutable) = if let Some(owner) = ty.strip_prefix("*mut ") {
        (owner, true)
    } else if let Some(owner) = ty.strip_prefix("*const ") {
        (owner, false)
    } else if let Some(reference) = reference(ty) {
        reference
    } else {
        let owner = ty.strip_suffix('*').unwrap_or(ty).trim();
        let owner = owner.strip_prefix("const ").unwrap_or(owner);
        (owner.strip_suffix(" const").unwrap_or(owner), false)
    };
    let owners = &binding.owners;
    let owner = owner.trim();
    let owner = if owners.types.contains_key(owner) {
        owner
    } else {
        owners.originals.get(owner).map_or(owner, String::as_str)
    };
    if ty.is_empty() || traits.contains(owner) {
        "u32".into()
    } else if owners.types.contains_key(owner) {
        let by = if mutable { "&mut " } else { "&" };
        format!("{by}{owner}")
    } else {
        ty.into()
    }
}

pub(super) fn reference(ty: &str) -> Option<(&str, bool)> {
    let inner = ty.strip_prefix('&')?;
    Some(match inner.strip_prefix("mut ") {
        Some(owner) => (owner, true),
        None => (inner, false),
    })
}

// before-save
/// Classify owners and find virtual methods that can call a single body.
pub(super) fn classify(
    binding: &Binding,
    signatures: Option<&Table>,
) -> Result<(Virtuals, Functions), String> {
    let mut out = Virtuals::default();
    if binding.methods.is_empty() {
        return Ok((out, Functions::new()));
    }
    let functions = functions(binding, signatures);
    let all: BTreeSet<&String> = binding.methods.values().map(|m| &m.owner).collect();
    for ty in all {
        // The word that holds the address of the table is no field. One that
        // holds a function is.
        let table = |f: &&crate::owners::Field| {
            // A generated field with no name of its own that lies in that word is
            // a guess about the table word, not a field.
            f.offset < 4
                && ((f.offset, f.width) == (0, 4) || super::unnamed::index(&f.name).is_some())
                && binding.callbacks.field(ty, &f.name).is_none()
        };
        let owner = binding.owners.types.get(ty);
        let fields = owner.map_or(&[][..], |o| &o.fields).iter();
        let fields: Vec<_> = fields
            .filter(|f| !table(f) && !f.name.starts_with("pad_"))
            .collect();
        let has = functions.keys().any(|(owner, _)| owner == ty);
        // These have a form of their own.
        let other = ty == IMPORTS_OWNER
            || ty == TABLES_OWNER
            || binding.variants.contains_key(ty)
            || binding.globals.iter().any(|g| g.owner == *ty);
        if other || fields.is_empty() && !has {
            out.traits.insert(ty.clone());
            continue;
        }
        let own: Vec<_> = (binding.methods.iter())
            .filter(|(_, m)| m.owner == *ty)
            .collect();
        let direct: Direct = (own.iter())
            .filter_map(|(key, m)| {
                let found = functions.get(&(ty.clone(), snake(&m.name)))?;
                let one = found.first().filter(|_| found.len() == 1)?;
                Some(((*key).clone(), *one))
            })
            .collect();
        let open = direct.len() < own.len();
        let first = fields.iter().find(|f| f.offset < 4);
        let why = if let Some(f) = first {
            let name = binding.unnamed.original(&f.name);
            format!("its field `{name}` is where the table's address is")
        } else if open && fields.iter().any(|f| f.name == METHODS) {
            format!("it has another field `{METHODS}`")
        } else if open
            && (binding.owners.types.contains_key(&interface(ty))
                || binding.callbacks.named(&interface(ty)).is_some())
        {
            format!("{} is another type", interface(ty))
        } else {
            out.split.insert(ty.clone());
            if open {
                out.boxes.insert(ty.clone());
            }
            out.direct.extend(direct);
            continue;
        };
        if binding.tree.places.values().any(|p| p.owner == *ty) {
            return Err(format!("{ty} has functions and virtual methods, but {why}"));
        }
        // What uses its fields is refused.
        out.traits.insert(ty.clone());
    }
    Ok((out, functions))
}

// end before-save
/// Add the surface types and names of virtual arguments for export.
pub(super) fn settle(binding: &Binding, signatures: Option<&Table>) -> Result<Virtuals, String> {
    let (mut out, functions) = classify(binding, signatures)?;
    for (key, m) in &binding.methods {
        if !out.direct.contains_key(key) {
            let (arguments, names) = arguments(binding, signatures, &functions, &out.traits, m);
            out.arguments.insert(key.clone(), arguments);
            out.argument_names.insert(key.clone(), names);
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::super::Export;
    use super::super::closed::Closed;
    use super::super::group::{self, Around};
    use super::super::locals::{LOCALS, Local, Use};
    use super::super::tree::Tree;
    use super::*;
    use crate::binary::methods::BASE;

    mod replay {
        include!("replay/virtual_arguments.rs");
    }

    const OWNERS: &str = "type\toriginal\tsize\tcrate\tside\tsource\nDoor\tdoor\t8\ta\tb\tt\n";
    const FIELDS: &str =
        "type\tfield\toffset\twidth\trust_type\tpointee\tsource\nDoor\tstate\t4\t4\tu32\t\tt\n";
    const METHODS: &str =
        "owner\tslot\tname\targuments\tresult\nDoor\t4\tcheck\t2\tu32\nDoor\t8\tclose\t0\t\n";

    fn binding(places: &str) -> Binding {
        let places = format!("entry\tfile\towner\tname\n{places}");
        Binding {
            owners: crate::owners::Table::from_tsv(OWNERS, FIELDS).unwrap(),
            methods: crate::binary::methods::from_tsv(METHODS).unwrap(),
            tree: Tree::from_tsv(&places, "", "", "").unwrap(),
            ..Binding::default()
        }
    }

    fn write(binding: &Binding, sources: &[(u32, &str, String)], extra: &[u32]) -> Export {
        let export = export(binding, sources, extra, &BTreeMap::new());
        assert!(export.refused.is_empty(), "{:?}", export.refused);
        export
    }

    fn export(
        binding: &Binding,
        sources: &[(u32, &str, String)],
        extra: &[u32],
        locals: &BTreeMap<u32, Vec<Local>>,
    ) -> Export {
        let homes = sources
            .iter()
            .map(|(id, name, _)| (*id, ("hall".into(), (*name).into())));
        let sources = sources
            .iter()
            .map(|(id, name, source)| (*id, (*name, source.as_str())))
            .collect();
        let around = Around {
            signatures: None,
            image: None,
            homes: &homes.collect(),
            program: &BTreeMap::new(),
            results: &BTreeMap::new(),
            locals,
            extra: &extra.iter().copied().collect(),
            edx_eax: &BTreeSet::new(),
        };
        let closed = Closed::default();
        let mut export = Export::default();
        group::group(binding, &closed, &sources, &around, &mut export).unwrap();
        export
    }

    fn file<'a>(export: &'a Export, path: &str) -> &'a str {
        let (_, text) = export.extra.iter().find(|(name, _)| name == path).unwrap();
        text
    }

    #[test]
    fn a_plain_call_of_the_same_name_needs_no_methods_field() {
        let b = binding("");
        let close = &b.methods[&(8, "Door".into())];
        let close = call(&parse_quote!(door.methods), close, 8, &[]);
        let mut block = parse_quote!({ #close; hatch.close(); });
        let mut boxes = BTreeSet::from(["Door".into(), "Hatch".into()]);
        retain_called(&mut boxes, [&mut block]);
        assert_eq!(boxes, BTreeSet::from(["Door".into()]));
        let expected: syn::Block = parse_quote!({ door.methods.close(); hatch.close(); });
        assert_eq!(super::super::flow::text(&block), super::super::flow::text(&expected));
    }

    #[test]
    fn only_a_written_call_leaves_a_methods_field() {
        let mut b = binding("");
        for id in [1, 2] {
            b.inputs.insert((id, "door".into()), "Door".into());
        }
        let state = "pub fn lifted_state<E>(door: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {
            let state = memory.read(door.wrapping_add(4u32), 4u32)?;
            Ok(state)
        }";
        let mark = BASE + 8 * 16 + 15;
        let shut = format!("pub fn lifted_shut<E>(door: u32, memory: &mut impl Memory<Error = E>) -> Result<(), E> {{
            let _ = memory.read(door.wrapping_add({mark}u32), 4u32)?;
            Ok(())
        }}");
        let sources = [(1, "state", state.into()), (2, "shut", shut)];
        let idle = write(&b, &sources, &[2]);
        assert_eq!(idle.functions.len(), 1);
        let owners = file(&idle, "src/owners.rs");
        assert!(owners.contains("pub struct Door {\npub state: u32,"), "{owners}");
        for path in ["src/owners.rs", "replay/src/owners.rs", "replay/src/main.rs"] {
            assert!(!file(&idle, path).contains("DoorMethods"), "{path}");
        }

        let active = write(&b, &sources, &[]);
        assert_eq!(active.functions.len(), 2);
        let owners = file(&active, "src/owners.rs");
        assert!(owners.contains("pub methods: Box<dyn DoorMethods>"), "{owners}");
        assert!(owners.contains("fn close(&mut self);"), "{owners}");
        assert!(owners.contains("fn check(&mut self, argument_1: u32, argument_2: u32) -> u32;"));
        assert!(file(&active, "replay/src/main.rs").contains("Box::new(MockDoorMethods"));
        let f = active.functions.iter().find(|f| f.entry == 2).unwrap();
        let source = f.source.replace(char::is_whitespace, "");
        assert!(source.contains(".methods.close()"), "{source}");
        assert!(!source.contains("__oxidise_virtual"), "{source}");
    }

    #[test]
    fn an_object_argument_is_borrowed_and_replayed_by_its_address() {
        let mut b = binding("");
        let owners = format!("{OWNERS}Latch\tlatch\t4\ta\tb\tt\nSpool\tspool\t4\ta\tb\tt\n");
        let fields = format!("{FIELDS}Latch\tstate\t0\t4\tu32\t\tt\nSpool\tline\t0\t4\tu32\t\tt\n");
        b.owners = crate::owners::Table::from_tsv(&owners, &fields).unwrap();
        let methods = "owner\tslot\tname\targuments\tresult\tparameters
Door\t4\tcheck\t2\tu32\tlatch: Latch, spool: *mut Spool
Door\t8\tclose\t0\t\t
";
        b.methods = crate::binary::methods::from_tsv(methods).unwrap();
        b.inputs.insert((1, "door".into()), "Door".into());
        let mark = BASE + 4 * 16;
        let source = format!("pub fn lifted_inspect<E>(door: u32, x: u32, y: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {{
            memory.write(door.wrapping_add({mark}u32), 4u32, x)?;
            memory.write(door.wrapping_add({}u32), 4u32, y)?;
            let result = memory.read(door.wrapping_add({}u32), 4u32)?;
            Ok(result)
        }}", mark + 1, mark + 15);
        let export = write(&b, &[(1, "inspect", source)], &[]);
        let sig = "fn check(&mut self, latch: &Latch, spool: &mut Spool) -> u32";
        assert!(file(&export, "src/owners.rs").contains(sig));
        let f = &export.functions[0];
        assert!(f.signature.contains(": &Latch") && f.signature.contains(": &mut Spool"));
        assert!(f.source.replace(char::is_whitespace, "").contains(".methods.check("));
        let replay = file(&export, "replay/src/main.rs");
        syn::parse_file(replay).unwrap();
        assert!(replay.contains(sig));
        assert!(replay.contains("Verdict::UnrecordedVirtualArgument"));
        assert!(replay.contains("virtual_arguments::word(latch)"));
        assert!(replay.contains("virtual_arguments::word(spool)"));
        assert!(replay.contains("m.placed.insert(place(self), at);"));
    }

    #[test]
    fn a_wrong_object_keeps_its_own_address_and_a_copy_fails_lookup() {
        #[derive(Clone, Copy)]
        struct Latch(u32);
        let (expected, wrong) = (Latch(7), Latch(7));
        replay::start(&[(replay::place(&expected), 16), (replay::place(&wrong), 32)].into());
        assert_eq!(expected.0, wrong.0);
        assert_ne!(replay::word(&wrong), replay::word(&expected));

        let copy = expected;
        let why = std::panic::catch_unwind(|| replay::word(&copy)).unwrap_err();
        assert!(why.is::<replay::UnrecordedArgument>());
    }

    #[test]
    fn a_stack_local_keeps_its_address_through_a_call() {
        let mut b = binding("");
        let owners = format!("{OWNERS}Latch\tlatch\t4\ta\tb\tt\n");
        let fields = format!("{FIELDS}Latch\tstate\t0\t4\tu32\t\tt\n");
        b.owners = crate::owners::Table::from_tsv(&owners, &fields).unwrap();
        let check = b.methods.get_mut(&(4, "Door".into())).unwrap();
        check.arguments = 1;
        check.parameters = vec![("latch".into(), "Latch".into())];
        b.inputs.insert((1, "door".into()), "Door".into());
        b.inputs.insert((2, "door".into()), "Door".into());
        b.inputs.insert((2, "latch".into()), "Latch".into());
        b.inputs.insert((3, "door".into()), "Door".into());
        let local = Local {
            name: "local_1".into(),
            address: LOCALS,
            bytes: 4,
            width: 4,
            uses: vec![Use {
                offset: 0,
                callee: 2,
                input: "latch".into(),
                bytes: 4,
            }],
        };
        let next = LOCALS + 16;
        let copy = Local { address: next, ..local.clone() };
        let locals = [(1, vec![local]), (3, vec![copy])].into();
        let mark = BASE + 4 * 16;
        let caller = format!("pub fn lifted_from_frame<E>(door: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {{
            let result = lifted_inspect(door, {LOCALS}u32, memory)?;
            Ok(result)
        }}");
        let callee = format!("pub fn lifted_inspect<E>(door: u32, latch: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {{
            memory.write(door.wrapping_add({mark}u32), 4u32, latch)?;
            let result = memory.read(door.wrapping_add({}u32), 4u32)?;
            Ok(result)
        }}", mark + 15);
        let duplicate = caller
            .replace("lifted_from_frame", "lifted_twice")
            .replace(&format!("{LOCALS}u32"), &format!("{next}u32"));
        let sources = [
            (1, "from_frame", caller),
            (2, "inspect", callee),
            (3, "twice", duplicate),
        ];
        let export = export(&b, &sources, &[], &locals);
        assert!(export.refused.is_empty(), "{:?}", export.refused);
        let f = export.functions.iter().find(|f| f.entry == 1).unwrap();
        assert!(f.source.contains("cleared"));
        assert!(!f.source.contains("__oxidise_address"));
        let replay = file(&export, "replay/src/from_frame.rs").replace(char::is_whitespace, "");
        assert!(replay.contains("crate::virtual_arguments::local(&"), "{replay}");
        assert!(replay.contains(&format!("frame_address({LOCALS}u32)")), "{replay}");
        assert!(!replay.contains("__oxidise_address"));
        let duplicate = export.functions.iter().find(|f| f.entry == 3).unwrap();
        assert!(duplicate.source.replace(char::is_whitespace, "").contains("{from_frame(door)}"));
        let replay = file(&export, "replay/src/twice.rs").replace(char::is_whitespace, "");
        assert!(replay.contains(&format!("alias_frame(&[({LOCALS}u32,{next}u32)])")), "{replay}");

        replay::start(&Default::default());
        let latch = 7u32;
        let alias = replay::alias_frame(&[(LOCALS, LOCALS + 16)]);
        let local = replay::local(&latch, replay::frame_address(LOCALS));
        assert_eq!(replay::word(&latch), next);
        drop(local);
        drop(alias);
        assert_eq!(replay::frame_address(LOCALS), LOCALS);
        let why = std::panic::catch_unwind(|| replay::word(&latch)).unwrap_err();
        assert!(why.is::<replay::UnrecordedArgument>());
    }

    #[test]
    fn replay_compares_a_byte_row_written_by_two_callees() {
        let caller = format!(
            "pub fn lifted_shape<E>(memory: &mut impl Memory<Error = E>) -> Result<u32, E> {{
                let _ = lifted_stamp({LOCALS}u32, memory)?;
                let _ = lifted_trim({LOCALS}u32, memory)?;
                Ok(0u32)
            }}"
        );
        let stamp = "pub fn lifted_stamp<E>(row: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {
            memory.write(row.wrapping_add(5u32), 1u32, 7u32)?;
            Ok(0u32)
        }";
        let trim = "pub fn lifted_trim<E>(row: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {
            memory.write(row, 1u32, 9u32)?;
            Ok(0u32)
        }";
        let uses = [(2, 6), (3, 1)].map(|(callee, bytes)| Use {
            offset: 0,
            callee,
            input: "row".into(),
            bytes,
        });
        let local = Local {
            name: "local_1".into(),
            address: LOCALS,
            bytes: 6,
            width: 1,
            uses: uses.into(),
        };
        let sources = [
            (1, "shape", caller),
            (2, "stamp", stamp.into()),
            (3, "trim", trim.into()),
        ];
        let out = export(
            &Binding::default(),
            &sources,
            &[],
            &[(1, vec![local])].into(),
        );
        assert!(out.refused.is_empty(), "{:?}", out.refused);
        let clean = &out.functions.iter().find(|f| f.entry == 1).unwrap().source;
        let clean = clean.replace(char::is_whitespace, "");
        assert!(
            clean.contains("[0u8;6]") && clean.matches("&mut").count() == 2,
            "{clean}"
        );
        assert!(!clean.contains("observe_local"), "{clean}");
        let typed = file(&out, "replay/src/shape.rs");
        let lifted = file(&out, "replay/lifted/src/lib.rs");
        syn::parse_file(typed).unwrap();
        syn::parse_file(lifted).unwrap();
        let typed = typed.replace(char::is_whitespace, "");
        let lifted = lifted.replace(char::is_whitespace, "");
        assert!(typed.contains("crate::observe_local("), "{typed}");
        assert!(lifted.contains("memory.observe_local("), "{lifted}");
        assert!(file(&out, "replay/src/main.rs").contains("self.local_results.get(at)"));
    }

    #[test]
    fn a_direct_result_keeps_its_owner_borrowed_at_a_virtual_call() {
        let mut b = binding("");
        let owners = format!("{OWNERS}Latch\tlatch\t4\ta\tb\tt\n");
        let fields = FIELDS.replace("state\t4\t4\tu32", "latch\t4\t4\tLatch");
        b.owners = crate::owners::Table::from_tsv(&owners, &fields).unwrap();
        let address = 0x46_0000u32;
        let globals = format!(
            "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n{address:08x}\t8\tHouse\tdoor\tscalar\t\t\tDoor\tt\n"
        );
        b.globals = super::super::bind::globals(&globals).unwrap();
        let check = b.methods.get_mut(&(4, "Door".into())).unwrap();
        check.arguments = 1;
        check.parameters = vec![("latch".into(), "Latch".into())];
        let mark = BASE + address + 4 * 16;
        let caller = format!(
            "pub fn lifted_inspect<E>(memory: &mut impl Memory<Error = E>) -> Result<u32, E> {{
                let latch = lifted_find(memory)?;
                memory.write({mark}u32, 4u32, latch)?;
                let result = memory.read({}u32, 4u32)?;
                Ok(result)
            }}", mark + 15
        );
        let find = format!(
            "pub fn lifted_find<E>(memory: &mut impl Memory<Error = E>) -> Result<u32, E> {{ Ok({}u32) }}",
            address + 4
        );
        let sources = [(1, "inspect", caller), (2, "find", find)];
        let export = export(&b, &sources, &[], &BTreeMap::new());
        assert_eq!(export.refused[&1], "passes overlapping borrows to Door::check");
        assert!(export.functions.iter().any(|f| f.entry == 2));
    }

    #[test]
    fn overlapping_virtual_borrows_are_refused() {
        let mut b = binding("");
        b.inputs.insert((1, "door".into()), "Door".into());
        let mark = BASE + 4 * 16;
        let source = |first: &str, second: &str| format!(
            "pub fn lifted_check<E>(door: u32, other: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {{
                memory.write(door.wrapping_add({mark}u32), 4u32, {first})?;
                memory.write(door.wrapping_add({}u32), 4u32, {second})?;
                let result = memory.read(door.wrapping_add({}u32), 4u32)?;
                Ok(result)
            }}", mark + 1, mark + 15
        );
        for (parameters, first, second) in [
            (["Door", "u32"], "door", "other"),
            (["Door", "*mut Door"], "other", "other"),
            (["*mut Door", "*mut Door"], "other", "other"),
        ] {
            let check = b.methods.get_mut(&(4, "Door".into())).unwrap();
            check.parameters = ["first", "second"]
                .into_iter()
                .zip(parameters)
                .map(|(name, ty)| (name.into(), ty.into()))
                .collect();
            let export = export(&b, &[(1, "check", source(first, second))], &[], &BTreeMap::new());
            assert!(export.functions.is_empty());
            assert_eq!(export.refused[&1], "passes overlapping borrows to Door::check");
        }
    }

    #[test]
    fn a_trait_only_parameter_keeps_its_word() {
        let mut b = binding("");
        let owners = format!("{OWNERS}Bell\tbell\t4\ta\tb\tt\n");
        b.owners = crate::owners::Table::from_tsv(&owners, FIELDS).unwrap();
        let methods = "owner\tslot\tname\targuments\tresult\tparameters
Door\t4\tcheck\t1\tu32\tbell: *const Bell
Bell\t8\tring\t0\t\t
";
        b.methods = crate::binary::methods::from_tsv(methods).unwrap();
        let found = settle(&b, None).unwrap();
        assert!(found.traits.contains("Bell"));
        assert_eq!(
            found.arguments[&(4, "Door".into())],
            [("bell".to_owned(), "u32".to_owned())]
        );
    }

    #[test]
    fn a_place_with_one_function_of_the_type_is_no_choice() {
        let door = || BTreeSet::from(["Door".to_owned()]);
        let key = |slot: u32| (slot, "Door".to_owned());
        let some = settle(&binding("00000001\thall\tDoor\tcheck\n"), None).unwrap();
        assert_eq!(some.direct, [(key(4), 1)].into());
        assert_eq!((some.split, some.boxes), (door(), door()));
        assert_eq!(some.arguments.keys().collect::<Vec<_>>(), [&key(8)]);
        let both = "00000001\thall\tDoor\tcheck\n00000002\thall\tDoor\tclose\n";
        let all = settle(&binding(both), None).unwrap();
        assert_eq!(all.direct, [(key(4), 1), (key(8), 2)].into());
        assert!(all.split == door() && all.boxes.is_empty() && all.arguments.is_empty());
        // Another type's function, or a second one of the name, says nothing.
        let other = settle(&binding("00000001\thall\tGate\tcheck\n"), None).unwrap();
        assert!(other.direct.is_empty());
        let twice = "00000001\thall\tDoor\tcheck\n00000002\thall\tDoor\tcheck\n";
        assert!(settle(&binding(twice), None).unwrap().direct.is_empty());
    }

    #[test]
    fn calls_through_a_pointer_have_types_of_their_own() {
        use super::super::callbacks::Callbacks;
        const HEAD: &str = "owner\tfield\tname\targuments\tconvention\tresult\n";
        let hold = |b: &mut Binding, row: &str| {
            let row = format!("{HEAD}{row}");
            b.callbacks = Callbacks::from_tsv(&row, &b.owners, &[]).unwrap();
        };
        // The interface of a function in a field has the name of the trait.
        let mut b = binding("");
        hold(&mut b, "Door\tstate\tmethods\t0\tcdecl\t\n");
        let found = settle(&b, None).unwrap();
        assert!(found.traits.contains("Door") && found.split.is_empty());
        // Without a trait there is no clash.
        let both = "00000001\thall\tDoor\tcheck\n00000002\thall\tDoor\tclose\n";
        let mut b = binding(both);
        hold(&mut b, "Door\tstate\tmethods\t0\tcdecl\t\n");
        assert!(settle(&b, None).unwrap().split.contains("Door"));
        // A function in the first word leaves no place for the table.
        let mut b = binding("");
        let first = FIELDS.replace("state\t4", "o0\t0");
        b.owners = crate::owners::Table::from_tsv(OWNERS, &first).unwrap();
        hold(&mut b, "Door\to0\ttold\t0\tcdecl\t\n");
        b.mark();
        assert!(settle(&b, None).unwrap().traits.contains("Door"));
        b.tree = binding(both).tree;
        assert!(settle(&b, None).unwrap_err().contains("`o0`"));
        // The tables of functions in memory are only a trait.
        let mut b = binding("00000001\thall\tDispatch\tcheck\n");
        b.methods = (b.methods.into_iter())
            .map(|((slot, _), mut m)| {
                m.owner = TABLES_OWNER.into();
                ((slot, m.owner.clone()), m)
            })
            .collect();
        b.tree.places.get_mut(&1).unwrap().owner = TABLES_OWNER.into();
        let found = settle(&b, None).unwrap();
        assert!(found.traits.contains(TABLES_OWNER) && found.direct.is_empty());
    }

    #[test]
    fn an_argument_is_called_what_the_implementations_call_it() {
        let mut b = binding("00000001\thall\tGate\tcheck\n00000002\thall\tHatch\tcheck\n");
        let key = (4, "Door".to_owned());
        let names = |b: &Binding| {
            let all = settle(b, None).unwrap().arguments.remove(&key).unwrap();
            all.into_iter().map(|(name, _)| name).collect::<Vec<_>>()
        };
        assert_eq!(names(&b), ["argument_1", "argument_2"]);
        for id in [1, 2] {
            b.names.insert((id, "arg_1".into()), "force".into());
        }
        b.inputs.insert((1, "arg_2".into()), "BellRope".into());
        assert_eq!(names(&b), ["force", "bell_rope"]);
        // They have to agree.
        b.names.insert((2, "arg_1".into()), "weight".into());
        assert_eq!(names(&b), ["argument_1", "bell_rope"]);
    }

    #[test]
    fn a_symbol_names_the_function_of_a_type() {
        let symbols = "entry\tmodule\tmangled\tsignature
00000001\thall\t?check@Door@@QAEHHH@Z\tpublic: int __thiscall Door::check(int, int)
";
        let table = Table::from_tsv(symbols).unwrap();
        assert!(table.rejected.is_empty(), "{:?}", table.rejected);
        let found = settle(&binding(""), Some(&table)).unwrap();
        assert_eq!(found.direct, [((4, "Door".to_owned()), 1)].into());
    }
}

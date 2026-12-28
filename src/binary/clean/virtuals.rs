//! Which owners have virtual methods, and which function each one leads to.
//!
//! A place in the table of functions that has one implementation is no choice
//! at all: a call through it is a plain call of that function. Only what is
//! left goes in a trait. The tables show the implementation if the type itself
//! has one function of that name, in `places.tsv` or in the symbols.

use super::Binding;
use super::own::{self, METHODS, interface};
use crate::binary::methods::held::TABLES_OWNER;
use crate::binary::methods::{IMPORTS_OWNER, Method};
use crate::signatures::{Place, Shape, Table, snake};
use std::collections::{BTreeMap, BTreeSet};

/// Place in the table and owner to the only function there.
pub(super) type Direct = BTreeMap<(u32, String), u32>;

#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Virtuals {
    /// Owners with virtual methods that have fields or functions too.
    pub split: BTreeSet<String>,
    /// Those that have a method with no single known implementation. Each
    /// holds these methods as a trait object.
    pub boxes: BTreeSet<String>,
    /// Owners that are nothing but their virtual methods.
    pub traits: BTreeSet<String>,
    pub direct: Direct,
    /// Name and type of every argument of the methods that stay virtual.
    pub arguments: BTreeMap<(u32, String), Vec<(String, String)>>,
}

/// The functions of each type, by owner and name.
type Functions = BTreeMap<(String, String), BTreeSet<u32>>;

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

/// What the tables say about a stack argument of one function: its name, and
/// whether it is a signed word.
fn argument(
    binding: &Binding,
    signatures: Option<&Table>,
    id: u32,
    word: u32,
) -> (Option<String>, bool) {
    let input = (id, format!("arg_{word}"));
    let contract = signatures.and_then(|t| t.contracts.get(&id));
    let name = (binding.names.get(&input).cloned())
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
    (name.map(|n| snake(&n)), signed)
}

/// The arguments of a method that stays virtual. What every function of that
/// name says about one is taken over.
fn arguments(
    binding: &Binding,
    signatures: Option<&Table>,
    functions: &Functions,
    m: &Method,
) -> Vec<(String, String)> {
    if !m.parameters.is_empty() {
        return m.parameters.clone();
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
        let names: BTreeSet<_> = said.iter().filter_map(|(name, _)| name.clone()).collect();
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
        let signed = !said.is_empty() && said.iter().all(|(_, signed)| *signed);
        (free, if signed { "i32" } else { "u32" }.to_owned())
    };
    (1..=m.arguments).map(one).collect()
}

/// Sort out the virtual methods of every owner.
pub(super) fn settle(binding: &Binding, signatures: Option<&Table>) -> Result<Virtuals, String> {
    let mut out = Virtuals::default();
    if binding.methods.is_empty() {
        return Ok(out);
    }
    let functions = functions(binding, signatures);
    let all: BTreeSet<&String> = binding.methods.values().map(|m| &m.owner).collect();
    for ty in all {
        // The word that holds the address of the table is no field. One that
        // holds a function is.
        let table = |f: &&crate::owners::Field| {
            // A generated field with no name of its own that lies in that word is
            // a guess about the table word, not a field.
            (f.offset, f.width) == (0, 4) && binding.callbacks.field(ty, &f.name).is_none()
                || f.offset < 4 && super::unnamed::index(&f.name).is_some()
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
    for (key, m) in &binding.methods {
        if !out.direct.contains_key(key) {
            let arguments = arguments(binding, signatures, &functions, m);
            out.arguments.insert(key.clone(), arguments);
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::super::tree::Tree;
    use super::*;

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

//! Fields that hold a function.
//!
//! `callbacks.tsv` names them. Such a field becomes an optional box with an
//! interface of one method, and a call through it a call of that method. Any
//! function or closure with the right arguments is such an interface.
//!
//! A function of the program that is stored there goes in as a closure. The
//! box cannot borrow the owners, so only a function that needs none fits.
// before-save
use super::bind::{Global, columns};
use super::own::{Answer, Owned};
use super::surface::ident;
use crate::binary::methods::held::Signature;
use crate::owners::{Kind, Table};
use std::collections::{BTreeMap, BTreeSet};
use syn::visit::{self, Visit};
use syn::visit_mut::{self, VisitMut};
use syn::{Expr, parse_quote};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Callback {
    pub owner: String,
    pub field: String,
    pub name: String,
    pub signature: Signature,
    /// The trait of what the field holds.
    pub interface: String,
    /// Where the field is, if a row gives an address and no owner.
    address: Option<u32>,
}

// end before-save
impl Callback {
    /// The type of the field.
    pub(super) fn rust(&self) -> String {
        format!("Option<Box<dyn {}>>", self.interface)
    }

    /// The name of each argument.
    pub(super) fn arguments(&self) -> Vec<String> {
        let all = 1..=self.signature.words();
        all.map(|n| format!("argument_{n}")).collect()
    }

    fn arrow(&self) -> &'static str {
        if self.signature.result { " -> u32" } else { "" }
    }

    /// The names with their type, as parameters.
    fn parameters(&self) -> String {
        let all = self.arguments().into_iter();
        let all: Vec<_> = all.map(|a| format!("{a}: u32")).collect();
        all.join(", ")
    }

    fn head(&self) -> String {
        let mut all = self.parameters();
        if !all.is_empty() {
            all.insert_str(0, ", ");
        }
        format!("fn {}(&mut self{all}){}", self.name, self.arrow())
    }

    /// The interface, for every function that fits it.
    pub(super) fn declare(&self) -> String {
        let (interface, head) = (&self.interface, self.head());
        let types = vec!["u32"; self.signature.words() as usize].join(", ");
        let given = self.arguments().join(", ");
        format!(
            "/// What `{}.{}` can hold.\npub trait {interface} {{ {head}; }}\n\n\
             impl<F: FnMut({types}){arrow}> {interface} for F {{ {head} {{ (*self)({given}) }} }}\n\n",
            self.owner,
            self.field,
            arrow = self.arrow(),
        )
    }

    /// For the replay: a function that gives both sides the same answers.
    pub(super) fn harness(&self) -> String {
        let (interface, head) = (&self.interface, self.head());
        let end = if self.signature.result { "" } else { ";" };
        format!(
            "struct Held{interface}(u32);
            impl {interface} for Held{interface} {{ {head} {{ held(self.0, &[{given}]){end} }} }}
            impl Layout for {rust} {{ const SIZE: u32 = 4;
                fn random(r: &mut Rng) -> Self {{ r.leaf(); let n = r.below(8); if n % 4 == 0 {{ return None; }} Some(Box::new(Held{interface}(HELD + n))) }}
                fn store(&self, m: &mut Mem, at: u32) {{ m.hold(at, held_word(self)); }}
            }}\n",
            given = self.arguments().join(", "),
            rust = self.rust(),
        )
    }
}

// before-save
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Callbacks(Vec<Callback>);

/// `on_open` as `OnOpen`.
fn camel(name: &str) -> String {
    let words = name.split('_').filter(|w| !w.is_empty());
    words.map(|w| w[..1].to_uppercase() + &w[1..]).collect()
}

impl Callbacks {
    /// Columns `owner field name arguments convention result`. Without an
    /// owner the field is the address of a global.
    pub fn from_tsv(text: &str, owners: &Table, globals: &[Global]) -> Result<Self, String> {
        let mut out: Vec<Callback> = Vec::new();
        for (n, row) in columns(text).iter().enumerate() {
            let bad = |why: &str| format!("callbacks.tsv line {}: {why}", n + 2);
            let [owner, field, name, arguments, convention, result, ..] = &row[..] else {
                return Err(bad("too few columns"));
            };
            let word = Kind::Scalar("u32".into());
            let (owner, field, address) = if owner.is_empty() {
                let at = u32::from_str_radix(field, 16).map_err(|_| bad("not an address"))?;
                let g = globals.iter().find(|g| g.address == at);
                let g = g.ok_or_else(|| bad("no global starts at this address"))?;
                if g.kind != "scalar" || g.array.is_some() || g.rust_type != "u32" || g.bytes != 4 {
                    return Err(bad("the global is not one u32"));
                }
                (g.owner.clone(), g.field.clone(), Some(at))
            } else {
                let ty = owners.types.get(owner);
                let f = ty.and_then(|o| o.fields.iter().find(|f| f.name == *field));
                let f = f.ok_or_else(|| bad("no such field"))?;
                if f.kind != word || f.width != 4 || f.pointee.is_some() {
                    return Err(bad("the field is not a u32"));
                }
                (owner.clone(), field.clone(), None)
            };
            if !crate::binary::methods::is_name(name) {
                return Err(bad("the name is no Rust name"));
            }
            let interface = owner.clone() + &camel(name);
            let taken = owners.types.contains_key(&interface)
                || (out.iter())
                    .any(|c| c.interface == interface || (&c.owner, &c.field) == (&owner, &field));
            if taken {
                return Err(bad("repeated"));
            }
            out.push(Callback {
                owner,
                field,
                name: name.clone(),
                signature: Signature::new(arguments, convention, result).map_err(|e| bad(&e))?,
                interface,
                address,
            });
        }
        Ok(Self(out))
    }

    /// Give each field the name that `new` has for it.
    pub(super) fn rename(&mut self, new: impl Fn(&str, &str) -> String) {
        for c in &mut self.0 {
            c.field = new(&c.owner, &c.field);
        }
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The one for a global at this address, or for a field of an owner.
    pub(super) fn of(
        &self,
        at: Option<u32>,
        field: Option<&(String, String)>,
    ) -> Option<&Callback> {
        self.0.iter().find(|c| match c.address {
            Some(_) => c.address == at,
            None => field.is_some_and(|(owner, name)| *owner == c.owner && *name == c.field),
        })
    }

    /// The one for a field of a type, with globals as fields of their owner.
    pub(super) fn field(&self, owner: &str, field: &str) -> Option<&Callback> {
        self.0.iter().find(|c| c.owner == owner && c.field == field)
    }

    pub(super) fn named(&self, interface: &str) -> Option<&Callback> {
        self.0.iter().find(|c| c.interface == interface)
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = &Callback> {
        self.0.iter()
    }

    /// What can be at each distance from the start of an object, whatever is
    /// around the field, and at each address of a global.
    pub fn places(&self, owners: &Table, globals: &[Global]) -> BTreeMap<u32, Vec<Signature>> {
        let mut out = BTreeMap::new();
        if self.is_empty() {
            return out;
        }
        // The types with such a field somewhere inside.
        let mut around: BTreeSet<&str> = (self.0.iter())
            .filter(|c| c.address.is_none())
            .map(|c| c.owner.as_str())
            .collect();
        loop {
            let within = |ty: &str| around.contains(ty);
            let more = owners.types.iter().filter(|(ty, owner)| {
                let has = |f: &crate::owners::Field| inner(&f.kind).is_some_and(within);
                !within(ty) && owner.fields.iter().any(has)
            });
            let more: Vec<_> = more.map(|(ty, _)| ty.as_str()).collect();
            if more.is_empty() {
                break;
            }
            around.extend(more);
        }
        let mut walk = Places {
            all: self,
            owners,
            around: &around,
            out: &mut out,
        };
        for ty in &around {
            walk.owner(ty, 0);
        }
        for g in globals.iter().filter(|g| g.kind != "pointer") {
            let (stride, count) = g.array.unwrap_or((0, 1));
            for n in 0..count {
                walk.owner(&g.rust_type, g.address + n * stride);
            }
        }
        for c in &self.0 {
            if let Some(at) = c.address {
                walk.add(at, c.signature);
            }
        }
        out
    }

    // end before-save
    /// Why a function cannot be written, if a function that it stores in a
    /// field does not fit there. `raw` has the lifted form of each function,
    /// `results` the declared integers and floats.
    pub(super) fn unfit(
        &self,
        f: &Owned,
        group: &BTreeMap<u32, Owned>,
        raw: &BTreeMap<u32, syn::ItemFn>,
        results: &BTreeMap<u32, String>,
    ) -> Option<String> {
        kept(&f.block).into_iter().find_map(|(interface, id)| {
            let c = self.named(&interface)?;
            let why = match group.get(&id) {
                None => "it is refused",
                Some(to) => {
                    let whole = |ty: &str| matches!(ty, "u32" | "i32" | "f32");
                    let word = match to.answer {
                        Answer::Bool => true,
                        Answer::Word => {
                            // A declared float comes back in ST(0) or XMM0,
                            // and whoever calls the field reads EAX.
                            let eax = |ty: &String| ty != "f32" && whole(ty);
                            whole(&to.results[0]) && results.get(&id).is_none_or(eax)
                        }
                        _ => false,
                    };
                    if to.owners > 0 {
                        "it uses an owner"
                    } else if to.inputs.iter().any(|(_, ty)| ty.contains('&')) {
                        "it takes a reference"
                    } else if to.results.len() != usize::from(to.answer != Answer::Unit) {
                        "it returns more than one word"
                    } else if c.signature.result && !word {
                        "it returns no whole word"
                    } else if order(c, &raw[&id]).is_none() {
                        "it takes other arguments"
                    } else {
                        return None;
                    }
                }
            };
            Some(format!(
                "cannot keep {id:08x} as the function in {}.{}: {why}",
                c.owner, c.field
            ))
        })
    }

    /// Fill a clean body, giving its caller the first callback it cannot write.
    pub(super) fn try_fill(
        &self,
        block: &mut syn::Block,
        mut put: impl FnMut(&Callback, u32) -> Result<Expr, String>,
    ) -> Result<(), String> {
        let mut lost = None;
        self.fill(block, &mut |callback, id| {
            if lost.is_none() {
                match put(callback, id) {
                    Ok(expr) => return expr,
                    Err(why) => lost = Some(why),
                }
            }
            syn::parse_quote!(())
        });
        lost.map_or(Ok(()), Err)
    }

    /// Put an expression where a function is stored.
    pub(super) fn fill(&self, b: &mut syn::Block, put: &mut dyn FnMut(&Callback, u32) -> Expr) {
        struct Fill<'a>(&'a Callbacks, &'a mut dyn FnMut(&Callback, u32) -> Expr);
        impl VisitMut for Fill<'_> {
            fn visit_expr_mut(&mut self, e: &mut Expr) {
                if let Some((interface, id)) = stored(e)
                    && let Some(c) = self.0.named(&interface)
                {
                    *e = (self.1)(c, id);
                    return;
                }
                visit_mut::visit_expr_mut(self, e);
            }
        }
        if !self.is_empty() {
            Fill(self, put).visit_block_mut(b);
        }
    }
}

// before-save
/// The type inside a field, if it is one of the program's own.
fn inner(kind: &Kind) -> Option<&str> {
    match kind {
        Kind::Owner(ty) => Some(ty),
        Kind::Array(element, _) => inner(element),
        _ => None,
    }
}

struct Places<'a> {
    all: &'a Callbacks,
    owners: &'a Table,
    around: &'a BTreeSet<&'a str>,
    out: &'a mut BTreeMap<u32, Vec<Signature>>,
}

impl Places<'_> {
    fn add(&mut self, at: u32, signature: Signature) {
        let here = self.out.entry(at).or_default();
        if !here.contains(&signature) {
            here.push(signature);
        }
    }

    fn owner(&mut self, ty: &str, at: u32) {
        let Some(owner) = self.owners.types.get(ty) else {
            return;
        };
        if !self.around.contains(ty) {
            return;
        }
        for f in &owner.fields {
            let at = at.wrapping_add(f.offset);
            match self.all.of(None, Some(&(ty.to_owned(), f.name.clone()))) {
                Some(c) => self.add(at, c.signature),
                None => self.kind(&f.kind, at),
            }
        }
    }

    fn kind(&mut self, kind: &Kind, at: u32) {
        if !inner(kind).is_some_and(|ty| self.around.contains(ty)) {
            return;
        }
        match kind {
            Kind::Owner(ty) => self.owner(ty, at),
            Kind::Array(element, count) => {
                let size = self.owners.size_of(element).unwrap_or(0);
                for n in 0..if size == 0 { 1 } else { *count } {
                    self.kind(element, at.wrapping_add(n * size));
                }
            }
            _ => {}
        }
    }
}

// end before-save
/// Stands for a function that a field gets, until all names and types are
/// known. A path of several parts is no variable to any pass.
pub(super) fn store(c: &Callback, id: u32) -> Expr {
    let (interface, id) = (ident(&c.interface), ident(&format!("E{id:08x}")));
    parse_quote!(Held::#interface::#id)
}

fn stored(e: &Expr) -> Option<(String, u32)> {
    let Expr::Path(p) = e else { return None };
    let parts: Vec<_> = p
        .path
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect();
    match &parts[..] {
        [held, interface, id] if held == "Held" => {
            let id = u32::from_str_radix(id.strip_prefix('E')?, 16).ok()?;
            Some((interface.clone(), id))
        }
        _ => None,
    }
}

/// The interface and entry of every function that a block stores in a field.
pub(super) fn kept(b: &syn::Block) -> BTreeSet<(String, u32)> {
    struct Find(BTreeSet<(String, u32)>);
    impl<'a> Visit<'a> for Find {
        fn visit_expr(&mut self, e: &'a Expr) {
            self.0.extend(stored(e));
            visit::visit_expr(self, e);
        }
    }
    let mut find = Find(BTreeSet::new());
    find.visit_block(b);
    find.0
}

/// Which argument of the field each input of a lifted function is.
fn order(c: &Callback, raw: &syn::ItemFn) -> Option<Vec<usize>> {
    let names = raw.sig.inputs.iter().filter_map(|a| match a {
        syn::FnArg::Typed(t) => Some(super::flow::text(&t.pat)),
        syn::FnArg::Receiver(_) => None,
    });
    let names = names.filter(|name| name != "memory");
    names
        .map(|name| c.signature.position(&name).map(|n| n as usize))
        .collect()
}

/// A closure that calls a function of the group. `given` converts a word to
/// the type of an input, and `call` writes the call.
pub(super) fn closure(
    c: &Callback,
    raw: &syn::ItemFn,
    f: &Owned,
    given: impl Fn(&str, &str, &str) -> String,
    call: impl Fn(&[String]) -> String,
    reserved: &BTreeSet<String>,
) -> Result<Expr, String> {
    let mut taken = BTreeSet::new();
    let names: Vec<_> = c
        .arguments()
        .iter()
        .map(|name| super::names::free(name, &mut taken, reserved))
        .collect();
    let order = order(c, raw).ok_or("a stored function takes other arguments")?;
    if f.stops || f.owners > 0 {
        return Err("a stored function came to need an owner".into());
    }
    let inputs = f.inputs.iter().zip(order);
    let args: Vec<_> = inputs
        .map(|((name, ty), n)| given(name, ty, &names[n]))
        .collect();
    let call = call(&args);
    let body = match (c.signature.result, &f.answer) {
        (false, Answer::Unit) => call,
        (false, _) => format!("{{ _ = {call}; }}"),
        (true, Answer::Bool) => format!("u32::from({call})"),
        (true, _) => match f.results.first().map_or("u32", String::as_str) {
            "u32" => call,
            "bool" => format!("u32::from({call})"),
            "f32" => format!("({call}).to_bits()"),
            super::options::TYPE => format!("({call}).map_or(u32::MAX, |n| n as u32)"),
            // A handle is a word with a name.
            ty if ty.starts_with(|c: char| c.is_ascii_uppercase()) => format!("({call}).0"),
            _ => format!("({call}) as u32"),
        },
    };
    let params: Vec<_> = names.iter().map(|name| format!("{name}: u32")).collect();
    let source = format!("Box::new(|{}| {body})", params.join(", "));
    syn::parse_str(&source).map_err(|e| format!("{source}: {e}"))
}

#[cfg(test)]
mod tests {
    use super::super::flow::text;
    use super::super::own::example;
    use super::*;

    const OWNERS: &str =
        "type\toriginal\tsize\tcrate\tside\tsource\nDoor\tdoor\t12\t\t\t\nHall\thall\t32\t\t\t\n";
    const FIELDS: &str = "type\tfield\toffset\twidth\trust_type\tpointee\tsource\nDoor\tkey\t0\t4\tu32\t\t\nDoor\ton_open\t8\t4\tu32\t\t\nHall\tsize\t0\t4\tu32\t\t\nHall\tdoors\t4\t24\t[Door; 2]\t\t\n";
    const GLOBALS: &str = "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n00460000\t4\tBell\tring\tscalar\t\t\tu32\t\n00460010\t24\tBell\tdoors\tarray\t12\t2\tDoor\t\n";
    const HEAD: &str = "owner\tfield\tname\targuments\tconvention\tresult\n";

    fn load(rows: &str) -> Result<(Callbacks, Table, Vec<Global>), String> {
        let owners = Table::from_tsv(OWNERS, FIELDS).unwrap();
        let globals = super::super::bind::globals(GLOBALS).unwrap();
        let all = Callbacks::from_tsv(&format!("{HEAD}{rows}"), &owners, &globals)?;
        Ok((all, owners, globals))
    }

    fn door() -> Callbacks {
        load("Door\ton_open\topened\t1\tstdcall\tu32\n").unwrap().0
    }

    #[test]
    fn a_field_is_found_inside_every_object_around_it() {
        let rows = "Door\ton_open\topened\t1\tstdcall\tu32\n\t00460000\trang\t0\tcdecl\t\n";
        let (all, owners, globals) = load(rows).unwrap();
        let places = all.places(&owners, &globals);
        let at: Vec<_> = places.keys().copied().collect();
        assert_eq!(at, [8, 12, 24, 0x46_0000, 0x46_0018, 0x46_0024]);
        assert_eq!(places[&8], places[&0x46_0024]);
        let ring = all.of(Some(0x46_0000), None).unwrap();
        assert_eq!((&*ring.owner, &*ring.field), ("Bell", "ring"));
        assert_eq!(ring.interface, "BellRang");
        assert_eq!(all.of(Some(0x46_0004), None), None);
    }

    #[test]
    fn a_row_needs_a_word_and_a_name_of_its_own() {
        for bad in [
            "Door\tlock\topened\t1\tstdcall\t\n",
            "Hall\tdoors\topened\t1\tstdcall\t\n",
            "\t00460004\trang\t0\tcdecl\t\n",
            "\t00460010\trang\t0\tcdecl\t\n",
            "Door\ton_open\tno name\t1\tstdcall\t\n",
            "Door\ton_open\topened\t1\tstdcall\t\nDoor\ton_open\tagain\t1\tstdcall\t\n",
        ] {
            assert!(load(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn the_interface_takes_any_function_that_fits() {
        let all = door();
        let source = all.0[0].declare();
        syn::parse_file(&source).unwrap();
        assert!(
            source
                .contains("pub trait DoorOpened { fn opened(&mut self, argument_1: u32) -> u32; }")
        );
        assert!(source.contains("impl<F: FnMut(u32) -> u32> DoorOpened for F"));
        syn::parse_file(&all.0[0].harness()).unwrap();
        assert_eq!(all.0[0].rust(), "Option<Box<dyn DoorOpened>>");
    }

    #[test]
    fn a_stored_function_becomes_a_closure() {
        let all = door();
        let c = &all.0[0];
        let e = store(c, 0x1234);
        let mut b: syn::Block = parse_quote!({ door.on_open = Some(#e); });
        assert_eq!(kept(&b), [("DoorOpened".to_owned(), 0x1234)].into());
        let raw: syn::ItemFn = parse_quote!(
            fn f(arg_1: u32) -> u32 {
                arg_1
            }
        );
        let mut f = example("fn f(n: i32) -> i32 { n }", &[]);
        (f.answer, f.results) = (Answer::Word, vec!["i32".into()]);
        all.fill(&mut b, &mut |c, id| {
            assert_eq!(id, 0x1234);
            let given = |_: &str, ty: &str, word: &str| format!("{word} as {ty}");
            closure(
                c,
                &raw,
                &f,
                given,
                |args| format!("f({})", args.join(", ")),
                &BTreeSet::new(),
            )
            .unwrap()
        });
        let want: syn::Block = parse_quote!({
            door.on_open = Some(Box::new(|argument_1: u32| (f(argument_1 as i32)) as u32));
        });
        assert_eq!(text(&b), text(&want));
    }

    #[test]
    fn a_closure_input_cannot_hide_its_target() {
        let all = door();
        let raw = parse_quote!(
            fn f(arg_1: u32) -> u32 {
                arg_1
            }
        );
        let mut f = example("fn f(n: u32) -> u32 { n }", &[]);
        (f.answer, f.results) = (Answer::Word, vec!["u32".into()]);
        let body = closure(
            &all.0[0],
            &raw,
            &f,
            |_, _, word| word.into(),
            |args| format!("argument_1({})", args.join(", ")),
            &["argument_1".into()].into(),
        )
        .unwrap();
        let want: Expr = parse_quote!(Box::new(|argument_1_2: u32| argument_1(argument_1_2)));
        assert_eq!(text(&body), text(&want));
    }

    #[test]
    fn a_callback_that_cannot_be_rendered_returns_a_refusal() {
        let all = door();
        let held = store(&all.0[0], 1);
        let mut block = parse_quote!({ door.on_open = Some(#held); });
        let raw = parse_quote!(
            fn read(arg_1: u32) -> u32 {
                arg_1
            }
        );
        let mut body = example("fn read(n: u32) -> u32 { n }", &[]);
        (body.answer, body.results) = (Answer::Word, vec!["u32".into()]);

        let reason = all
            .try_fill(&mut block, |callback, id| {
                assert_eq!(id, 1);
                closure(
                    callback,
                    &raw,
                    &body,
                    |_, _, word| word.into(),
                    |_| "type()".into(),
                    &BTreeSet::new(),
                )
            })
            .unwrap_err();

        assert!(
            reason.contains("Box::new") && reason.contains("type()"),
            "{reason}"
        );
    }

    #[test]
    fn a_function_that_needs_an_owner_or_another_argument_does_not_fit() {
        let all = door();
        let e = store(&all.0[0], 0x1234);
        let mut keeps = example("fn keeps(door: &mut Door) { }", &[]);
        keeps.block = parse_quote!({ door.on_open = Some(#e); });
        let declared = |to: Option<Owned>, raw: &str, results: &BTreeMap<u32, String>| {
            let raw = [(0x1234, syn::parse_str(raw).unwrap())].into();
            let group = to.into_iter().map(|f| (0x1234, f)).collect();
            all.unfit(&keeps, &group, &raw, results)
        };
        let unfit = |to, raw: &str| declared(to, raw, &BTreeMap::new());
        let good = || {
            let mut f = example("fn f(n: u32) -> u32 { n }", &[]);
            (f.answer, f.results) = (Answer::Word, vec!["u32".into()]);
            f
        };
        assert_eq!(unfit(Some(good()), "fn f(arg_1: u32) {}"), None);
        let why = |to, raw: &str| unfit(to, raw).unwrap();
        assert!(why(None, "fn f(arg_1: u32) {}").ends_with("it is refused"));
        assert!(why(Some(good()), "fn f(arg_2: u32) {}").ends_with("other arguments"));
        assert!(why(Some(good()), "fn f(ecx: u32) {}").ends_with("other arguments"));
        let mut owned = good();
        owned.owners = 1;
        assert!(why(Some(owned), "fn f(arg_1: u32) {}").ends_with("uses an owner"));
        let mut silent = good();
        (silent.answer, silent.results) = (Answer::Unit, Vec::new());
        assert!(why(Some(silent), "fn f(arg_1: u32) {}").ends_with("no whole word"));
        // A word that is a float is one, but not if it comes back as a float.
        let float = || {
            let mut f = good();
            f.results = vec!["f32".into()];
            f
        };
        assert_eq!(unfit(Some(float()), "fn f(arg_1: u32) {}"), None);
        let results = [(0x1234, "f32".to_owned())].into();
        let why = declared(Some(float()), "fn f(arg_1: u32) {}", &results).unwrap();
        assert!(why.ends_with("no whole word"), "{why}");
    }
}

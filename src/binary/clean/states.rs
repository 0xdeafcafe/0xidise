//! A word that only holds one of a few named values becomes an enum.
//!
//! `enums.tsv` names the values of a field. The field takes the enum as its
//! type if every function only compares it with numbers or stores one of the
//! named values in it. A comparison then says which values pass: one value is
//! `==`, and a set that a function of its own tests is a call of that test.
//! The typed form cannot hold a value without a name, so the replay only
//! makes objects with the named ones.

// before-save
use super::own::Owned;
use super::surface::{bare, ident, number, path_name};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use syn::visit::{self, Visit};
use syn::visit_mut::{self, VisitMut};
use syn::{BinOp, Block, Expr, Stmt, parse_quote};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Enum {
    pub name: String,
    pub variants: Vec<(String, u32)>,
}

/// Owner and field to the values it holds.
pub type Enums = BTreeMap<(String, String), Enum>;

type Key = (String, String);
type Values = BTreeSet<u32>;
type FieldType<'a> = dyn Fn(&str, &str) -> Option<String> + 'a;

/// Columns `owner field enum variant value`.
pub fn from_tsv(text: &str) -> Result<Enums, String> {
    let mut out = Enums::new();
    for line in text.lines().skip(1).filter(|l| !l.is_empty()) {
        let row: Vec<_> = line.split('\t').collect();
        let [owner, field, name, variant, value] = row[..] else {
            return Err(format!("enums.tsv: {line:?} has not five columns"));
        };
        let value = value
            .parse()
            .map_err(|_| format!("enums.tsv: {value:?} is not a number"))?;
        let one = out.entry((owner.into(), field.into())).or_default();
        if !one.name.is_empty() && one.name != name {
            return Err(format!("enums.tsv: {owner}.{field} has two enums"));
        }
        name.clone_into(&mut one.name);
        if one.variants.iter().any(|(n, v)| n == variant || *v == value) {
            return Err(format!("enums.tsv: {name}::{variant} is there twice"));
        }
        one.variants.push((variant.into(), value));
    }
    Ok(out)
}

// end before-save
/// What became of each enum.
#[derive(Default)]
pub(super) struct States {
    /// The fields that have their enum as type.
    pub fields: Enums,
    /// Sets of values that a function of the program tests, by enum.
    pub tests: BTreeMap<String, Vec<(String, Values)>>,
    /// Why a field stays a number.
    pub refused: BTreeMap<Key, String>,
}

impl States {
    pub fn is(&self, ty: &str) -> bool {
        self.fields.values().any(|e| e.name == ty)
    }

    fn enums(&self) -> BTreeMap<&str, &Enum> {
        self.fields.values().map(|e| (e.name.as_str(), e)).collect()
    }

    /// The enums and their tests.
    pub fn declare(&self) -> super::tree::Declarations {
        let mut declarations = super::tree::Declarations::default();
        for (name, e) in self.enums() {
            let mut out = String::new();
            _ = writeln!(
                out,
                "#[derive(Clone, Copy, Debug, PartialEq, Eq)]\n#[repr(u32)]\npub enum {name} {{"
            );
            for (variant, value) in &e.variants {
                _ = writeln!(out, "{variant} = {value},");
            }
            out.push_str("}\n\n");
            let tests = self.tests.get(name).map_or(&[][..], Vec::as_slice);
            _ = writeln!(out, "impl {name} {{");
            // The word the original keeps for it, and back. A word with no
            // name is none of them.
            out.push_str("pub fn from_word(word: u32) -> Option<Self> { Some(match word {");
            for (variant, value) in &e.variants {
                _ = write!(out, "{value} => Self::{variant},");
            }
            out.push_str("_ => return None }) }\n\n");
            for (test, values) in tests {
                let all: Vec<_> = (e.variants.iter())
                    .filter(|(_, v)| values.contains(v))
                    .map(|(n, _)| format!("Self::{n}"))
                    .collect();
                _ = writeln!(
                    out,
                    "pub fn {test}(self) -> bool {{ matches!(self, {}) }}\n",
                    all.join(" | ")
                );
            }
            out.push_str("}\n\n");
            declarations.push(name, out);
        }
        declarations
    }

    /// For the replay: an object only ever has a named value.
    pub fn harness(&self, kept: impl Fn(&str) -> bool) -> String {
        let mut out = String::new();
        for (name, e) in self.enums().into_iter().filter(|(name, _)| kept(name)) {
            let all: Vec<_> = e.variants.iter().map(|(n, _)| format!("{name}::{n}")).collect();
            _ = writeln!(
                out,
                "impl Layout for {name} {{ const SIZE: u32 = 4; fn random(r: &mut Rng) -> Self {{ [{}][r.word() as usize % {}] }} fn store(&self, m: &mut Mem, at: u32) {{ (*self as u32).store(m, at); }} }}",
                all.join(", "),
                all.len()
            );
        }
        out
    }

    /// `owner field enum outcome`.
    pub fn report(&self, all: &Enums) -> String {
        let mut out = String::from("owner\tfield\tenum\toutcome\n");
        for ((owner, field), e) in all {
            let key = (owner.clone(), field.clone());
            let outcome = match self.refused.get(&key) {
                Some(why) => why.as_str(),
                None if self.fields.contains_key(&key) => "enum",
                None => "not used",
            };
            _ = writeln!(out, "{owner}\t{field}\t{}\t{outcome}", e.name);
        }
        out
    }
}

/// The type an input was given, without the borrow.
fn plain(ty: &str) -> &str {
    let ty = ty.trim_start_matches('&').trim_start();
    let ty = ty.strip_prefix("mut ").unwrap_or(ty);
    match ty.strip_prefix('\'') {
        Some(rest) => rest.split_once(' ').map_or(ty, |(_, ty)| ty).trim_start_matches("mut "),
        None => ty,
    }
}

fn element(ty: &str) -> Option<&str> {
    if let Some(ty) = ty.strip_prefix("Vec<") {
        return ty.strip_suffix('>');
    }
    let ty = ty.strip_prefix('[')?.strip_suffix(']')?;
    Some(ty.split(';').next()?.trim())
}

struct Walk<'a> {
    enums: &'a Enums,
    field_type: &'a FieldType<'a>,
    /// Inputs and the variables that hold an object, with their types.
    inputs: Vec<(String, String)>,
    tests: &'a BTreeMap<String, Vec<(String, Values)>>,
    /// A variable that holds the field's value, and the field.
    aliases: BTreeMap<String, (Key, Expr)>,
    bad: BTreeMap<Key, String>,
    used: BTreeSet<Key>,
}

impl Walk<'_> {
    /// The owner an expression is.
    fn owner(&self, e: &Expr) -> Option<String> {
        match bare(e) {
            Expr::Path(_) => {
                let name = path_name(e)?;
                let (_, ty) = self.inputs.iter().find(|(n, _)| *n == name)?;
                Some(plain(ty).to_owned())
            }
            Expr::Field(f) => {
                let syn::Member::Named(name) = &f.member else {
                    return None;
                };
                (self.field_type)(&self.owner(&f.base)?, &name.to_string())
            }
            Expr::Index(i) => Some(element(&self.owner(&i.expr)?)?.to_owned()),
            Expr::Try(t) => self.owner(&t.expr),
            Expr::MethodCall(m) if m.method == "at" || m.method == "at_mut" => {
                Some(element(&self.owner(&m.receiver)?)?.to_owned())
            }
            Expr::Reference(r) => self.owner(&r.expr),
            _ => None,
        }
    }

    /// The field with named values that an expression reads.
    fn field(&self, e: &Expr) -> Option<Key> {
        let Expr::Field(f) = bare(e) else { return None };
        let syn::Member::Named(name) = &f.member else {
            return None;
        };
        let key = (self.owner(&f.base)?, name.to_string());
        self.enums.contains_key(&key).then_some(key)
    }

    /// The field or a variable with its value, under any conversion.
    fn term(&self, e: &Expr) -> Option<(Key, Expr)> {
        let e = match bare(e) {
            Expr::Cast(c) if matches!(text(&c.ty).as_str(), "i32" | "u32") => bare(&c.expr),
            e => e,
        };
        if let Some((key, _)) = path_name(e).and_then(|n| self.aliases.get(&n)) {
            return Some((key.clone(), e.clone()));
        }
        Some((self.field(e)?, e.clone()))
    }

    fn all(&self, key: &Key) -> Values {
        self.enums[key].variants.iter().map(|(_, v)| *v).collect()
    }

    /// The named values for which a test holds.
    fn set(&self, e: &Expr) -> Option<(Key, Expr, Values)> {
        match bare(e) {
            Expr::Unary(u) if matches!(u.op, syn::UnOp::Not(_)) => {
                let (key, place, values) = self.set(&u.expr)?;
                let rest = self.all(&key).difference(&values).copied().collect();
                Some((key, place, rest))
            }
            Expr::Binary(b) if matches!(b.op, BinOp::And(_) | BinOp::Or(_)) => {
                let (key, place, left) = self.set(&b.left)?;
                let (other, there, right) = self.set(&b.right)?;
                if key != other || text(&place) != text(&there) {
                    return None;
                }
                let values = match b.op {
                    BinOp::And(_) => left.intersection(&right).copied().collect(),
                    _ => left.union(&right).copied().collect(),
                };
                Some((key, place, values))
            }
            Expr::Binary(b) => {
                let (term, n, swapped) = match (self.term(&b.left), self.term(&b.right)) {
                    (Some(t), None) => (t, number(&b.right)?, false),
                    (None, Some(t)) => (t, number(&b.left)?, true),
                    _ => return None,
                };
                // Signed and unsigned agree on these.
                let n = u32::try_from(n).ok().filter(|n| *n < 1 << 31)?;
                let (key, place) = term;
                if self.all(&key).iter().any(|v| *v >= 1 << 31) {
                    return None;
                }
                let holds = |v: u32| {
                    let (l, r) = if swapped { (n, v) } else { (v, n) };
                    match b.op {
                        BinOp::Eq(_) => Some(l == r),
                        BinOp::Ne(_) => Some(l != r),
                        BinOp::Lt(_) => Some(l < r),
                        BinOp::Le(_) => Some(l <= r),
                        BinOp::Gt(_) => Some(l > r),
                        BinOp::Ge(_) => Some(l >= r),
                        _ => None,
                    }
                };
                let mut values = Values::new();
                for v in self.all(&key) {
                    if holds(v)? {
                        values.insert(v);
                    }
                }
                Some((key, place, values))
            }
            _ => None,
        }
    }

    fn variant(&self, key: &Key, value: u32) -> Option<Expr> {
        let e = &self.enums[key];
        let (name, _) = e.variants.iter().find(|(_, v)| *v == value)?;
        let (ty, name) = (ident(&e.name), ident(name));
        Some(parse_quote!(#ty::#name))
    }

    /// A test for a set of values.
    fn test(&self, key: &Key, place: &Expr, values: &Values) -> Expr {
        let all = self.all(key);
        let rest: Values = all.difference(values).copied().collect();
        if rest.is_empty() {
            return parse_quote!(true);
        }
        if values.is_empty() {
            return parse_quote!(false);
        }
        let tests = self.tests.get(&self.enums[key].name);
        let named = |values: &Values| {
            let (name, _) = tests?.iter().find(|(_, v)| v == values)?;
            Some(ident(name))
        };
        if let Some(name) = named(values) {
            return parse_quote!(#place.#name());
        }
        if let Some(name) = named(&rest) {
            return parse_quote!(!#place.#name());
        }
        let each = |values: &Values| -> Vec<Expr> {
            let all = values.iter().filter_map(|v| self.variant(key, *v));
            all.collect()
        };
        if values.len() <= rest.len() {
            let all = each(values);
            parse_quote!(#(#place == #all)||*)
        } else {
            let all = each(&rest);
            parse_quote!(#(#place != #all)&&*)
        }
    }

    fn refuse(&mut self, key: Key, why: &str) {
        self.bad.entry(key).or_insert_with(|| why.to_owned());
    }
}

fn text(t: &impl quote::ToTokens) -> String {
    t.to_token_stream().to_string()
}

impl VisitMut for Walk<'_> {
    fn visit_local_mut(&mut self, l: &mut syn::Local) {
        if let (syn::Pat::Ident(p), Some(init)) = (&l.pat, &mut l.init)
            && p.mutability.is_none()
            && let Some((key, place)) = self.term(&init.expr)
            && self.field(&place).is_some()
        {
            // The variable has the type of the field from here on.
            *init.expr = place.clone();
            self.aliases.insert(p.ident.to_string(), (key, place));
            return;
        }
        visit_mut::visit_local_mut(self, l);
    }

    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if let Some((key, place, values)) = self.set(e) {
            *e = self.test(&key, &place, &values);
            self.used.insert(key);
            return;
        }
        if let Expr::Assign(a) = e
            && let Some(key) = self.field(&a.left)
        {
            match number(&a.right).and_then(|n| self.variant(&key, u32::try_from(n).ok()?)) {
                Some(value) => {
                    *a.right = value;
                    self.used.insert(key);
                }
                None => self.refuse(key, "stores something that is no named value"),
            }
            return;
        }
        if let Some((key, _)) = self.term(e) {
            return self.refuse(key, "is used as a number");
        }
        visit_mut::visit_expr_mut(self, e);
    }
}

/// How often a variable is named.
struct Count<'a>(&'a str, usize);

impl<'a> Visit<'a> for Count<'_> {
    fn visit_expr(&mut self, e: &'a Expr) {
        if path_name(e).as_deref() == Some(self.0) {
            self.1 += 1;
        }
        visit::visit_expr(self, e);
    }
}

/// A variable gives way to the field it copies.
struct Inline<'a>(&'a str, &'a Expr);

impl VisitMut for Inline<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if path_name(e).as_deref() == Some(self.0) {
            *e = self.1.clone();
            return;
        }
        visit_mut::visit_expr_mut(self, e);
    }

    fn visit_block_mut(&mut self, b: &mut Block) {
        b.stmts.retain(|s| {
            !matches!(s, Stmt::Local(l) if matches!(&l.pat, syn::Pat::Ident(p) if p.ident == self.0))
        });
        visit_mut::visit_block_mut(self, b);
    }
}

/// The variables that hold an object of their own.
fn objects(b: &Block) -> Vec<(String, String)> {
    let objects = b.stmts.iter().filter_map(|s| {
        let Stmt::Local(l) = s else { return None };
        let syn::Pat::Ident(p) = &l.pat else {
            return None;
        };
        let ty = super::locals::cleared(&l.init.as_ref()?.expr)?;
        Some((p.ident.to_string(), ty))
    });
    objects.collect()
}

fn walk<'a>(
    enums: &'a Enums,
    field_type: &'a FieldType<'a>,
    tests: &'a BTreeMap<String, Vec<(String, Values)>>,
    f: &'a Owned,
) -> Walk<'a> {
    Walk {
        enums,
        field_type,
        inputs: f.inputs.iter().cloned().chain(objects(&f.block)).collect(),
        tests,
        aliases: BTreeMap::new(),
        bad: BTreeMap::new(),
        used: BTreeSet::new(),
    }
}

/// A function that is one test of its only input: the name and the values.
fn tested(enums: &Enums, field_type: &FieldType<'_>, f: &Owned) -> Option<(Key, Values)> {
    let none = BTreeMap::new();
    let mut w = walk(enums, field_type, &none, f);
    let (last, first) = f.block.stmts.split_last()?;
    for s in first {
        let Stmt::Local(l) = s else { return None };
        w.visit_local_mut(&mut l.clone());
    }
    let Stmt::Expr(e, None) = last else {
        return None;
    };
    let (key, _, values) = w.set(e)?;
    (f.inputs.len() == 1 && w.aliases.len() == first.len()).then_some((key, values))
}

/// Give the fields of `enums` their type in every function, where all agree.
pub(super) fn settle(
    group: &mut BTreeMap<u32, Owned>,
    enums: &Enums,
    field_type: &FieldType<'_>,
    names: &BTreeMap<u32, (String, String)>,
) -> States {
    let mut out = States::default();
    if enums.is_empty() {
        return out;
    }
    let none = BTreeMap::new();
    for f in group.values() {
        let mut w = walk(enums, field_type, &none, f);
        w.visit_block_mut(&mut f.block.clone());
        for (key, why) in w.bad {
            out.refused.entry(key).or_insert(why);
        }
    }
    let good: Enums = (enums.iter())
        .filter(|(key, _)| !out.refused.contains_key(*key))
        .map(|(key, e)| (key.clone(), e.clone()))
        .collect();
    for (id, f) in group.iter() {
        let Some((key, values)) = tested(&good, field_type, f) else {
            continue;
        };
        let (Some((_, name)), Some(e)) = (names.get(id), good.get(&key)) else {
            continue;
        };
        let tests = out.tests.entry(e.name.clone()).or_default();
        if tests.iter().all(|(n, v)| n != name && *v != values) {
            tests.push((name.clone(), values));
        }
    }
    for f in group.values_mut() {
        let mut w = walk(&good, field_type, &out.tests, f);
        let mut block = f.block.clone();
        w.visit_block_mut(&mut block);
        let (aliases, used) = (w.aliases, w.used);
        for (name, (key, place)) in aliases {
            let mut count = Count(&name, 0);
            count.visit_block(&block);
            let owner = path_name(match bare(&place) {
                Expr::Field(f) => &f.base,
                e => e,
            });
            // What a call does to a variable is not seen here.
            let own = objects(&f.block).into_iter();
            let own = own.map(|(name, _)| name).any(|x| Some(x) == owner);
            let shared = (f.inputs.iter())
                .any(|(n, ty)| Some(n) == owner.as_ref() && !ty.contains("mut"));
            if count.1 <= 1 && !own || shared {
                Inline(&name, &place).visit_block_mut(&mut block);
                f.types.remove(&name);
            } else {
                f.types.insert(name, good[&key].name.clone());
            }
        }
        f.block = block;
        for key in used {
            out.fields.insert(key.clone(), good[&key].clone());
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::super::own::example;
    use super::super::{Binding, bind, closed::Closed, emit::Emit, group, own::Known};
    use super::*;

    const TABLE: &str = "owner\tfield\tenum\tvariant\tvalue\nLamp\tstate\tLampState\tOff\t0\nLamp\tstate\tLampState\tWarming\t1\nLamp\tstate\tLampState\tOn\t2\nLamp\tstate\tLampState\tBroken\t3\n";

    fn settled(sources: &[(&str, &str)]) -> (States, Vec<String>) {
        let mut group = BTreeMap::new();
        let mut names = BTreeMap::new();
        for (n, (name, source)) in sources.iter().enumerate() {
            group.insert(n as u32, example(source, &[]));
            names.insert(n as u32, (String::new(), (*name).to_owned()));
        }
        let states = settle(&mut group, &from_tsv(TABLE).unwrap(), &|_, _| None, &names);
        let text = |f: &Owned| text(&f.block).replace(' ', "");
        (states, group.values().map(text).collect())
    }

    #[test]
    fn a_variable_that_holds_an_object_has_its_states() {
        let table = from_tsv(TABLE).unwrap();
        let source = "fn f() { let mut lamp = Lamp::cleared(); lamp.state = 2; g(&mut lamp); }";
        let mut group = [(1, example(source, &[]))].into();
        settle(&mut group, &table, &|_, _| None, &BTreeMap::new());
        let out = text(&group[&1].block).replace(' ', "");
        assert!(out.contains("lamp.state=LampState::On;"), "{out}");
    }

    #[test]
    fn tests_of_a_state_name_its_values() {
        let (states, out) = settled(&[
            (
                "lit",
                "fn f(lamp: &Lamp) { let state = lamp.state as u32; state >= 1 && state <= 2 }",
            ),
            (
                "hours",
                "fn f(lamp: &mut Lamp) { let state = lamp.state; if state <= 0 || state > 2 { return 0; } if lamp.state == 3 { lamp.state = 0; } lamp.hours }",
            ),
        ]);
        assert_eq!(out[0], "{lamp.state.lit()}");
        assert_eq!(
            out[1],
            "{if!lamp.state.lit(){return0;}iflamp.state==LampState::Broken{lamp.state=LampState::Off;}lamp.hours}"
        );
        assert!(
            states
                .declare()
                .source()
                .contains("pub fn lit(self) -> bool { matches!(self, Self::Warming | Self::On) }")
        );
        assert!(states.refused.is_empty());
    }

    #[test]
    fn a_state_reached_through_a_global_pointer_uses_enum_variants() {
        let binding = Binding {
            globals: bind::globals(
                "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n00002000\t4\tLampRack\tcurrent\tpointer\t\t\tLamp\tt\n",
            )
            .unwrap(),
            ..Binding::default()
        };
        let closed = Closed::default();
        let tables = group::tables(&binding, &closed, None).unwrap();
        let mut known = Known::default();
        known.followed.insert(("LampRack".into(), "current".into()));
        let emit = Emit {
            tables: &tables,
            known: &known,
            shared: None,
            handles: None,
            flags: None,
            placed: None,
            options: None,
            states: None,
            names: None,
        };
        let source = "fn eligible(rack: &LampRack, enabled: bool) -> bool {
            let mode = rack.current.state;
            mode != 0 && mode > 1 && mode <= 2 && enabled
        }";
        let mut group = [(1, example(source, &[]))].into();
        let states = settle(
            &mut group,
            &from_tsv(TABLE).unwrap(),
            &|ty, field| emit.field_type(ty, field),
            &BTreeMap::new(),
        );
        assert!(states.is("LampState"));
        let out = text(&group[&1].block).replace(' ', "");
        assert_eq!(out, "{rack.current.state==LampState::On&&enabled}");
    }

    #[test]
    fn a_state_that_is_counted_stays_a_number() {
        let (states, out) = settled(&[
            ("next", "fn f(lamp: &mut Lamp) { lamp.state = lamp.state.wrapping_add(1); }"),
            ("off", "fn f(lamp: &Lamp) { lamp.state == 0 }"),
        ]);
        assert_eq!(out[1], "{lamp.state==0}");
        assert!(states.fields.is_empty());
        assert_eq!(states.refused.len(), 1);
    }
}

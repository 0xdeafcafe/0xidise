//! Fields that a program found and that nobody has named.
//!
//! Their rows are called after their offset, which says nothing to a reader.
//! While a group is written each has a mark in place of its name, one that no
//! other field of any type has. In the end the mark becomes a name that the
//! uses of the field show, or a number.

// before-save
use super::Binding;
use super::own::Owned;
use super::surface::{bare, path_name};
use super::words::callee;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use syn::visit::{self, Visit};
use syn::{Expr, Member, Pat};

/// Both ends of a mark, with a number between them. The end keeps it whole in
/// a longer name that a pass makes from it.
const OPEN: &str = "oxf";
const CLOSE: &str = "x";

#[derive(Clone, Debug, PartialEq, Eq)]
struct Row {
    owner: String,
    /// What the table calls it.
    name: String,
    offset: u32,
}

/// Every such field. Its place here is the number in its mark.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Unnamed(Vec<Row>);

/// Every mark in a text, whole or in a longer name, and its number.
fn marks(text: &str) -> Vec<(Range<usize>, usize)> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut at = 0;
    while at + OPEN.len() < bytes.len() {
        let from = at + OPEN.len();
        if bytes[at..from].eq_ignore_ascii_case(OPEN.as_bytes()) {
            let digits = bytes[from..].iter().take_while(|b| b.is_ascii_digit());
            let to = from + digits.count();
            let end = to + CLOSE.len();
            let closed = bytes.get(to..end);
            if closed.is_some_and(|b| b.eq_ignore_ascii_case(CLOSE.as_bytes()))
                && let Ok(n) = text[from..to].parse()
            {
                out.push((at..end, n));
                at = end;
                continue;
            }
        }
        at += 1;
    }
    out
}

/// Whether a mark is a word of its own.
fn whole(text: &str, at: &Range<usize>) -> bool {
    let part = |c: char| c.is_alphanumeric() || c == '_';
    !text[..at.start].ends_with(part) && !text[at.end..].starts_with(part)
}

fn replace(text: &str, new: impl Fn(usize, &Range<usize>) -> String) -> String {
    let mut out = String::with_capacity(text.len());
    let mut from = 0;
    for (at, n) in marks(text) {
        out.push_str(&text[from..at.start]);
        out.push_str(&new(n, &at));
        from = at.end;
    }
    out + &text[from..]
}

/// The number of a field, if its name is a mark.
pub(super) fn index(name: &str) -> Option<usize> {
    let digits = name.strip_prefix(OPEN)?.strip_suffix(CLOSE)?;
    digits.parse().ok()
}

impl Unnamed {
    fn add(&mut self, owner: &str, name: &str, offset: u32) -> String {
        self.0.push(Row {
            owner: owner.into(),
            name: name.into(),
            offset,
        });
        format!("{OPEN}{}{CLOSE}", self.0.len() - 1)
    }

    /// A text for whoever makes the tables, with the names they have there.
    pub(super) fn original(&self, text: &str) -> String {
        replace(text, |n, at| match self.0.get(n) {
            Some(row) => row.name.clone(),
            None => text[at.clone()].to_owned(),
        })
    }
}

impl Binding {
    /// Give every field without a name its mark, in all the tables.
    pub(super) fn mark(&mut self) {
        let mut to = BTreeMap::<(String, String), String>::new();
        for (ty, owner) in &mut self.owners.types {
            for f in owner.fields.iter_mut().filter(|f| !f.named()) {
                let mark = self.unnamed.add(ty, &f.name, f.offset);
                let old = std::mem::replace(&mut f.name, mark.clone());
                to.insert((ty.clone(), old), mark);
            }
        }
        for g in &mut self.globals {
            if crate::owners::generated(&g.field) {
                let mark = self.unnamed.add(&g.owner, &g.field, g.address);
                let old = std::mem::replace(&mut g.field, mark.clone());
                to.insert((g.owner.clone(), old), mark);
            }
        }
        // A buffer that the original only has positions in is in no other
        // table. It comes after the fields.
        for key in self.buffers.keys() {
            if crate::owners::generated(&key.1) && !to.contains_key(key) {
                let mark = self.unnamed.add(&key.0, &key.1, u32::MAX);
                to.insert(key.clone(), mark);
            }
        }
        if to.is_empty() {
            return;
        }
        let new = |ty: &str, name: &str| {
            let mark = to.get(&(ty.to_owned(), name.to_owned()));
            mark.map_or_else(|| name.to_owned(), Clone::clone)
        };
        fn keys<V>(all: &mut BTreeMap<(String, String), V>, new: impl Fn(&str, &str) -> String) {
            *all = (std::mem::take(all).into_iter())
                .map(|((ty, name), value)| {
                    let name = new(&ty, &name);
                    ((ty, name), value)
                })
                .collect();
        }
        for ((ty, _), buffer) in &mut self.positions {
            *buffer = new(ty, buffer);
        }
        for parent in self.parents.values_mut() {
            parent.through = new(&parent.owner, &parent.through);
        }
        keys(&mut self.buffers, new);
        keys(&mut self.positions, new);
        keys(&mut self.constants, new);
        keys(&mut self.parents, new);
        keys(&mut self.enums, new);
        self.callbacks.rename(new);
        self.closed.rename(&self.globals, new);
    }
}

// end before-save
/// What the uses of each field call it. Nothing stands for a use that says
/// nothing.
pub(super) type Uses = BTreeMap<usize, BTreeSet<Option<String>>>;

/// Names that the tables and symbols declare around calls.
#[derive(Default)]
pub(super) struct Declared {
    /// Name of each input of a function.
    pub inputs: BTreeMap<u32, Vec<Option<String>>>,
    /// Name of what a function returns.
    pub results: BTreeMap<u32, String>,
    /// Virtual methods, with the names of their arguments.
    pub methods: BTreeMap<String, Vec<Option<String>>>,
    /// How many owners one context stands for in a call, if it does.
    pub contexts: BTreeMap<u32, usize>,
}

/// The name that a function gives its result.
pub(super) fn result(name: &str) -> String {
    let short = name.strip_prefix("get_").unwrap_or(name);
    crate::signatures::snake(short)
}

enum Origin {
    Field(usize),
    Named(String),
}

struct Look<'a> {
    declared: &'a Declared,
    symbols: &'a BTreeMap<String, u32>,
    /// Declared inputs of the function itself.
    own: BTreeMap<String, String>,
    /// Locals that are only another name for something.
    from: BTreeMap<String, Origin>,
    /// Locals bound in just one place.
    once: BTreeSet<String>,
    uses: &'a mut Uses,
}

/// A value without the conversions around it.
fn strip(e: &Expr) -> &Expr {
    match bare(e) {
        Expr::Cast(c) => strip(&c.expr),
        Expr::Reference(r) => strip(&r.expr),
        Expr::Try(t) if matches!(bare(&t.expr), Expr::Call(_) | Expr::MethodCall(_)) => {
            strip(&t.expr)
        }
        Expr::MethodCall(m) if m.method == "to_bits" && m.args.is_empty() => strip(&m.receiver),
        Expr::Call(c) if c.args.len() == 1 => {
            let to = super::flow::text(&c.func).replace(' ', "");
            match to.as_str() {
                "u32::from" | "i32::from" | "u16::from" | "f32::from_bits" => strip(&c.args[0]),
                _ => bare(e),
            }
        }
        e => e,
    }
}

/// The unnamed field that a place is, and what it is a field of.
fn place(e: &Expr) -> Option<(usize, &Expr)> {
    let Expr::Field(f) = strip(e) else {
        return None;
    };
    let Member::Named(name) = &f.member else {
        return None;
    };
    Some((index(&name.to_string())?, &f.base))
}

impl Look<'_> {
    fn note(&mut self, n: usize, name: Option<String>) {
        self.uses.entry(n).or_default().insert(name);
    }

    /// Something declared takes this value and calls it so.
    fn give(&mut self, e: &Expr, name: Option<String>) {
        if let Some((n, base)) = place(e) {
            self.note(n, name);
            self.visit_expr(base);
            return;
        }
        let local = path_name(strip(e)).and_then(|x| self.from.get(&x));
        if let Some(&Origin::Field(n)) = local {
            self.note(n, name);
            return;
        }
        self.visit_expr(e);
    }

    /// What a value is called where it comes from.
    fn named(&self, e: &Expr) -> Option<String> {
        let e = strip(e);
        if let Some(id) = callee(e, self.symbols) {
            return self.declared.results.get(&id).cloned();
        }
        if let Expr::MethodCall(m) = e {
            let name = m.method.to_string();
            let inputs = self.declared.methods.get(&name)?;
            return (inputs.len() == m.args.len()).then(|| result(&name));
        }
        let name = path_name(e)?;
        match self.from.get(&name) {
            Some(Origin::Named(name)) => Some(name.clone()),
            Some(Origin::Field(_)) => None,
            None => self.own.get(&name).cloned(),
        }
    }
}

impl<'a> Visit<'a> for Look<'_> {
    fn visit_local(&mut self, l: &'a syn::Local) {
        let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init) else {
            return visit::visit_local(self, l);
        };
        let name = p.ident.to_string();
        if p.mutability.is_none() && init.diverge.is_none() && self.once.contains(&name) {
            if let Some((n, base)) = place(&init.expr) {
                self.from.insert(name, Origin::Field(n));
                return self.visit_expr(base);
            }
            if let Some(what) = self.named(&init.expr) {
                self.from.insert(name, Origin::Named(what));
            }
        }
        visit::visit_local(self, l);
    }

    fn visit_expr(&mut self, e: &'a Expr) {
        if let Some(id) = callee(e, self.symbols)
            && let Expr::Call(c) = e
        {
            let declared = self.declared;
            let names = declared.inputs.get(&id).map_or(&[][..], Vec::as_slice);
            // The context comes first, in place of the owners.
            let skip = declared
                .contexts
                .get(&id)
                .map_or(0, |owners| owners.saturating_sub(1));
            for (n, a) in c.args.iter().enumerate() {
                self.give(a, names.get(n + skip).cloned().flatten());
            }
            return;
        }
        match e {
            Expr::MethodCall(m) => {
                let declared = self.declared;
                let names = declared.methods.get(&m.method.to_string());
                let Some(names) = names.filter(|names| names.len() == m.args.len()) else {
                    return visit::visit_expr(self, e);
                };
                self.visit_expr(&m.receiver);
                for (a, name) in m.args.iter().zip(names) {
                    self.give(a, name.clone());
                }
            }
            Expr::Assign(a) => {
                if let Some((n, base)) = place(&a.left) {
                    let name = self.named(&a.right);
                    self.note(n, name);
                    self.visit_expr(base);
                } else {
                    self.visit_expr(&a.left);
                }
                self.visit_expr(&a.right);
            }
            Expr::Field(f) => {
                if let Member::Named(name) = &f.member
                    && let Some(n) = index(&name.to_string())
                {
                    self.note(n, None);
                }
                self.visit_expr(&f.base);
            }
            Expr::Path(_) => {
                let local = path_name(e).and_then(|x| self.from.get(&x));
                if let Some(&Origin::Field(n)) = local {
                    self.note(n, None);
                }
            }
            _ => visit::visit_expr(self, e),
        }
    }
}

/// How the functions of a group use their unnamed fields.
pub(super) fn uses(
    group: &BTreeMap<u32, Owned>,
    symbols: &BTreeMap<String, u32>,
    declared: &Declared,
) -> Uses {
    struct Bound(BTreeMap<String, usize>);
    impl<'a> Visit<'a> for Bound {
        fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
            *self.0.entry(p.ident.to_string()).or_default() += 1;
            visit::visit_pat_ident(self, p);
        }
    }
    let mut uses = Uses::new();
    for (id, f) in group {
        let mut bound = Bound(BTreeMap::new());
        for (name, _) in &f.inputs {
            bound.0.insert(name.clone(), 1);
        }
        bound.visit_block(&f.block);
        let inputs = declared.inputs.get(id).into_iter().flatten();
        let own = (f.inputs.iter().zip(inputs))
            .filter(|((name, _), _)| bound.0[name] == 1)
            .filter_map(|((name, _), said)| Some((name.clone(), said.clone()?)));
        let mut look = Look {
            declared,
            symbols,
            own: own.collect(),
            from: BTreeMap::new(),
            once: (bound.0.iter())
                .filter(|(_, n)| **n == 1)
                .map(|(name, _)| name.clone())
                .collect(),
            uses: &mut uses,
        };
        look.visit_block(&f.block);
    }
    uses
}

/// The fields that a group is written with.
#[derive(Default)]
pub(super) struct Names {
    /// Marks, and fields that the table takes for padding, that something
    /// names.
    used: BTreeSet<String>,
    /// The name of each mark, and whether its uses gave it.
    fields: BTreeMap<usize, (String, bool)>,
}

impl Names {
    /// `written` are the texts with every place that names a field. `taken`
    /// has the names that a type has already.
    pub fn new<'a>(
        unnamed: &Unnamed,
        uses: &Uses,
        written: impl Iterator<Item = &'a str>,
        taken: impl Fn(&str) -> BTreeSet<String>,
    ) -> Self {
        let mut out = Self::default();
        for text in written {
            for (_, n) in marks(text) {
                out.used.insert(format!("{OPEN}{n}{CLOSE}"));
            }
            let pads = super::group::words(text).into_iter();
            let pads = pads.filter(|w| w.starts_with("pad_"));
            out.used.extend(pads.map(str::to_owned));
        }
        let mut types = BTreeMap::<&str, Vec<(u32, usize)>>::new();
        for (n, row) in unnamed.0.iter().enumerate() {
            if out.used.contains(&format!("{OPEN}{n}{CLOSE}")) {
                let all = types.entry(&row.owner).or_default();
                all.push((row.offset, n));
            }
        }
        for (ty, mut all) in types {
            all.sort_unstable();
            let mut taken = taken(ty);
            let mut count = 0;
            for (_, n) in all {
                let said = uses.get(&n).and_then(|names| {
                    let one = names.first().filter(|_| names.len() == 1)?;
                    one.clone().filter(|name| says(name))
                });
                let name = match &said {
                    Some(said) => {
                        let mut name = said.clone();
                        let mut more = 2;
                        while !taken.insert(name.clone()) {
                            name = format!("{said}_{more}");
                            more += 1;
                        }
                        name
                    }
                    None => loop {
                        count += 1;
                        let name = format!("unknown_{count}");
                        if taken.insert(name.clone()) {
                            break name;
                        }
                    },
                };
                out.fields.insert(n, (name, said.is_some()));
            }
        }
        out
    }

    /// Whether a struct lists a field: every field that somebody named, and of
    /// the others what a function uses.
    pub fn lists(&self, field: &str) -> bool {
        index(field).is_none() && !field.starts_with("pad_") || self.used.contains(field)
    }

    /// Whether nothing says what a field is.
    pub fn is_unknown(&self, field: &str) -> bool {
        index(field).is_some_and(|n| self.fields.get(&n).is_none_or(|f| !f.1))
    }

    /// A finished text with a name for every mark.
    pub fn settle(&self, text: &str) -> String {
        replace(text, |n, at| {
            if whole(text, at) {
                let name = self.fields.get(&n);
                return name.map_or_else(|| "unused".to_owned(), |f| f.0.clone());
            }
            // Part of a longer name. That can be next to one from another
            // type, so it has a number that only this field has.
            let place = self.fields.keys().position(|k| *k == n).unwrap_or(0) + 1;
            match &text[at.clone()][..2] {
                "OX" => format!("UNNAMED_{place}"),
                "Ox" => format!("Unnamed{place}"),
                _ => format!("unnamed_{place}"),
            }
        })
    }
}

/// Whether a declared name says something, and is fit for a field.
fn says(name: &str) -> bool {
    let empty = [
        "argument", "sub", "fun", "unknown", "unused", "unnamed", "this",
    ];
    let stem = name.trim_end_matches(|c: char| c.is_ascii_digit() || c == '_');
    !empty.contains(&stem)
        && !name.starts_with("sub_")
        && !super::names::made_up(name)
        && !crate::owners::generated(name)
        && marks(name).is_empty()
        && syn::parse_str::<syn::Ident>(name).is_ok()
}

#[cfg(test)]
mod tests {
    use super::super::own::example;
    use super::*;

    const OWNERS: &str = "type\toriginal\tsize\tcrate\tside\tsource\nDoor\tdoor\t32\ta\tb\tt\n";
    const FIELDS: &str = "type\tfield\toffset\twidth\trust_type\tpointee\tsource
Door\tstate\t0\t4\tu32\t\tt
Door\to4\t4\t4\tu32\t\tt
Door\to8\t8\t4\tu32\t\tt
Door\to12\t12\t4\tu32\t\tt
Door\to16\t16\t4\tu32\t\tt
Door\to20\t20\t4\tu32\t\tt
";

    fn marked() -> Binding {
        let mut b = Binding {
            owners: crate::owners::Table::from_tsv(OWNERS, FIELDS).unwrap(),
            buffers: super::super::bind::buffers(
                "type\tfield\telement\tlength\nDoor\to8\tu8\to4\n",
            )
            .unwrap(),
            positions: [(("Door".into(), "o12".into()), "o8".into())].into(),
            ..Binding::default()
        };
        b.mark();
        b
    }

    #[test]
    fn a_row_named_after_its_offset_has_no_name() {
        let b = marked();
        let names: Vec<_> = b.owners.types["Door"]
            .fields
            .iter()
            .map(|f| f.name.as_str())
            .collect();
        assert_eq!(
            names,
            ["state", "oxf0x", "oxf1x", "oxf2x", "oxf3x", "oxf4x"]
        );
        // The other tables still mean the same fields.
        let key = |name: &str| ("Door".to_owned(), name.to_owned());
        assert!(b.buffers.contains_key(&key("oxf1x")));
        assert_eq!(b.positions[&key("oxf2x")], "oxf1x");
        assert_eq!(b.unnamed.original("changes door.oxf1x"), "changes door.o8");
    }

    #[test]
    fn a_field_is_called_what_everything_that_takes_it_calls_it() {
        let b = marked();
        let source = "fn f(door: &mut Door, n: u32) {
            let kept = door.oxf0x;
            push(kept as u32, 1);
            push(door.oxf0x, door.oxf1x);
            door.oxf2x = count_locks(door.state);
            door.oxf3x = n;
            if door.oxf4x == 3 { push(door.oxf4x, 0); }
        }";
        let group = [(1, example(source, &[]))].into();
        let symbols = [("push".to_owned(), 2), ("count_locks".to_owned(), 3)].into();
        let declared = Declared {
            inputs: [
                (1, vec![None, Some("state".to_owned())]),
                (2, vec![Some("force".to_owned()), None]),
            ]
            .into(),
            results: [(3, "locks".to_owned())].into(),
            ..Declared::default()
        };
        let uses = uses(&group, &symbols, &declared);
        let text = super::super::flow::text(&group[&1].block);
        let taken = |_: &str| BTreeSet::from(["state".to_owned()]);
        let names = Names::new(&b.unnamed, &uses, [text.as_str()].into_iter(), taken);
        assert_eq!(
            names.settle("oxf0x oxf1x oxf2x oxf3x oxf4x"),
            "force unknown_1 locks unknown_2 unknown_3"
        );
        assert!(names.is_unknown("oxf1x") && !names.is_unknown("oxf0x"));
        assert!(names.is_unknown("oxf3x"));
        // In a longer name the number is no offset either.
        assert_eq!(names.settle("at_oxf4x + 0xf4"), "at_unnamed_5 + 0xf4");
    }

    #[test]
    fn a_field_that_nothing_uses_is_not_listed() {
        let b = marked();
        let names = Names::new(
            &b.unnamed,
            &Uses::new(),
            ["{ x.oxf3x }"].into_iter(),
            |_| BTreeSet::new(),
        );
        let lists = |name| names.lists(name);
        assert!(lists("oxf3x") && lists("state") && !lists("oxf0x") && !lists("pad_4"));
        assert_eq!(names.settle("x.oxf3x"), "x.unknown_1");
    }
}

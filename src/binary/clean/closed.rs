//! Objects whose tables of functions are all known.
//!
//! Such an object starts with the address of its table. If every table is
//! listed, a call through it can only lead to the listed functions. It becomes
//! a plain call of the one function that every table has there, or of a small
//! function that looks at the table and calls the right one. The address of
//! the table becomes an enum.
//!
//! An object can also keep the address of something that a list owns. The
//! typed form keeps a reference, so it cannot outlive the list it came from.

// before-save
use super::super::discover::Discovery;
use super::super::image::Image;
use super::super::methods::{self, Declared, Methods};
use super::bind::{Global, columns};
use super::surface::number;
use crate::ir::{Binary, Block, Exit, Function, Op, Type, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use syn::visit_mut::{self, VisitMut};
use syn::{Expr, Stmt, parse_quote};

// end before-save
/// The parameter that a borrowed object comes from, whatever its name.
pub(super) const LENT: &str = "'t";

// before-save
/// Which function a table has in one of its places.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Row {
    table: u32,
    variant: String,
    slot: u32,
    entry: u32,
}

/// A field that keeps the address of an element of a list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Loan {
    /// The global that holds the list, and its field.
    pub lender: String,
    pub list: String,
    /// The field of the element that the address leads to.
    pub part: String,
    /// The field beside it with the index of the element.
    pub index: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Closed {
    /// The type of the objects, the field with the table, and the enum for it.
    owner: String,
    field: String,
    kind: String,
    rows: Vec<Row>,
    methods: Methods,
    /// By owner and field.
    pub loans: BTreeMap<(String, String), Loan>,
    /// The kind of tag that a function finds a field in: entry, offset.
    pub payloads: BTreeMap<(u32, u32), String>,
    /// Fields that lead from a list to what it lends or from the payload of a
    /// tag, and on from there. The list or the tag has all of that as its own.
    pub(super) owned: BTreeSet<(String, String)>,
    /// Those of them that something can reach from the payload of a tag. No
    /// table says that nothing else leads to the same object, or that they are
    /// never null.
    pub(super) tagged: BTreeSet<(String, String)>,
    /// Types with a borrowed field, their own or further inside.
    pub holders: BTreeSet<String>,
    /// The variant that the image has at the address of each global object.
    pub(super) objects: BTreeMap<u32, String>,
}

impl Closed {
    /// Call every field by the name that `new` has for it.
    pub(super) fn rename(&mut self, globals: &[Global], new: impl Fn(&str, &str) -> String) {
        self.field = new(&self.owner, &self.field);
        for ((owner, field), mut l) in std::mem::take(&mut self.loans) {
            l.list = new(&l.lender, &l.list);
            let list = globals.iter().find(|g| g.owner == l.lender && g.field == l.list);
            if let Some(g) = list {
                l.part = new(&g.rust_type, &l.part);
            }
            l.index = new(&owner, &l.index);
            let field = new(&owner, &field);
            self.loans.insert((owner, field), l);
        }
        for all in [&mut self.owned, &mut self.tagged] {
            *all = std::mem::take(all)
                .into_iter()
                .map(|(owner, field)| (owner.clone(), new(&owner, &field)))
                .collect();
        }
    }

    /// Every field that its own tables name, which the written form needs.
    pub(super) fn fields(&self) -> impl Iterator<Item = &str> {
        let loans = self.loans.iter().flat_map(|((_, field), l)| {
            [field.as_str(), l.list.as_str(), l.part.as_str(), l.index.as_str()]
        });
        loans.chain([self.field.as_str()])
    }

    /// Whether objects of this type have a table of functions.
    pub(super) fn has_table(&self, ty: &str) -> bool {
        self.owner == ty
    }

    /// `implementations.tsv` has the columns `owner field kind table variant
    /// slot entry`, `loans.tsv` has `owner field lender list part index` and
    /// `payloads.tsv` has `entry offset type`. Takes the methods of the owner
    /// out of `all`.
    pub fn from_tsv(
        implementations: &str,
        loans: &str,
        payloads: &str,
        all: &mut Declared,
    ) -> Result<Self, String> {
        let hex = |file: &str, word: &str| {
            u32::from_str_radix(word, 16).map_err(|_| format!("{file}: invalid address {word:?}"))
        };
        let short = |file: &str| format!("{file}: too few columns");
        let mut out = Self::default();
        for row in columns(implementations) {
            let file = "implementations.tsv";
            let [owner, field, kind, table, variant, slot, entry, ..] = &row[..] else {
                return Err(short(file));
            };
            let known = (&out.owner, &out.field, &out.kind);
            if !out.rows.is_empty() && known != (owner, field, kind) {
                return Err(format!("{file}: more than one type"));
            }
            (out.owner, out.field, out.kind) = (owner.clone(), field.clone(), kind.clone());
            out.rows.push(Row {
                table: hex(file, table)?,
                variant: variant.clone(),
                slot: slot
                    .parse()
                    .map_err(|_| format!("{file}: invalid slot {slot:?}"))?,
                entry: hex(file, entry)?,
            });
        }
        for row in columns(loans) {
            let [owner, field, lender, list, part, index, ..] = &row[..] else {
                return Err(short("loans.tsv"));
            };
            let loan = Loan {
                lender: lender.clone(),
                list: list.clone(),
                part: part.clone(),
                index: index.clone(),
            };
            out.loans.insert((owner.clone(), field.clone()), loan);
        }
        for row in columns(payloads) {
            let [entry, offset, ty, ..] = &row[..] else {
                return Err(short("payloads.tsv"));
            };
            let at = offset
                .parse()
                .map_err(|_| format!("payloads.tsv: invalid offset {offset:?}"))?;
            out.payloads
                .insert((hex("payloads.tsv", entry)?, at), ty.clone());
        }
        let (own, rest): (Declared, Declared) = std::mem::take(all)
            .into_iter()
            .partition(|(_, m)| !out.rows.is_empty() && m.owner == out.owner);
        out.methods = own.into_iter().map(|((slot, _), m)| (slot, m)).collect();
        *all = rest;
        for slot in out.methods.keys() {
            let has = |table| out.rows.iter().any(|r| r.table == table && r.slot == *slot);
            if !out.tables().keys().all(|&table| has(table)) {
                return Err(format!("implementations.tsv: a table has nothing at {slot}"));
            }
        }
        Ok(out)
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// Every function in one of the tables.
    pub fn entries(&self) -> impl Iterator<Item = u32> {
        self.rows.iter().map(|r| r.entry)
    }

    fn slots(&self) -> impl Iterator<Item = (&u32, &methods::Method)> {
        self.methods.iter()
    }

    // end before-save
    /// The name of a function that chooses between several.
    pub fn called(&self, id: u32) -> Option<&str> {
        let mut slots = self.slots();
        let (_, m) = slots.find(|(slot, _)| self.target(**slot) == id)?;
        Some(&m.name)
    }

    /// Whether a function returns nothing, as its method says.
    pub fn is_void(&self, id: u32) -> bool {
        let own = |slot: u32| self.rows.iter().any(|r| r.slot == slot && r.entry == id);
        let mut slots = self.slots();
        slots.any(|(&slot, m)| m.result.is_none() && own(slot))
    }

    /// The fields that a list has what it lends through, and a tag what its
    /// payload leads to. A type that leads back to itself is not one object
    /// inside another.
    fn lent(
        &self,
        owners: &crate::owners::Table,
        globals: &[Global],
        variants: &BTreeMap<String, Vec<String>>,
        original: impl Fn(&str) -> String,
    ) -> BTreeSet<(String, String)> {
        let mut out = BTreeSet::new();
        // Keep the table's loan order when field markers have changed their names.
        let mut loans: Vec<_> = self.loans.iter().collect();
        loans.sort_by_cached_key(|((owner, field), _)| (owner.clone(), original(field)));
        let parts = loans.into_iter().filter_map(|(_, l)| {
            let mut lists = globals.iter();
            let list = lists.find(|g| g.owner == l.lender && g.field == l.list)?;
            Some((list.rust_type.clone(), l.part.clone()))
        });
        let mut work: Vec<(String, String)> = parts.collect();
        let mut seen = BTreeSet::new();
        for ty in variants.values().flatten() {
            let fields = owners.types.get(ty).into_iter().flat_map(|o| &o.fields);
            work.extend(fields.map(|f| (ty.clone(), f.name.clone())));
        }
        while let Some(key) = work.pop() {
            if !seen.insert(key.clone()) {
                continue;
            }
            let fields = |ty: &str| owners.types.get(ty).map_or(&[][..], |o| &o.fields);
            let Some(f) = fields(&key.0).iter().find(|f| f.name == key.1) else {
                continue;
            };
            let own = |ty: &str, f: &crate::owners::Field| {
                out.contains(&(ty.to_owned(), f.name.clone()))
            };
            let to = match (&f.pointee, super::own::inner(&f.kind)) {
                _ if out.contains(&key) || self.loans.contains_key(&key) => continue,
                (Some(to), _) if super::own::contains(owners, to, &key.0, &own) => continue,
                (Some(to), _) => to.clone(),
                (None, Some(to)) => to.to_owned(),
                (None, None) => continue,
            };
            let more = fields(&to).iter();
            work.extend(more.map(|f| (to.clone(), f.name.clone())));
            if f.pointee.is_some() {
                out.insert(key);
            }
        }
        out
    }

    /// Every type that has a borrowed field somewhere inside.
    pub fn hold(
        &mut self,
        owners: &crate::owners::Table,
        globals: &[Global],
        variants: &BTreeMap<String, Vec<String>>,
    ) {
        self.hold_named(owners, globals, variants, str::to_owned);
    }

    pub(super) fn hold_named(
        &mut self,
        owners: &crate::owners::Table,
        globals: &[Global],
        variants: &BTreeMap<String, Vec<String>>,
        original: impl Fn(&str) -> String,
    ) {
        self.owned = self.lent(owners, globals, variants, original);
        self.tagged.clear();
        let mut work: Vec<&String> = variants.values().flatten().collect();
        let mut seen = BTreeSet::new();
        while let Some(ty) = work.pop() {
            if !seen.insert(ty) {
                continue;
            }
            for f in owners.types.get(ty).into_iter().flat_map(|o| &o.fields) {
                let mut kind = &f.kind;
                while let crate::owners::Kind::Array(element, _) = kind {
                    kind = element;
                }
                if let crate::owners::Kind::Owner(inner) = kind {
                    work.push(inner);
                }
                let key = (ty.clone(), f.name.clone());
                if self.owned.contains(&key) {
                    work.extend(&f.pointee);
                    self.tagged.insert(key);
                }
            }
        }
        self.holders = self.loans.keys().map(|(ty, _)| ty.clone()).collect();
        loop {
            let within = |ty: &str| self.holders.contains(ty);
            let mut more: Vec<String> = Vec::new();
            for (ty, owner) in &owners.types {
                let has = owner.fields.iter().any(
                    |f| matches!(&f.kind, crate::owners::Kind::Owner(inner) if within(inner)),
                );
                more.extend((has && !within(ty)).then(|| ty.clone()));
            }
            for g in globals {
                let has = g.kind != "pointer" && within(&g.rust_type);
                more.extend((has && !within(&g.owner)).then(|| g.owner.clone()));
            }
            if more.is_empty() {
                return;
            }
            self.holders.extend(more);
        }
    }

    pub fn is_lender(&self, owner: &str) -> bool {
        self.loans.values().any(|l| l.lender == owner)
    }

    /// Whether this is the parameter for a global that lends.
    pub(super) fn lends(&self, root: &str) -> bool {
        self.loans
            .values()
            .any(|l| super::own::snake(&l.lender) == root)
    }

    /// The enum that a field has in place of the address of a table.
    pub(super) fn kind_of(&self, ty: &str, field: &str) -> Option<&str> {
        let own = !self.is_empty() && ty == self.owner && field == self.field;
        own.then_some(self.kind.as_str())
    }

    pub(super) fn is_kind(&self, ty: &str) -> bool {
        !self.is_empty() && ty == self.kind
    }

    // before-save
    fn tables(&self) -> BTreeMap<u32, &str> {
        let rows = self.rows.iter();
        rows.map(|r| (r.table, r.variant.as_str())).collect()
    }

    /// Compare the list with the image, and look at the global objects.
    pub(in crate::binary) fn check(
        &self,
        image: &Image<'_>,
        d: &Discovery,
        globals: &[Global],
    ) -> Result<BTreeMap<u32, String>, String> {
        if self.is_empty() {
            return Ok(BTreeMap::new());
        }
        let fixed = super::fixed::Fixed::new(image, d);
        for r in &self.rows {
            if fixed.word(r.table + r.slot, Type::U32) != Some(r.entry) {
                return Err(format!(
                    "the table at {:08x} does not have {:08x} at {}",
                    r.table, r.entry, r.slot
                ));
            }
        }
        let tables = self.tables();
        let mut objects = BTreeMap::new();
        for g in globals.iter().filter(|g| g.rust_type == self.owner) {
            let table = image.section(g.address).and_then(|s| {
                let from = (g.address - s.base) as usize;
                let bytes = s.bytes.get(from..from + 4)?;
                Some(u32::from_le_bytes(bytes.try_into().unwrap()))
            });
            let variant = table.and_then(|t| tables.get(&t)).ok_or_else(|| {
                format!("the object at {:08x} starts with another table", g.address)
            })?;
            if fixed.is_written(g.address) {
                return Err(format!("the table of {:08x} is written", g.address));
            }
            objects.insert(g.address, (*variant).to_owned());
        }
        Ok(objects)
    }

    /// The function that a call through one place of a table leads to.
    fn target(&self, slot: u32) -> u32 {
        let rows: Vec<_> = self.rows.iter().filter(|r| r.slot == slot).collect();
        if rows.iter().all(|r| r.entry == rows[0].entry) {
            return rows[0].entry;
        }
        // No function starts in a table, so its first place names the choice.
        rows.iter().map(|r| r.table).min().unwrap() + slot
    }

    /// Lead every call through a table to a known function. Gives the ones
    /// that choose between several.
    pub fn settle(
        &self,
        functions: &mut BTreeMap<u32, Function>,
        results: &BTreeMap<u32, usize>,
    ) -> Result<BTreeSet<u32>, String> {
        let mut found = BTreeSet::new();
        for f in functions.values_mut() {
            let count = f.inputs.len();
            self.close(&mut f.body, count, &mut BTreeMap::new(), &mut found);
        }
        let mut out = BTreeSet::new();
        for slot in found {
            let id = self.target(slot);
            let rows: Vec<_> = self.rows.iter().filter(|r| r.slot == slot).collect();
            if rows.iter().any(|r| r.entry == id) {
                continue;
            }
            if self.methods[&slot].arguments != 0 {
                return Err(format!("the functions at {slot} take arguments"));
            }
            let first = functions.get(&rows[0].entry);
            let inputs = first.map(|f| f.inputs.clone()).unwrap_or_default();
            let same = |r: &&&Row| functions.get(&r.entry).is_some_and(|f| f.inputs == inputs);
            if inputs.len() != super::super::lift::INPUTS.len()
                || rows.iter().filter(same).count() != rows.len()
            {
                return Err(format!("the functions at {slot} read more than registers"));
            }
            let parts: Vec<_> = rows
                .iter()
                .map(|r| (r.table, r.entry, results.get(&r.entry).copied().unwrap_or(1)))
                .collect();
            functions.insert(id, choose(inputs, &parts));
            out.insert(id);
        }
        Ok(out)
    }

    fn close(
        &self,
        b: &mut Block,
        first: usize,
        defs: &mut BTreeMap<usize, Op>,
        found: &mut BTreeSet<u32>,
    ) {
        let mut next = first;
        for op in b.ops.iter().filter(|op| op.produces_value()) {
            defs.insert(next, *op);
            next += 1;
        }
        let hit = match &b.exit {
            Exit::CallMany {
                target: Value::Slot(target),
                arguments,
                ..
            } => methods::through_table(defs, &b.ops, *target, arguments, &self.methods)
                .map(|(slot, table)| (slot, *target, table)),
            _ => None,
        };
        if let Some((slot, load, table)) = hit {
            if let Exit::CallMany { target, .. } = &mut b.exit {
                *target = self.target(slot).into();
            }
            found.insert(slot);
            // Nothing else looks at the table.
            for unread in [load, table] {
                if unread >= first && !mentions(b, unread) {
                    let place = (b.ops.iter().enumerate())
                        .filter(|(_, op)| op.produces_value())
                        .nth(unread - first);
                    if let Some((at, _)) = place {
                        b.ops[at] = Op::Binary(Binary::Or, 0u32.into(), 0u32.into());
                    }
                }
            }
        }
        let extra = b.exit.child_slots();
        let children: Vec<(&mut Block, usize)> = match &mut b.exit {
            Exit::Join { yes, no, next, .. } => vec![(yes, 0), (no, 0), (next, extra)],
            Exit::Branch { yes, no, .. } => vec![(yes, 0), (no, 0)],
            Exit::Loop { body: to, .. }
            | Exit::Call { next: to, .. }
            | Exit::CallMany { next: to, .. } => vec![(to, extra)],
            _ => Vec::new(),
        };
        for (child, extra) in children {
            self.close(child, next + extra, defs, found);
            defs.split_off(&next);
        }
    }

    // end before-save
    /// The enum for the tables.
    pub(super) fn declare(&self) -> super::tree::Declarations {
        let mut declarations = super::tree::Declarations::default();
        if self.is_empty() {
            return declarations;
        }
        let mut out = format!(
            "/// Which functions an object has.\n#[derive(Clone, Copy, Debug, PartialEq, Eq)]\npub enum {} {{\n",
            self.kind
        );
        for variant in self.tables().values() {
            _ = writeln!(out, "{variant},");
        }
        declarations.push(&self.kind, out + "}\n\n");
        declarations
    }

    /// `x.field == 0x..` as `x.field == Kind::Variant`.
    pub(super) fn name(&self, b: &mut syn::Block) {
        struct Name<'a>(&'a Closed);
        impl VisitMut for Name<'_> {
            fn visit_expr_binary_mut(&mut self, b: &mut syn::ExprBinary) {
                visit_mut::visit_expr_binary_mut(self, b);
                let own = matches!(super::surface::bare(&b.left), Expr::Field(f)
                    if matches!(&f.member, syn::Member::Named(n) if *n == self.0.field));
                let tables = self.0.tables();
                let table = number(&b.right).and_then(|n| tables.get(&(n as u32)).copied());
                if let (true, Some(variant)) = (own, table) {
                    let kind = super::surface::ident(&self.0.kind);
                    let variant = super::surface::ident(variant);
                    *b.right = parse_quote!(#kind::#variant);
                }
            }
        }
        if !self.is_empty() {
            Name(self).visit_block_mut(b);
        }
    }

    /// A type as a signature or a field names it.
    pub(super) fn with_life(&self, ty: &str, life: &str) -> String {
        match self.holders.contains(ty) {
            true => format!("{ty}<{life}>"),
            false => ty.to_owned(),
        }
    }

    /// Give a signature the lifetime of what is borrowed, where it matters:
    /// the function takes both the list and an object that can borrow from it,
    /// or returns something borrowed. `within` says that its `impl` block has
    /// that lifetime already.
    pub(super) fn signature(&self, head: &str, within: bool) -> String {
        if self.loans.is_empty() {
            return head.to_owned();
        }
        let words = super::group::words(head);
        let lends = words.iter().any(|w| self.is_lender(w));
        let holds = within || words.iter().any(|w| self.holders.contains(*w));
        if !(head.contains("&'t ") || lends && holds) {
            return head.to_owned();
        }
        let mut out = head.to_owned();
        for l in self.loans.values() {
            out = out.replace(&format!("&{}", l.lender), &format!("&'t {}", l.lender));
        }
        // A longer name can end with a shorter one, but not start behind these.
        for ty in &self.holders {
            for after in [",", ")", ">", " "] {
                for before in ["&", "mut ", "'a "] {
                    out = out.replace(
                        &format!("{before}{ty}{after}"),
                        &format!("{before}{ty}<'t>{after}"),
                    );
                }
            }
        }
        if within {
            return out;
        }
        let Some(open) = out.find('(') else { return out };
        match out[..open].strip_suffix('>') {
            Some(start) => format!("{start}, 't>{}", &out[open..]),
            None => format!("{}<'t>{}", &out[..open], &out[open..]),
        }
    }

    /// Whether a function sets a borrowed field itself.
    pub(super) fn selects(&self, b: &syn::Block) -> bool {
        struct Sets<'a>(&'a Closed, bool);
        impl<'a> syn::visit::Visit<'a> for Sets<'_> {
            fn visit_expr_assign(&mut self, a: &'a syn::ExprAssign) {
                if let Expr::Field(f) = &*a.left
                    && let syn::Member::Named(name) = &f.member
                {
                    let mut loans = self.0.loans.keys();
                    self.1 |= loans.any(|(_, field)| name == field);
                }
            }
        }
        let mut sets = Sets(self, false);
        syn::visit::Visit::visit_block(&mut sets, b);
        sets.1
    }

    /// For the replay: tell it about every selection, in order.
    pub(super) fn note(&self, b: &mut syn::Block) {
        struct Note<'a>(&'a Closed);
        impl VisitMut for Note<'_> {
            fn visit_block_mut(&mut self, b: &mut syn::Block) {
                visit_mut::visit_block_mut(self, b);
                let mut at = 0;
                while at < b.stmts.len() {
                    if let Stmt::Expr(Expr::Assign(a), _) = &b.stmts[at]
                        && let Expr::Field(f) = &*a.left
                        && let syn::Member::Named(name) = &f.member
                        && self.0.loans.values().any(|l| name == &l.index)
                    {
                        let (base, table) = (&f.base, super::surface::ident(&self.0.field));
                        let told = parse_quote!(crate::selected(crate::table(#base.#table), &#base.#name););
                        b.stmts.insert(at + 1, told);
                        at += 1;
                    }
                    at += 1;
                }
            }
        }
        if !self.is_empty() && self.selects(b) {
            Note(self).visit_block_mut(b);
        }
    }

    /// For the replay: the enum as a word, and objects that already borrow.
    pub(super) fn harness(
        &self,
        fields: impl Fn(&str) -> Vec<(String, String)>,
        kept: impl Fn(&str) -> bool,
    ) -> String {
        let mut out = String::new();
        if self.is_empty() {
            return out;
        }
        let kind = &self.kind;
        let arms = |f: &dyn Fn(usize, u32, &str) -> String| {
            let tables = self.tables();
            let arms = tables.iter().enumerate();
            arms.map(|(n, (table, variant))| f(n, *table, variant))
                .collect::<String>()
        };
        let to_word = arms(&|_, table, variant| format!("{kind}::{variant} => {table:#x},"));
        let last = self.tables().len() - 1;
        let from_word = arms(&|n, _, variant| match n == last {
            true => format!("_ => {kind}::{variant},"),
            false => format!("{n} => {kind}::{variant},"),
        });
        if kept(kind) {
            _ = writeln!(
            out,
            "pub fn table(kind: {kind}) -> u32 {{ match kind {{ {to_word} }} }}\nfn any_table(r: &mut Rng) -> {kind} {{ match r.below({}) {{ {from_word} }} }}",
            last + 1
            );
        }
        for ((owner, field), l) in &self.loans {
            if !kept(owner) || !kept(&l.lender) {
                continue;
            }
            _ = writeln!(
                out,
                "impl {owner}<'static> {{
                /// Half of the time something was selected before.
                fn lend(&mut self, r: &mut Rng, from: &{lender}) {{
                    let n = r.below(2 * from.{list}.len() as u32);
                    if let Some(one) = from.{list}.get(n as usize) {{
                        self.{index_field} = unsafe {{ std::mem::transmute(n) }};
                        self.{field} = Some(lend(&one.{part}));
                    }}
                }}
                }}",
                lender = l.lender,
                list = l.list,
                part = l.part,
                index_field = l.index,
            );
        }
        // The others hand it on to what they hold.
        let lender = self.loans.values().next().map_or("", |l| &l.lender);
        for ty in &self.holders {
            if !kept(ty) || !kept(lender) || self.loans.keys().any(|(owner, _)| owner == ty) {
                continue;
            }
            let inner = fields(ty).into_iter();
            let inner = inner.filter(|(_, ty)| self.holders.contains(ty));
            let calls: String = inner.map(|(f, _)| format!("self.{f}.lend(r, from);")).collect();
            _ = writeln!(
                out,
                "impl {ty}<'static> {{ fn lend(&mut self, r: &mut Rng, from: &{lender}) {{ {calls} }} }}"
            );
        }
        out
    }

    /// Lets a made-up holder borrow from the made-up list.
    pub(super) fn lend(&self, ty: &str, name: &str, available: impl Fn(&str) -> bool) -> String {
        if !self.holders.contains(ty) {
            return String::new();
        }
        let loan = self
            .loans
            .iter()
            .find_map(|((owner, _), loan)| (owner == ty).then_some(loan))
            .or_else(|| self.loans.values().next());
        match loan.filter(|l| available(&l.lender)) {
            Some(l) => format!("{name}.lend(r, &w.{});", super::own::snake(&l.lender)),
            None => String::new(),
        }
    }

    /// Where an object keeps what it selected: its table, the index and the
    /// address, as offsets that `at` finds.
    pub(super) fn watched(&self, ty: &str, at: impl Fn(&str) -> u32) -> Option<[u32; 3]> {
        let mut loans = self.loans.iter();
        let ((_, field), l) = loans.find(|((owner, _), _)| owner == ty)?;
        Some([at(&self.field), at(&l.index), at(field)])
    }

    pub(super) fn object(&self, address: u32) -> Option<String> {
        let variant = self.objects.get(&address)?;
        Some(format!("{} = {}::{variant}", self.field, self.kind))
    }
}

// before-save
/// Whether anything in a block uses a value.
fn mentions(b: &Block, slot: usize) -> bool {
    let mut found = false;
    let mut see = |v: Value| {
        found |= v == Value::Slot(slot);
        v
    };
    for op in &b.ops {
        let mut op = *op;
        op.map_values(&mut see);
    }
    let children: Vec<&Block> = match &b.exit {
        Exit::Join {
            condition,
            yes,
            no,
            next,
        } => {
            see(*condition);
            vec![yes, no, next]
        }
        Exit::Branch { condition, yes, no } => {
            see(*condition);
            vec![yes, no]
        }
        Exit::Loop { initial, body } => {
            initial.iter().for_each(|&v| _ = see(v));
            vec![body]
        }
        Exit::Call {
            target,
            arguments,
            next,
        }
        | Exit::CallMany {
            target,
            arguments,
            next,
            ..
        } => {
            see(*target);
            arguments.iter().for_each(|&v| _ = see(v));
            vec![next]
        }
        Exit::TailCall {
            target,
            arguments,
            pointer,
        } => {
            see(*target);
            arguments.iter().chain(pointer).for_each(|&v| _ = see(v));
            Vec::new()
        }
        Exit::Yield(values) | Exit::Continue(values) => {
            values.iter().for_each(|&v| _ = see(v));
            Vec::new()
        }
        Exit::Return(value) => {
            see(*value);
            Vec::new()
        }
        Exit::ReturnMany { values, pointer } => {
            values.iter().chain(pointer).for_each(|&v| _ = see(v));
            Vec::new()
        }
        Exit::ReturnWithStack { value, pointer } => {
            see(*value);
            see(*pointer);
            Vec::new()
        }
    };
    found || children.into_iter().any(|b| mentions(b, slot))
}

/// A function that looks at the table of its object, in ECX, and calls the
/// function for it. `parts` has the table, the function and how many results
/// that has.
fn choose(inputs: Vec<(String, Type)>, parts: &[(u32, u32, usize)]) -> Function {
    const OBJECT: usize = 1;
    let stack = Value::Slot(methods::STACK);
    let count = inputs.len();
    let (table, frame) = (Value::Slot(count), Value::Slot(count + 1));
    let call = |entry: u32, results: usize, next: usize| {
        let mut arguments: Vec<_> = (0..count).map(Value::Slot).collect();
        arguments[methods::STACK] = frame;
        let after = Block {
            ops: Vec::new(),
            exit: Exit::ReturnWithStack {
                value: Value::Slot(next),
                pointer: stack,
            },
        };
        let (target, next) = (entry.into(), Box::new(after));
        Block {
            ops: Vec::new(),
            exit: match results {
                1 => Exit::Call {
                    target,
                    arguments,
                    next,
                },
                _ => Exit::CallMany {
                    target,
                    arguments,
                    results: vec![Type::U32; results],
                    next,
                },
            },
        }
    };
    let (last, rest) = parts.split_last().unwrap();
    let first = count + 2;
    let mut body = call(last.1, last.2, first + rest.len());
    for (n, part) in rest.iter().enumerate().rev() {
        let test = first + n;
        body = Block {
            ops: vec![Op::Binary(Binary::Eq, table, part.0.into())],
            exit: Exit::Branch {
                condition: Value::Slot(test),
                yes: Box::new(call(part.1, part.2, test + 1)),
                no: Box::new(body),
            },
        };
    }
    let mut ops = vec![
        Op::Load {
            address: Value::Slot(OBJECT),
            ty: Type::U32,
        },
        Op::Binary(Binary::Sub, stack, 4u32.into()),
        // Where to return to. Nothing reads it.
        Op::Store {
            address: frame,
            value: 0u32.into(),
        },
    ];
    ops.append(&mut body.ops);
    body.ops = ops;
    Function { inputs, body }
}

// end before-save
#[cfg(test)]
mod tests {
    use super::*;

    const LIST: &str = "owner\tfield\tkind\ttable\tvariant\tslot\tentry\nThing\ttable\tKind\t00002000\tOne\t8\t00001100\nThing\ttable\tKind\t00003000\tTwo\t8\t00001200\nThing\ttable\tKind\t00002000\tOne\t12\t00001300\nThing\ttable\tKind\t00003000\tTwo\t12\t00001300\n";
    const METHODS: &str =
        "owner\tslot\tname\targuments\tresult\nThing\t8\tfind\t0\tPart\nThing\t12\tset\t1\t\n";
    const LOANS: &str =
        "owner\tfield\tlender\tlist\tpart\tindex\nThing\tchosen\tShelf\trows\tpart\trow\n";

    fn closed() -> Closed {
        let mut methods = methods::from_tsv(METHODS).unwrap();
        let mut out = Closed::from_tsv(LIST, LOANS, "", &mut methods).unwrap();
        assert!(methods.is_empty());
        out.holders = ["Thing".to_owned()].into();
        out
    }

    #[test]
    fn a_tag_has_what_its_payload_leads_to() {
        let owners = "type\toriginal\tsize\tcrate\tside\tsource\nPear\tpear\t8\ta\tb\tt\nSeed\tseed\t8\ta\tb\tt\nTree\ttree\t4\ta\tb\tt\n";
        let fields = "type\tfield\toffset\twidth\trust_type\tpointee\tsource\nPear\tseed\t0\t4\tu32\tSeed\tt\nPear\tnext\t4\t4\tu32\tPear\tt\nSeed\tshell\t0\t4\tu32\tTree\tt\nTree\tpear\t0\t4\tu32\tPear\tt\n";
        let owners = crate::owners::Table::from_tsv(owners, fields).unwrap();
        let mut closed = Closed::default();
        closed.hold(&owners, &[], &BTreeMap::new());
        assert!(closed.owned.is_empty());
        closed.hold(&owners, &[], &[("Fruit".into(), vec!["Pear".into()])].into());
        let has = |ty: &str, field: &str| closed.owned.contains(&(ty.into(), field.into()));
        assert!(has("Pear", "seed"));
        assert_eq!(closed.tagged, closed.owned);
        // One of these would be inside itself.
        assert!(!has("Pear", "next"));
        assert!(!(has("Pear", "seed") && has("Seed", "shell") && has("Tree", "pear")));
    }

    #[test]
    fn every_table_needs_every_method() {
        let mut methods = methods::from_tsv(METHODS).unwrap();
        let short = LIST.trim_end().rsplit_once('\n').unwrap().0;
        let why = Closed::from_tsv(short, "", "", &mut methods).unwrap_err();
        assert!(why.contains("nothing at 12"), "{why}");
    }

    #[test]
    fn one_function_for_all_tables_needs_no_choice() {
        let closed = closed();
        assert_eq!(closed.target(12), 0x1300);
        assert_eq!(closed.target(8), 0x2008);
    }

    #[test]
    fn a_choice_checks_and_calls_each_function() {
        let inputs: Vec<_> = super::super::super::lift::INPUTS
            .iter()
            .map(|n| ((*n).to_owned(), Type::U32))
            .collect();
        for results in [1, 3] {
            let parts = [(0x2000, 0x1100, results), (0x3000, 0x1200, 1), (0x4000, 0x1300, 1)];
            let f = choose(inputs.clone(), &parts);
            crate::ir::checked_inputs(&f, super::super::super::STACK).unwrap();
            let Exit::Branch { no, .. } = &f.body.exit else {
                panic!("no test")
            };
            assert!(matches!(no.exit, Exit::Branch { .. }));
        }
    }

    #[test]
    fn a_table_becomes_a_variant() {
        let mut b: syn::Block = parse_quote!({ x.table == 0x2000u32 && y.other == 0x2000u32 });
        closed().name(&mut b);
        let want: syn::Block = parse_quote!({ x.table == Kind::One && y.other == 0x2000u32 });
        let text = |b: &syn::Block| super::super::flow::text(b);
        assert_eq!(text(&b), text(&want));
    }

    #[test]
    fn a_signature_ties_what_is_kept_to_its_list() {
        let c = closed();
        let same = "pub fn f(shelf: &Shelf, n: u32) -> u32";
        assert_eq!(c.signature(same, false), same);
        assert_eq!(
            c.signature("pub fn f(shelf: &Shelf, x: &mut Thing)", false),
            "pub fn f<'t>(shelf: &'t Shelf, x: &mut Thing<'t>)"
        );
        assert_eq!(
            c.signature("pub fn f(&mut self, shelf: &Shelf)", true),
            "pub fn f(&mut self, shelf: &'t Shelf)"
        );
        assert_eq!(
            c.signature("pub fn f<'a>(x: &'a Thing) -> &'t Part", false),
            "pub fn f<'a, 't>(x: &'a Thing<'t>) -> &'t Part"
        );
    }

    #[test]
    fn the_replay_hears_of_each_selection() {
        let c = closed();
        let mut b: syn::Block =
            parse_quote!({ self.row = n; self.chosen = Some(&shelf.rows[0].part); });
        assert!(c.selects(&b));
        c.note(&mut b);
        assert!(super::super::flow::text(&b.stmts[1]).contains("crate :: selected"));
        let mut other: syn::Block = parse_quote!({ self.row = n; });
        c.note(&mut other);
        assert_eq!(other.stmts.len(), 1);
    }
}

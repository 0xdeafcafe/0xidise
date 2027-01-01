//! Fields that hold the address of another object.
//!
//! What such a field becomes depends on who owns the object it leads to.
//!
//! * Its own object, as a table says: a buffer, a row (something steps from one
//!   element to the next), the object behind `parents.tsv` or `loans.tsv`, a
//!   tag. The field has the object, a `Vec` or a borrow, as before.
//! * Any other object: a handle. The field keeps the word that says which
//!   object it is, 0 for none, and [handles](crate::binary::clean::handles)
//!   gives that word a type such as `PartHandle`. So no struct ever has another
//!   one inside through a field of four bytes, and a type can lead to itself.
//!
//! A handle is a plain word to everything here, so it is
//!
//! * copied, returned, passed on and stored as that word (`x.next = y.next`),
//! * tested for none as `x.next == PartHandle::NULL`, and
//! * compared with another handle as `x.next == y.next`,
//!
//! all without the object. A function that follows one gets the object from its
//! caller, as a parameter after all others. That is null as the handle can be:
//!
//! ```text
//! let p = [x + 8]; [p + 4]        next.ok_or(Outside::Null)?.size
//! let p = [x + 8]; [p + 4] = n    next.as_deref_mut().ok_or(Outside::Null)?.size = n
//! ```
//!
//! with `next: Option<&Part>` or `mut next: Option<&mut Part>`. A handle of that
//! object is followed the same way, as `next_owner`. A caller that has the
//! parameter hands it on, and one that has not gets it as well. In the end it
//! is the caller outside the group that looks up which object the handle means.
//! Every caller has to be able to say which one that is, so a [Link] is the way
//! from an input or an owner to the field. A global row can also be selected
//! by an immutable integer input, optionally masked to its index bits.
//!
//! An input can be a handle too. If a caller hands on a handle and the callee
//! does not follow it on every way ([surely]), null has to get there: the input
//! stays the word, and the callee has the object beside it, as if the input were
//! a field. A callee that follows it for certain takes a reference, as the
//! original fails on null there as well.
//!
//! What a handle leads to can be something that the function has already: `x`
//! itself, what another handle leads to, or a part of a global. In Rust one of
//! them could not change then. So of two such objects that may overlap, as they
//! have one type or one has the type of the other inside, none may be written,
//! here or in a callee ([Walk::apart]). Shared references can overlap, and the
//! replay lets them. Two inputs that are references both say what they always
//! did: whoever calls has two objects.
//!
//! What the payload of a tag leads to is in the tag, by value. No table says
//! that the program has no other way to that object, so the same goes for it:
//! a function that follows such a field and writes something that may be the
//! same object is refused, as is one that writes through one field what it
//! reads through another. A field like that has no null either. The original
//! fails if it follows null, so a function that follows the field on every way
//! needs none. One that can go on without, or hands the address to something
//! that can, is refused.
//!
//! Refused, each with its own reason:
//!
//! * a handle of an object that the function only finds itself, for example
//!   by an index from a call result or a changing local,
//! * a variable that goes from one object to the next, which needs the
//!   collection they are in,
//! * a handle that is followed after the function changed it,
//! * an address of an object that is stored in or compared with a handle, as a
//!   reference does not tell which object it is,
//! * the same object as two parameters of one call, if one of them changes it,
//! * two objects that may overlap, if one of them is written,
//! * an address from the payload of a tag that the function may not follow,
//! * a handle that can be null for an input that another caller gives an
//!   object, as the input can only be one of both.

use super::{
    BTreeMap, BTreeSet, Expr, Outcome, Place, Pointer, Sum, Tables, To, Walk, bare,
    ident_expr, number, parse_quote, path_name, snake, text,
};
use crate::owners::{Field, Kind, Table};
use syn::visit::Visit;
use syn::visit_mut::{self, VisitMut};
use syn::{Block, Pat, Stmt};

/// How often a function can go on from one handle to the next.
const DEPTH: usize = 4;

/// The way from what a function is given to a handle that it follows.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::binary::clean) struct Link {
    /// The input, owner or other such parameter that it starts at.
    pub root: String,
    /// The fields from there, the handle last, as they follow the root.
    pub tail: String,
    /// The replay must select the same row before it sets the handle.
    pub selection: Option<Selection>,
    /// The type with the handle, and the field.
    pub held: (String, String),
    /// What the handle leads to.
    pub ty: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::binary::clean) struct Selection {
    pub row: String,
    pub input: String,
    pub mask: u32,
    pub field: String,
}

impl Selection {
    pub fn index(&self, prefix: &str) -> String {
        format!("({prefix}{} & {}u32) as usize", self.input, self.mask)
    }

    /// Path in the replay world, and the condition for that row to exist.
    pub fn replay(&self, root: &str) -> (String, String) {
        let index = self.index("raw_");
        let row = format!("{root}{}", self.row);
        let mut valid = format!("({index}) < {row}.len()");
        if let Some((first, _)) = row.split_once("[0]") {
            valid = format!("!{first}.is_empty() && {valid}");
        }
        (format!("{row}[{index}].{}", self.field), valid)
    }
}

/// Something behind the payload of a tag that a function follows: what it
/// starts at, the way as that function has it, its type, and whether the way
/// goes through a tag of several kinds, which nothing can write through.
pub(super) type Behind = (String, String, String, bool);

/// A handle that something changed: where it starts, its type and field.
pub(super) type Changed = (String, String, String);

/// A parameter as a signature has it. Handing on a borrow to change something
/// changes the parameter itself.
pub(in crate::binary::clean) fn parameter(name: &str, ty: &str) -> String {
    let by = if ty.starts_with("Option<&mut ") {
        "mut "
    } else {
        ""
    };
    format!("{by}{name}: {ty}")
}

/// Whether an object of type `from` has one of type `to` inside. `owned` says
/// which fields have what they lead to.
pub(in crate::binary::clean) fn contains(
    owners: &Table,
    from: &str,
    to: &str,
    owned: &dyn Fn(&str, &Field) -> bool,
) -> bool {
    let mut seen = BTreeSet::new();
    let mut work = vec![from.to_owned()];
    while let Some(ty) = work.pop() {
        if ty == to {
            return true;
        }
        let fields = owners.types.get(&ty).map_or(&[][..], |o| &o.fields);
        if !seen.insert(ty.clone()) {
            continue;
        }
        for f in fields {
            work.extend(inner(&f.kind).map(str::to_owned));
            work.extend(f.pointee.clone().filter(|_| owned(&ty, f)));
        }
    }
    false
}

/// The object that a field has inside, or that its elements are.
pub(in crate::binary::clean) fn inner(kind: &Kind) -> Option<&str> {
    match kind {
        Kind::Owner(ty) => Some(ty),
        Kind::Array(element, _) => inner(element),
        Kind::Scalar(_) | Kind::Unknown => None,
    }
}

impl Tables<'_> {
    /// What a field leads to without owning it. It holds a handle, or a row of
    /// them.
    pub fn handle<'f>(&self, owner: &str, f: &'f Field) -> Option<&'f str> {
        let ty = f.pointee.as_deref()?;
        let key = (owner.to_owned(), f.name.clone());
        let through = |p: &super::Parent| p.owner == owner && p.through == f.name;
        let has = self.variants.contains_key(ty)
            || self.traits.contains(ty)
            || self.buffers.contains_key(&key)
            || self.positions.contains_key(&key)
            || self.parents.contains_key(&key)
            || self.parents.values().any(through)
            || self.closed.loans.contains_key(&key)
            || self.closed.owned.contains(&key)
            || self.closed.kind_of(owner, &f.name).is_some()
            || self.callbacks.field(owner, &f.name).is_some()
            || self.globals.iter().any(|g| g.owner == owner);
        (!has && Self::word(f).is_some()).then_some(ty)
    }

    /// What a field leads to and has as its own.
    pub fn owned<'f>(&self, owner: &str, f: &'f Field) -> Option<&'f String> {
        // Fewer bytes are no address, whatever the table says.
        let ty = f.pointee.as_ref().filter(|_| f.width >= 4)?;
        self.handle(owner, f).is_none().then_some(ty)
    }

    /// Every type that an object can have inside, its own among them. `tagged`
    /// says whether what a payload leads to counts.
    fn inside(
        &self,
        many: &BTreeSet<(String, String)>,
        ty: &str,
        tagged: bool,
    ) -> BTreeSet<String> {
        let mut seen = BTreeSet::new();
        let mut work = vec![ty.to_owned()];
        while let Some(ty) = work.pop() {
            if !seen.insert(ty.clone()) {
                continue;
            }
            work.extend(self.variants.get(&ty).into_iter().flatten().cloned());
            let globals = self.globals.iter().filter(|g| g.owner == ty);
            work.extend(globals.map(|g| g.rust_type.clone()));
            for f in self.owners.types.get(&ty).map_or(&[][..], |o| &o.fields) {
                let mut kind = &f.kind;
                while let Kind::Array(element, _) = kind {
                    kind = element;
                }
                match kind {
                    Kind::Owner(one) | Kind::Scalar(one) => work.push(one.clone()),
                    _ => {}
                }
                let key = (ty.clone(), f.name.clone());
                if !tagged && self.closed.tagged.contains(&key) {
                    continue;
                }
                let row = f.pointee.as_ref().filter(|_| many.contains(&key));
                work.extend(row.or(self.owned(&ty, f)).cloned());
                work.extend(self.buffers.get(&key).map(|b| b.element.clone()));
            }
        }
        seen
    }

    /// The words that a field of handles is.
    pub fn word(f: &Field) -> Option<Kind> {
        let one = || Kind::Scalar("u32".into());
        match &f.kind {
            _ if f.width == 4 => Some(one()),
            Kind::Array(element, n) if inner(element).is_none() && f.width == 4 * n => {
                Some(Kind::Array(Box::new(one()), *n))
            }
            _ => None,
        }
    }
}

/// Whether something inside can leave what is around it.
struct Leaves(bool);
impl<'a> Visit<'a> for Leaves {
    fn visit_expr_return(&mut self, _: &'a syn::ExprReturn) {
        self.0 = true;
    }
    fn visit_expr_break(&mut self, _: &'a syn::ExprBreak) {
        self.0 = true;
    }
}

/// Finds which of some variables the code follows for certain.
struct Find<'f> {
    symbols: &'f BTreeMap<String, u32>,
    signatures: &'f BTreeMap<u32, Vec<String>>,
    /// Variables that still hold one of them.
    same: BTreeMap<String, String>,
    /// Nothing from here on is certain to run.
    left: bool,
    followed: BTreeSet<String>,
    /// Callee, its input, and the variable that it gets.
    handed: Vec<(u32, String, String)>,
}

impl Find<'_> {
    /// The same from here, with nothing found yet.
    fn again(&self) -> Self {
        Self {
            same: self.same.clone(),
            followed: BTreeSet::new(),
            handed: Vec::new(),
            ..*self
        }
    }
    /// Skip what may not run.
    fn maybe(&mut self, b: &Block) {
        let mut leaves = Leaves(false);
        leaves.visit_block(b);
        self.left |= leaves.0;
        for name in super::steps::assigned(b) {
            self.same.remove(&name);
        }
    }
    fn input(&self, e: &Expr) -> Option<String> {
        match bare(e) {
            Expr::MethodCall(m) if m.method == "wrapping_add" => {
                let more = || m.args.first().and_then(|e| self.input(e));
                self.input(&m.receiver).or_else(more)
            }
            Expr::MethodCall(m) if m.method == "wrapping_sub" => self.input(&m.receiver),
            e => self.same.get(&path_name(e)?).cloned(),
        }
    }
}
impl<'a> Visit<'a> for Find<'_> {
    fn visit_expr_if(&mut self, i: &'a syn::ExprIf) {
        self.visit_expr(&i.cond);
        if let Some((_, e)) = i.else_branch.as_ref().filter(|_| !self.left) {
            // One of both runs.
            let (mut yes, mut no) = (self.again(), self.again());
            yes.visit_block(&i.then_branch);
            no.visit_expr(e);
            let both = yes.followed.intersection(&no.followed);
            self.followed.extend(both.cloned());
        }
        self.maybe(&i.then_branch);
        if let Some((_, e)) = &i.else_branch {
            self.maybe(&parse_quote!({ #e }));
        }
    }
    fn visit_expr_while(&mut self, w: &'a syn::ExprWhile) {
        self.maybe(&w.body);
    }
    fn visit_expr_loop(&mut self, l: &'a syn::ExprLoop) {
        self.maybe(&l.body);
    }
    fn visit_expr_for_loop(&mut self, l: &'a syn::ExprForLoop) {
        self.maybe(&l.body);
    }
    fn visit_expr_match(&mut self, m: &'a syn::ExprMatch) {
        self.visit_expr(&m.expr);
        for arm in &m.arms {
            let e = &arm.body;
            self.maybe(&parse_quote!({ #e }));
        }
    }
    fn visit_expr_closure(&mut self, _: &'a syn::ExprClosure) {}
    fn visit_expr_binary(&mut self, b: &'a syn::ExprBinary) {
        self.visit_expr(&b.left);
        if !matches!(b.op, syn::BinOp::And(_) | syn::BinOp::Or(_)) {
            self.visit_expr(&b.right);
        }
    }
    fn visit_expr_return(&mut self, r: &'a syn::ExprReturn) {
        syn::visit::visit_expr_return(self, r);
        self.left = true;
    }
    fn visit_expr_break(&mut self, _: &'a syn::ExprBreak) {
        self.left = true;
    }
    fn visit_local(&mut self, l: &'a syn::Local) {
        syn::visit::visit_local(self, l);
        let Pat::Ident(p) = &l.pat else { return };
        let name = p.ident.to_string();
        let from = l.init.as_ref().and_then(|i| path_name(&i.expr));
        match from.and_then(|from| self.same.get(&from).cloned()) {
            Some(input) => _ = self.same.insert(name, input),
            None => _ = self.same.remove(&name),
        }
    }
    fn visit_expr_assign(&mut self, a: &'a syn::ExprAssign) {
        self.visit_expr(&a.right);
        self.visit_expr(&a.left);
        let gone: Vec<_> = match &*a.left {
            Expr::Tuple(t) => t.elems.iter().filter_map(path_name).collect(),
            e => path_name(e).into_iter().collect(),
        };
        for name in gone {
            self.same.remove(&name);
        }
    }
    fn visit_expr_method_call(&mut self, m: &'a syn::ExprMethodCall) {
        syn::visit::visit_expr_method_call(self, m);
        if !self.left
            && path_name(&m.receiver).as_deref() == Some("memory")
            && (m.method == "read" || m.method == "write")
        {
            let input = m.args.first().and_then(|at| self.input(at));
            self.followed.extend(input);
        }
    }
    fn visit_expr_call(&mut self, c: &'a syn::ExprCall) {
        syn::visit::visit_expr_call(self, c);
        let Expr::Path(p) = &*c.func else { return };
        let last = p.path.segments.last().map(|s| s.ident.to_string());
        let id = last.and_then(|name| self.symbols.get(&name));
        let Some((id, names)) = id.and_then(|id| Some((*id, self.signatures.get(id)?))) else {
            return;
        };
        if self.left {
            return;
        }
        let args = c.args.iter();
        let args = args.filter(|a| path_name(a).as_deref() != Some("memory"));
        for (name, a) in names.iter().zip(args) {
            if let Some(input) = path_name(a).and_then(|a| self.same.get(&a)) {
                self.handed.push((id, name.clone(), input.clone()));
            }
        }
    }
}

/// Whether the original follows a variable on every way from where it is set.
fn follows(
    b: &Block,
    name: &str,
    symbols: &BTreeMap<String, u32>,
    signatures: &BTreeMap<u32, Vec<String>>,
    sure: &BTreeSet<(u32, String)>,
) -> bool {
    struct After<'n, 'a>(&'n str, Vec<&'a [Stmt]>);
    impl<'a> Visit<'a> for After<'_, 'a> {
        fn visit_block(&mut self, b: &'a Block) {
            for (n, s) in b.stmts.iter().enumerate() {
                if let Stmt::Local(l) = s
                    && let Pat::Ident(p) = &l.pat
                    && p.ident == self.0
                {
                    self.1.push(&b.stmts[n + 1..]);
                }
            }
            syn::visit::visit_block(self, b);
        }
    }
    let mut after = After(name, Vec::new());
    after.visit_block(b);
    let mut all = after.1.iter();
    !after.1.is_empty()
        && all.all(|stmts| {
            let mut find = Find {
                symbols,
                signatures,
                same: [(name.to_owned(), name.to_owned())].into(),
                left: false,
                followed: BTreeSet::new(),
                handed: Vec::new(),
            };
            stmts.iter().for_each(|s| find.visit_stmt(s));
            let mut handed = find.handed.into_iter();
            !find.followed.is_empty() || handed.any(|(id, input, _)| sure.contains(&(id, input)))
        })
}

/// Inputs that a function follows on every way through it, so that the
/// original fails if they are null. In doubt an input is not among them.
pub(super) fn surely(
    functions: &BTreeMap<u32, syn::ItemFn>,
    symbols: &BTreeMap<String, u32>,
    signatures: &BTreeMap<u32, Vec<String>>,
) -> BTreeSet<(u32, String)> {
    let mut out = BTreeSet::new();
    let mut handed = Vec::new();
    for (&id, f) in functions {
        let names = signatures.get(&id).into_iter().flatten();
        let mut find = Find {
            symbols,
            signatures,
            same: names.map(|n| (n.clone(), n.clone())).collect(),
            left: false,
            followed: BTreeSet::new(),
            handed: Vec::new(),
        };
        find.visit_block(&f.block);
        out.extend(find.followed.into_iter().map(|name| (id, name)));
        handed.extend(
            (find.handed.into_iter()).map(|(callee, input, own)| ((callee, input), (id, own))),
        );
    }
    loop {
        let before = out.len();
        for (to, from) in &handed {
            if out.contains(to) {
                out.insert(from.clone());
            }
        }
        if out.len() == before {
            return out;
        }
    }
}

/// The parameter in `next.ok_or(Outside::Null)?`, as [Walk::object_of] writes it.
pub(in crate::binary::clean) fn given(e: &Expr) -> Option<String> {
    let Expr::Try(t) = bare(e) else { return None };
    let Expr::MethodCall(m) = bare(&t.expr) else {
        return None;
    };
    if m.method != "ok_or" {
        return None;
    }
    match bare(&m.receiver) {
        Expr::MethodCall(m) if m.method == "as_deref_mut" => path_name(&m.receiver),
        e => path_name(e),
    }
}

/// A path as what it starts at, the text after that, and its parts.
#[derive(Default)]
struct Trail {
    root: String,
    tail: String,
    parts: Vec<String>,
}

fn trail(e: &Expr) -> Option<Trail> {
    let (mut out, part, text) = match bare(e) {
        Expr::Field(f) => {
            let name = text(&f.member);
            (trail(&f.base)?, name.clone(), format!(".{name}"))
        }
        Expr::Index(i) => {
            let n = number(&i.index)?.to_string();
            (trail(&i.expr)?, n.clone(), format!("[{n}]"))
        }
        e => {
            let root = path_name(e).or_else(|| given(e))?;
            return Some(Trail {
                root,
                ..Trail::default()
            });
        }
    };
    out.tail.push_str(&text);
    out.parts.push(part);
    Some(out)
}

fn is_place(part: &str) -> bool {
    part.starts_with(|c: char| c.is_ascii_digit())
}

/// Variables that move by a number of bytes, so they step through a row.
pub(super) fn stepping(b: &Block) -> BTreeSet<String> {
    #[derive(Default)]
    struct Find {
        lets: BTreeMap<String, Expr>,
        out: BTreeSet<String>,
    }
    impl Find {
        fn moves(&mut self, to: &Expr, value: &Expr) {
            let Some(name) = path_name(to) else { return };
            let value = path_name(value)
                .and_then(|n| self.lets.get(&n))
                .unwrap_or(value);
            if let Expr::MethodCall(m) = bare(value)
                && (m.method == "wrapping_add" || m.method == "wrapping_sub")
                && path_name(&m.receiver).as_ref() == Some(&name)
            {
                self.out.insert(name);
            }
        }
    }
    impl<'a> Visit<'a> for Find {
        fn visit_local(&mut self, l: &'a syn::Local) {
            if let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init) {
                self.lets.insert(p.ident.to_string(), (*init.expr).clone());
            }
            syn::visit::visit_local(self, l);
        }
        fn visit_expr_assign(&mut self, a: &'a syn::ExprAssign) {
            match (&*a.left, &*a.right) {
                (Expr::Tuple(l), Expr::Tuple(r)) => {
                    for (l, r) in l.elems.iter().zip(&r.elems) {
                        self.moves(l, r);
                    }
                }
                (l, r) => self.moves(l, r),
            }
            syn::visit::visit_expr_assign(self, a);
        }
    }
    let mut find = Find::default();
    find.visit_block(b);
    find.out
}

/// Drop the handles that were only read to be followed.
pub(super) fn prune(b: &mut Block, loose: &BTreeSet<String>) {
    struct Read(BTreeSet<String>);
    impl<'a> Visit<'a> for Read {
        fn visit_expr_path(&mut self, p: &'a syn::ExprPath) {
            self.0.extend(p.path.get_ident().map(ToString::to_string));
        }
    }
    struct Drop<'a>(&'a BTreeSet<String>, BTreeSet<String>, bool);
    impl VisitMut for Drop<'_> {
        fn visit_block_mut(&mut self, b: &mut Block) {
            let count = b.stmts.len();
            b.stmts.retain(|s| {
                let Stmt::Local(l) = s else { return true };
                let Pat::Ident(p) = &l.pat else { return true };
                let name = p.ident.to_string();
                !self.0.contains(&name) || self.1.contains(&name)
            });
            self.2 |= b.stmts.len() != count;
            visit_mut::visit_block_mut(self, b);
        }
    }
    while !loose.is_empty() {
        let mut read = Read(BTreeSet::new());
        read.visit_block(b);
        let mut drop = Drop(loose, read.0, false);
        drop.visit_block_mut(b);
        if !drop.2 {
            return;
        }
    }
}

impl Walk<'_> {
    /// Start from the links that the last round found. One to a field that
    /// turned out to have a row is none.
    pub(super) fn relearn(&mut self) {
        let old = self.known.links.get(&self.id).cloned().unwrap_or_default();
        let mut dropped = BTreeSet::new();
        for (name, link) in old {
            // An input is either a handle, which leads to an object, or that
            // object. A link that took it for the other goes, with all after it.
            let handle = self.known.hands(&(self.id, link.root.clone())).is_some();
            let input = self.signatures[&self.id].contains(&link.root);
            if self.known.many.contains(&link.held)
                || dropped.contains(&link.root)
                || input && handle != link.tail.is_empty()
            {
                dropped.insert(name.clone());
                let key = (self.id, name);
                self.next.inputs.remove(&key);
                self.next.written.remove(&key);
                if let Some(all) = self.next.links.get_mut(&self.id) {
                    all.remove(&key.1);
                }
            } else {
                self.links.insert(name, link);
            }
        }
    }

    /// Start from an input that is a handle. True if it is one.
    pub(super) fn handed(&mut self, name: &str, block: &Block) -> bool {
        let key = (self.id, name.to_owned());
        let Some(ty) = self.known.hands(&key).cloned() else {
            return false;
        };
        // It may have been a reference before.
        self.next.inputs.remove(&key);
        self.next.written.remove(&key);
        if let Some(all) = self.next.relinks.get_mut(&self.id) {
            all.retain(|(root, ..)| root != name);
        }
        let held = (String::new(), name.to_owned());
        let link = match super::steps::assigned(block).contains(name) {
            true => Err(format!(
                "`{name}` goes from one {ty} to the next, which needs the collection they are in"
            )),
            false => self.object_of(&ident_expr(name), &held, &ty),
        };
        self.vars.entry(name.to_owned()).or_default().link = Some(link);
        true
    }

    /// Hand a word on to an input, if the input is a handle or has to become
    /// one. None if the callee takes the object itself. Otherwise says what the
    /// handle leads to, or None for the number 0.
    pub(super) fn hand(
        &mut self,
        key: &(u32, String),
        sum: &Sum,
        typed: bool,
    ) -> Option<Option<Pointer>> {
        let (id, name) = key;
        let handle = self.known.hands(key).cloned();
        if self.address(sum) {
            if self.next.handed.contains_key(key) {
                self.next.addressed.insert(key.clone());
            }
            return None;
        }
        let to = match self.led(sum) {
            true => self.handle_in(sum).map(|(_, p)| p),
            false => None,
        };
        let Some(p) = to else {
            handle.as_ref()?;
            if sum.terms.is_empty() && sum.constant == 0 {
                return Some(None);
            }
            let why = self.unled(sum);
            self.fail(why.unwrap_or_else(|| {
                format!("passes a word for `{name}` of {id:08x}, and nothing tells which object it means")
            }));
            return Some(None);
        };
        let ty = p.to.owner().to_owned();
        if let Some(other) = handle.filter(|other| *other != ty) {
            self.fail(format!(
                "passes {ty} for `{name}` of {id:08x}, which takes {other}"
            ));
        }
        if self.known.hands(key).is_none() {
            if !typed || self.known.sure.contains(key) || self.known.raised.contains(key) {
                return None;
            }
            self.next.handed.entry(key.clone()).or_insert(ty);
            if self.known.addressed.contains(key) {
                self.fail(format!(
                    "passes a handle that can be null for `{name}` of {id:08x}, which others give an object"
                ));
            }
        }
        Some(Some(p))
    }

    /// Note that a variable leads to something behind the payload of a tag.
    pub(super) fn tagged(
        &mut self,
        name: &str,
        root: &str,
        path: &Expr,
        held: Option<&(String, String)>,
        ty: &str,
    ) {
        let Some(held) = held.filter(|held| self.tables.closed.tagged.contains(*held)) else {
            return;
        };
        // `tag.pear()?` only lends what it has.
        struct Kinds<'k>(&'k BTreeMap<String, Vec<String>>, bool);
        impl<'a> Visit<'a> for Kinds<'_> {
            fn visit_expr_method_call(&mut self, m: &'a syn::ExprMethodCall) {
                let mut kinds = self.0.values().flatten();
                self.1 |= kinds.any(|kind| m.method == super::variant(kind));
                syn::visit::visit_expr_method_call(self, m);
            }
        }
        let mut kinds = Kinds(self.tables.variants, false);
        kinds.visit_expr(path);
        let what = text(path).replace(' ', "");
        let all = self.next.behind.entry(self.id).or_default();
        all.insert((root.to_owned(), what, ty.to_owned(), kinds.1));
        // A row can be empty instead.
        if !self.known.many.contains(held) {
            self.nullable.push((name.to_owned(), held.clone()));
        }
    }

    /// Refuse to go on with an address from a tag that can be null.
    pub(super) fn never_null(&mut self, block: &Block) {
        for (name, (owner, field)) in std::mem::take(&mut self.nullable) {
            let sure = &self.known.sure;
            if !follows(block, &name, self.symbols, self.signatures, sure) {
                self.fail(format!(
                    "reads {owner}.{field} and can go on without following it, and a tag has no null there"
                ));
            }
        }
    }

    /// Refuse to write one of two objects that may be the same or one inside
    /// the other, if a handle or the payload of a tag leads to one of them.
    /// What callees reach is among the inputs and owners here.
    pub(super) fn apart(&mut self) {
        let known = self.known;
        let id = self.id;
        let none = BTreeMap::new();
        let links = known.links.get(&id).unwrap_or(&none);
        let behind: Vec<_> = known.behind.get(&id).into_iter().flatten().collect();
        if links.is_empty() && behind.is_empty() {
            return;
        }
        let mut all: Vec<(&str, &str, bool)> = Vec::new();
        for (root, written) in known.roots.get(&id).into_iter().flatten() {
            if let Some(g) = self.tables.globals.of_root(root) {
                all.push((root, &g.owner, *written));
            }
        }
        let inputs = known.inputs.range((id, String::new())..);
        for (key, ty) in inputs.take_while(|((of, _), _)| *of == id) {
            let ty = super::element(ty).unwrap_or(ty);
            all.push((&key.1, ty, known.written.contains(key)));
        }
        let inside: Vec<_> = (all.iter())
            .map(|(_, ty, _)| self.tables.inside(known.many.all(), ty, true))
            .collect();
        let mut why = None;
        for (n, (a, ty, first)) in all.iter().enumerate() {
            for (m, (b, other, second)) in all.iter().enumerate().skip(n + 1) {
                let handle = links.contains_key(*a) || links.contains_key(*b);
                let overlap = inside[n].contains(*other) || inside[m].contains(*ty);
                if handle && overlap && (*first || *second) {
                    let changed = if *first { a } else { b };
                    why.get_or_insert(format!(
                        "changes `{changed}`, and `{a}` ({ty}) and `{b}` ({other}) can be the same object"
                    ));
                }
            }
        }
        // Without what payloads lead to, which is compared by itself.
        let within = |ty: &str| self.tables.inside(known.many.all(), ty, false);
        let own: Vec<_> = match behind.is_empty() {
            true => Vec::new(),
            false => all.iter().map(|(_, ty, _)| within(ty)).collect(),
        };
        let parts: Vec<_> = behind.iter().map(|(_, _, ty, _)| within(ty)).collect();
        // Whether the function may write what is behind a payload.
        let changes = |(root, _, _, fixed): &Behind| {
            !fixed
                && all
                    .iter()
                    .any(|(name, _, written)| name == root && *written)
        };
        for (n, one) in behind.iter().enumerate() {
            let (root, what, ty, _) = *one;
            for (m, (name, other, written)) in all.iter().enumerate() {
                let overlap = parts[n].contains(*other) || own[m].contains(ty);
                let changed = *written || name != root && changes(*one);
                if overlap && changed {
                    why.get_or_insert(format!(
                        "follows `{what}` ({ty}) from a tag, and `{name}` ({other}) can be the same object, and one of them changes"
                    ));
                }
            }
            for (m, two) in behind.iter().enumerate().skip(n + 1) {
                let (_, other, second, _) = *two;
                let overlap = parts[n].contains(second) || parts[m].contains(ty);
                if overlap && (changes(*one) || changes(*two)) {
                    why.get_or_insert(format!(
                        "follows `{what}` ({ty}) and `{other}` ({second}) from a tag, which can be the same object, and one of them can change"
                    ));
                }
            }
        }
        if let Some(why) = why {
            self.fail(why);
        }
    }

    /// Note that a field leads to more than one object. Says so.
    pub(super) fn row_in(&mut self, held: &(String, String), ty: &str) -> String {
        let (owner, field) = held;
        if owner.is_empty() {
            return format!("`{field}` leads to a row");
        }
        // An index proves where the handle is, not that the object it
        // points to owns a row. Inferring that from a failed projection
        // changes the field for *every* caller, including moving cursors.
        if self.links.values().any(|link| link.held == *held && link.selection.is_some()) {
            return format!("indexed {owner}.{field} does not prove a row of {ty}");
        }
        let has = |owner: &str, f: &Field| {
            let key = (owner.to_owned(), f.name.clone());
            self.known.many.contains(&key) || self.tables.owned(owner, f).is_some()
        };
        if contains(self.tables.owners, ty, owner, &has) {
            return format!("{owner}.{field} leads to a row of what it is in itself");
        }
        self.next.many.insert(held.clone());
        format!("{owner}.{field} leads to a row")
    }

    /// What a variable that was just read from a handle leads to.
    pub(super) fn follow(&mut self, name: &str, mutable: bool, place: &Place) {
        let (Some(ty), Some(held)) = (&place.link, &place.held) else {
            return;
        };
        self.loose.insert(name.to_owned());
        let link = match mutable {
            false => self.object_of(&place.path, held, ty),
            true => Err(self.moving(name, held, ty)),
        };
        self.vars.entry(name.to_owned()).or_default().link = Some(link);
    }

    /// Why a variable that changes leads nowhere.
    fn moving(&mut self, name: &str, held: &(String, String), ty: &str) -> String {
        if self.stepping.contains(name) {
            let why = self.row_in(held, ty);
            self.fail(why.clone());
            return why;
        }
        format!("`{name}` goes from one {ty} to the next, which needs the collection they are in")
    }

    /// The same for a variable that is set to another one, or to a sum.
    pub(super) fn copied(&mut self, name: &str, mutable: bool, sum: &Sum) {
        let linked = |t: &(u32, String, Expr)| self.vars.get(&t.1).and_then(|v| v.link.clone());
        let mut links: Vec<_> = sum.terms.iter().filter_map(linked).collect();
        if links.is_empty() {
            return;
        }
        self.loose.insert(name.to_owned());
        // A sum leads on by itself.
        if sum.constant != 0 || sum.terms.len() != 1 || sum.terms[0].0 != 1 {
            return;
        }
        let mut link = links.remove(0);
        if let (true, Ok(p)) = (mutable, &link)
            && let Some(held) = p.held.clone()
        {
            let ty = p.to.owner().to_owned();
            link = Err(self.moving(name, &held, &ty));
        }
        self.vars.entry(name.to_owned()).or_default().link = Some(link);
    }

    /// Whether a sum is a handle that this function can follow, and no more.
    pub(super) fn led(&self, sum: &Sum) -> bool {
        let [(1, name, _)] = &sum.terms[..] else {
            return false;
        };
        let var = self.vars.get(name);
        sum.constant == 0 && var.is_some_and(|v| matches!(v.link, Some(Ok(_))))
    }

    /// The handle in a sum that has no other address, and its place there.
    pub(super) fn handle_in(&self, sum: &Sum) -> Option<(usize, Pointer)> {
        let found = sum.terms.iter().enumerate().filter_map(|(i, t)| {
            let link = self.vars.get(&t.1)?.link.as_ref()?;
            (t.0 == 1).then(|| Some((i, link.as_ref().ok()?.clone())))?
        });
        let mut found = found.collect::<Vec<_>>();
        (found.len() == 1).then(|| found.remove(0))
    }

    /// Why a sum without a base has none, if it is a handle or an input that a
    /// caller can say more about.
    pub(super) fn unled(&mut self, sum: &Sum) -> Option<String> {
        let terms = || sum.terms.iter().filter(|t| t.0 == 1);
        let why = terms().find_map(|t| match &self.vars.get(&t.1)?.link {
            Some(Err(why)) => Some(why.clone()),
            _ => None,
        });
        if why.is_some() {
            return why;
        }
        let inputs = terms().filter_map(|t| path_name(&t.2));
        let inputs = inputs.filter(|name| self.signatures[&self.id].contains(name));
        if let [input] = &inputs.collect::<Vec<_>>()[..] {
            self.next.based.insert((self.id, input.clone()));
        }
        None
    }

    /// A caller can project a handle from a global row using an unmodified
    /// input. Follow only immutable aliases, never loads or loop variables.
    fn selected(&self, path: &Expr) -> Option<(Trail, Selection)> {
        let Expr::Field(field) = bare(path) else { return None };
        let Expr::Index(at) = bare(&field.base) else { return None };
        let mut t = trail(&at.expr)?;
        self.tables.globals.of_root(&t.root)?;
        // A global pointer may itself have become a row. Its first element
        // is the only intermediate subscript the replay knows how to check.
        if t.parts.iter().enumerate().any(|(i, part)| {
            is_place(part) && !(i == 1 && part == "0")
        }) {
            return None;
        }
        let Expr::Cast(cast) = bare(&at.index) else { return None };
        if text(&cast.ty) != "usize" {
            return None;
        }
        let mut e = bare(&cast.expr);
        let mut mask = u32::MAX;
        let mut seen = BTreeSet::new();
        let input = loop {
            match e {
                Expr::Binary(b) if matches!(b.op, syn::BinOp::BitAnd(_)) => {
                    mask &= u32::try_from(number(&b.right)?).ok()?;
                    e = bare(&b.left);
                }
                Expr::Cast(c) => {
                    mask &= match text(&c.ty).as_str() {
                        "u32" => u32::MAX,
                        "u16" => u16::MAX as u32,
                        "u8" => u8::MAX as u32,
                        _ => return None,
                    };
                    e = bare(&c.expr);
                }
                _ => {
                    let name = path_name(e)?;
                    if !seen.insert(name.clone()) || self.stale.contains(&name) {
                        return None;
                    }
                    if self.signatures[&self.id].contains(&name) {
                        if self.vars.contains_key(&name) {
                            return None;
                        }
                        break name;
                    }
                    e = bare(self.vars.get(&name)?.value.as_ref()?);
                }
            }
        };
        let selection = Selection {
            row: t.tail.clone(),
            input,
            mask,
            field: text(&field.member),
        };
        t.tail.push_str(&format!("[{}].{}", selection.index(""), selection.field));
        t.parts.push(selection.field.clone());
        Some((t, selection))
    }

    /// The object that the handle at a path leads to. The caller passes it, so
    /// the path has to start at something that the caller knows.
    fn object_of(&mut self, path: &Expr, held: &(String, String), ty: &str) -> Outcome<Pointer> {
        let what = match held.0.is_empty() {
            true => format!("`{}`", held.1),
            false => format!("{}.{}", held.0, held.1),
        };
        let owner = |name: &str| self.tables.globals.of_root(name).is_some();
        let input = |name: &str| self.signatures[&self.id].iter().any(|n| n == name);
        let known = |t: &Trail| {
            let root = owner(&t.root) || input(&t.root) || self.links.contains_key(&t.root);
            root && !t.tail.starts_with('[') && !self.in_a_row(&t.parts)
        };
        let (t, selection) = if let Some(t) = trail(path).filter(known) {
            (t, None)
        } else if let Some((t, selection)) = self.selected(path) {
            (t, Some(selection))
        } else {
            return Err(format!(
                "follows {what} of an object that no caller can tell, so none can pass the {ty}"
            ));
        };
        let changed = (t.root.clone(), held.0.clone(), held.1.clone());
        if self.relinked.contains(&changed) {
            return Err(format!("follows {what} after it changed that"));
        }
        let up = |name: &String| self.links.get(name).map(|link| link.root.clone());
        if std::iter::successors(Some(t.root.clone()), up).count() > DEPTH {
            return Err(format!(
                "follows {what} from one {ty} to the next without an end"
            ));
        }
        let name = self.name_of(&t, ty);
        let link = Link {
            root: t.root,
            tail: t.tail,
            selection,
            held: held.clone(),
            ty: ty.to_owned(),
        };
        self.links.insert(name.clone(), link);
        let x = ident_expr(&name);
        let written = self.known.written.contains(&(self.id, name.clone()));
        Ok(Pointer {
            to: self.lead(ty.to_owned()),
            path: match written {
                true => parse_quote!(#x.as_deref_mut().ok_or(Outside::Null)?),
                false => parse_quote!(#x.ok_or(Outside::Null)?),
            },
            reference: true,
            root: name,
            held: Some(held.clone()),
        })
    }

    /// Whether a path goes through an element of a list, which can be missing.
    fn in_a_row(&self, parts: &[String]) -> bool {
        let list = |field: &str| {
            let buffers = self.tables.buffers.keys();
            let globals = self.tables.globals.iter().filter(|g| g.kind == "pointer");
            let mut all = (self.known.many.iter().chain(buffers).map(|(_, name)| name))
                .chain(globals.map(|g| &g.field));
            all.any(|name| name == field)
        };
        let mut pairs = parts.windows(2);
        pairs.any(|pair| is_place(&pair[1]) && list(pair[0].trim_start_matches("r#")))
    }

    /// The name of the parameter for a way to a handle: that of the field.
    fn name_of(&self, t: &Trail, ty: &str) -> String {
        let same = |link: &Link| link.root == t.root && link.tail == t.tail;
        if let Some((name, _)) = self.links.iter().find(|(_, link)| same(link)) {
            return name.clone();
        }
        let named = t.parts.iter().rposition(|part| !is_place(part));
        let (field, places) = t.parts.split_at(named.map_or(0, |n| n + 1));
        let field = field.last().map_or("", |f| f.trim_start_matches("r#"));
        let unnamed = crate::binary::clean::unnamed::index(field).is_some()
            || crate::owners::generated(field)
            || field.is_empty();
        let mut stem = if unnamed { snake(ty) } else { field.to_owned() };
        for n in places {
            stem = format!("{stem}_{n}");
        }
        if self.links.contains_key(&t.root) {
            stem = format!("{}_{stem}", t.root);
        }
        // The lifted code has such names, and Rust has others.
        if crate::binary::clean::names::made_up(&stem)
            || ["memory", "found"].contains(&stem.as_str())
            || syn::parse_str::<syn::Ident>(&stem).is_err()
        {
            stem.push_str("_object");
        }
        let taken = |name: &String| {
            self.links.contains_key(name)
                || self.signatures[&self.id].contains(name)
                || self.symbols.contains_key(name)
                || self.tables.globals.of_root(name).is_some()
        };
        let more = (2..).map(|n| format!("{stem}_{n}"));
        let mut all = std::iter::once(stem.clone()).chain(more);
        all.find(|name| !taken(name)).unwrap()
    }

    /// Take the object behind a handle as a parameter, once something uses it.
    pub(super) fn take(&mut self, name: &str) {
        let mut name = name.to_owned();
        while let Some(link) = self.links.get(&name).cloned() {
            if self.loops > 0 {
                let (owner, field) = link.held.clone();
                self.turn.0.insert((link.root.clone(), owner, field));
            }
            let key = (self.id, name.clone());
            self.next.inputs.entry(key).or_insert(link.ty.clone());
            let all = self.next.links.entry(self.id).or_default();
            all.insert(name, link.clone());
            name = link.root;
        }
    }

    /// Note that a handle has another value from here on.
    pub(super) fn relink(&mut self, root: &str, held: &(String, String)) {
        let changed = (root.to_owned(), held.0.clone(), held.1.clone());
        if self.loops > 0 {
            self.turn.1.insert(changed.clone());
        }
        let all = self.next.relinks.entry(self.id).or_default();
        all.insert(changed.clone());
        self.relinked.insert(changed);
    }

    /// Store a handle. True if the value is one.
    pub(super) fn keeps(&mut self, place: &Place, value: &Expr) -> bool {
        let (Some(ty), Some(held)) = (&place.link, &place.held) else {
            return true;
        };
        let sum = self.linear(value);
        if self.address(&sum) {
            self.fail(format!(
                "keeps the address of an object in {}.{}, and a reference does not tell which {ty} it is",
                held.0, held.1
            ));
            return false;
        }
        self.relink(&place.root, held);
        true
    }

    /// Leave a loop. What the end of its body changed, the start of it follows.
    pub(super) fn left(&mut self) {
        if self.loops > 0 {
            return;
        }
        let (followed, changed) = std::mem::take(&mut self.turn);
        if let Some((_, owner, field)) = followed.intersection(&changed).next() {
            self.fail(format!("follows {owner}.{field} in a loop that changes it"));
        }
    }

    /// The objects behind handles that a callee follows. `objects` are what its
    /// inputs get, `handed` what the handles among them lead to, and `used` the
    /// other roots that the call borrows, with whether it changes them.
    pub(super) fn linked(
        &mut self,
        id: u32,
        inputs: &[Expr],
        objects: &BTreeMap<String, Pointer>,
        handed: &BTreeMap<String, Option<Pointer>>,
        mut used: Vec<(String, bool)>,
    ) -> Vec<Expr> {
        let known = self.known;
        // None for what a handle leads to that is always null.
        let mut own = BTreeMap::<String, Option<Pointer>>::new();
        let mut args = Vec::new();
        for (name, link) in known.links.get(&id).into_iter().flatten() {
            let direct = match link.tail.is_empty() {
                true => handed.get(&link.root),
                false => None,
            };
            if matches!(direct.or_else(|| own.get(&link.root)), Some(None)) {
                own.insert(name.clone(), None);
                args.push(parse_quote!(None));
                continue;
            }
            let from = own.get(&link.root).and_then(Option::as_ref);
            let from = match from.or_else(|| objects.get(&link.root)) {
                Some(p) if !matches!(p.to, To::One(_)) => None,
                Some(p) => Some(text(&p.path)),
                None if self.is_owner(&link.root) => Some(link.root.clone()),
                None => None,
            };
            let path = from.and_then(|from| {
                let Some(s) = &link.selection else {
                    return syn::parse_str::<Expr>(&format!("{from}{}", link.tail)).ok();
                };
                // Substitute the actual word, never a similarly named caller
                // input. object_of proves it again in the caller's scope,
                // composing masks and rejecting mutable or loaded selectors.
                let signature = &self.signatures[&id];
                if inputs.len() != signature.len() {
                    return None;
                }
                let actual = &inputs[signature.iter().position(|n| n == &s.input)?];
                let row: Expr = syn::parse_str(&format!("{from}{}", s.row)).ok()?;
                let field: syn::Member = syn::parse_str(&s.field).ok()?;
                let mask = s.mask;
                Some(parse_quote!(#row[((#actual) & #mask) as usize].#field))
            });
            let found = match (direct, path) {
                (Some(Some(p)), _) => Ok(p.clone()),
                (_, Some(path)) => self.object_of(&path, &link.held, &link.ty),
                (_, None) => Err(format!(
                    "calls {id:08x}, which follows {}.{} of something else",
                    link.held.0, link.held.1
                )),
            };
            let p = match found {
                Ok(p) => p,
                Err(why) => {
                    self.fail(why);
                    continue;
                }
            };
            let written = |of: u32, name: &str| known.written.contains(&(of, name.to_owned()));
            let mutable = written(id, name);
            self.touch(&p.root, mutable);
            let twice = |(root, other): &(String, bool)| *root == p.root && (mutable || *other);
            if used.iter().any(twice) {
                self.fail(format!(
                    "passes `{}` twice to {id:08x}, which changes it",
                    p.root
                ));
            }
            used.push((p.root.clone(), mutable));
            let x = ident_expr(&p.root);
            args.push(match (mutable, written(self.id, &p.root)) {
                (true, _) => parse_quote!(#x.as_deref_mut()),
                (false, true) => parse_quote!(#x.as_deref()),
                (false, false) => x,
            });
            own.insert(name.clone(), Some(p));
        }
        for (root, owner, field) in known.relinks.get(&id).into_iter().flatten() {
            let p = own.get(root).and_then(Option::as_ref);
            let p = p.or_else(|| objects.get(root));
            let root = p.map_or(root, |p| &p.root).clone();
            self.relink(&root, &(owner.clone(), field.clone()));
        }
        for (root, what, ty, fixed) in known.behind.get(&id).into_iter().flatten() {
            let p = own.get(root).and_then(Option::as_ref);
            let root = match p.or_else(|| objects.get(root)) {
                Some(p) => p.root.clone(),
                None if self.is_owner(root) => root.clone(),
                None => super::LENT.to_owned(),
            };
            let all = self.next.behind.entry(self.id).or_default();
            all.insert((root, what.clone(), ty.clone(), *fixed));
        }
        args
    }

    fn is_owner(&self, name: &str) -> bool {
        self.tables.globals.of_root(name).is_some()
    }
}

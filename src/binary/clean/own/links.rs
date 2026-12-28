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
//! let p = [x + 8]; [p + 4]        next.ok_or(Outside::Tag)?.size
//! let p = [x + 8]; [p + 4] = n    next.as_deref_mut().ok_or(Outside::Tag)?.size = n
//! ```
//!
//! with `next: Option<&Part>` or `mut next: Option<&mut Part>`. A handle of that
//! object is followed the same way, as `next_owner`. A caller that has the
//! parameter hands it on, and one that has not gets it as well. In the end it
//! is the caller outside the group that looks up which object the handle means.
//! Every caller has to be able to say which one that is, so a [Link] is the way
//! from an input or an owner to the field, over names and fixed places alone.
//!
//! Refused, each with its own reason:
//!
//! * a handle of an object that the function only finds itself: by an index
//!   that is not fixed, as a result or as a local,
//! * a variable that goes from one object to the next, which needs the
//!   collection they are in,
//! * a handle that is followed after the function changed it,
//! * an address of an object that is stored in or compared with a handle, as a
//!   reference does not tell which object it is,
//! * the same object as two parameters of one call, if one of them changes it.
//!
//! Two parameters are two objects: a function that is given one object through
//! two handles and changes it has no typed form, and no caller can write it.

use super::{
    BTreeMap, BTreeSet, Expr, Known, Outcome, Place, Pointer, Sum, Tables, To, Walk, bare,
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
    /// The type with the handle, and the field.
    pub held: (String, String),
    /// What the handle leads to.
    pub ty: String,
}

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

/// The parameter in `next.ok_or(Outside::Tag)?`, as [Walk::object_of] writes it.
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
        for (name, link) in old {
            if self.known.many.contains(&link.held) {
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

    /// Note that a field leads to more than one object. Says so.
    pub(super) fn row_in(&mut self, held: &(String, String), ty: &str) -> String {
        let (owner, field) = held;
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

    /// The object that the handle at a path leads to. The caller passes it, so
    /// the path has to start at something that the caller knows.
    fn object_of(&mut self, path: &Expr, held: &(String, String), ty: &str) -> Outcome<Pointer> {
        let what = format!("{}.{}", held.0, held.1);
        let owner = |name: &str| self.tables.globals.iter().any(|g| snake(&g.owner) == name);
        let input = |name: &str| self.signatures[&self.id].iter().any(|n| n == name);
        let known = |t: &Trail| {
            let root = owner(&t.root) || input(&t.root) || self.links.contains_key(&t.root);
            root && !t.tail.starts_with('[') && !self.in_a_row(&t.parts)
        };
        let Some(t) = trail(path).filter(known) else {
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
            held: held.clone(),
            ty: ty.to_owned(),
        };
        self.links.insert(name.clone(), link);
        let x = ident_expr(&name);
        let written = self.known.written.contains(&(self.id, name.clone()));
        Ok(Pointer {
            to: self.lead(ty.to_owned()),
            path: match written {
                true => parse_quote!(#x.as_deref_mut().ok_or(Outside::Tag)?),
                false => parse_quote!(#x.ok_or(Outside::Tag)?),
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
                || self.tables.globals.iter().any(|g| snake(&g.owner) == *name)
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
    /// inputs get, and `used` the other roots that the call borrows, with
    /// whether it changes them.
    pub(super) fn linked(
        &mut self,
        id: u32,
        objects: &BTreeMap<String, Pointer>,
        mut used: Vec<(String, bool)>,
    ) -> Vec<Expr> {
        let known: &Known = self.known;
        let mut own = BTreeMap::<String, Pointer>::new();
        let mut args = Vec::new();
        for (name, link) in known.links.get(&id).into_iter().flatten() {
            let from = own.get(&link.root).or_else(|| objects.get(&link.root));
            let from = match from {
                Some(p) if !matches!(p.to, To::One(_)) => None,
                Some(p) => Some(text(&p.path)),
                None if self.is_owner(&link.root) => Some(link.root.clone()),
                None => None,
            };
            let path =
                from.and_then(|from| syn::parse_str::<Expr>(&format!("{from}{}", link.tail)).ok());
            let found = match path {
                Some(path) => self.object_of(&path, &link.held, &link.ty),
                None => Err(format!(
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
            own.insert(name.clone(), p);
        }
        for (root, owner, field) in known.relinks.get(&id).into_iter().flatten() {
            let p = own.get(root).or_else(|| objects.get(root));
            let root = p.map_or(root, |p| &p.root).clone();
            self.relink(&root, &(owner.clone(), field.clone()));
        }
        args
    }

    fn is_owner(&self, name: &str) -> bool {
        self.tables.globals.iter().any(|g| snake(&g.owner) == name)
    }
}

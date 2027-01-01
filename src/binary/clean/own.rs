//! Accesses to guest memory become fields of the program's own objects, as
//! the tables of a [Binding](super::Binding) describe them. In the emitted
//! Rust every address is a sum. Its base is a global or a pointer whose type
//! is known, and the rest has to land on a declared field. One address that
//! does not refuses the function.
use super::bind::{Global, Parent};
use super::callbacks::Callbacks;
use super::closed::{Closed, LENT};
use super::flow::{leaves, text};
use super::locals::Local;
use super::states::Enums;
use super::surface::{bare, ident, number, path_name, place_key};
use crate::binary::methods::held::{ANSWER, TABLES_OWNER, Table as Dispatch};
use crate::binary::methods::{
    BASE, CALL, Declared, IMPORT_CALL, IMPORT_RESULT, IMPORT_STRIDE, IMPORTS, IMPORTS_OWNER,
};
use crate::owners::{Kind, Table};
use std::collections::{BTreeMap, BTreeSet};
use syn::visit::Visit;
use syn::visit_mut::{self, VisitMut};
use syn::{Block, Expr, Pat, Stmt, UnOp, parse_quote};

mod held;
mod links;
mod next;
mod packed;
mod pointees;
mod steps;
pub(super) use links::{Link, contains, given, inner, parameter};
pub(super) use pointees::{Pointee, from_signatures as pointees};

pub(super) struct Tables<'a> {
    pub owners: &'a Table,
    pub globals: Globals<'a>,
    pub methods: &'a Declared,
    pub opaque_external_args: &'a BTreeMap<u32, BTreeSet<usize>>,
    /// Pointer inputs that no caller in the group gives a type.
    pub inputs: &'a BTreeMap<(u32, String), String>,
    /// What a pointer to one of several types may lead to.
    pub variants: &'a BTreeMap<String, Vec<String>>,
    /// A function can belong to one of the payload types.
    pub places: &'a BTreeMap<u32, super::tree::Place>,
    /// Pointer fields that own a run-time buffer, and what it holds.
    pub buffers: &'a BTreeMap<(String, String), super::bind::Buffer>,
    /// Pointer fields that lead into the buffer of a field beside them.
    pub positions: &'a BTreeMap<(String, String), String>,
    /// Pointer fields that lead back to what owns the object.
    pub parents: &'a BTreeMap<(String, String), Parent>,
    /// Number fields that hold the same in every object.
    pub constants: &'a BTreeMap<(String, String), u32>,
    pub templates: &'a BTreeMap<String, String>,
    /// Objects whose tables of functions are all known.
    pub closed: &'a Closed,
    /// Fields that hold a function.
    pub callbacks: &'a Callbacks,
    /// Tables of functions that the program can write.
    pub dispatch: &'a [Dispatch],
    /// Fields that hold one of a few named values.
    pub enums: &'a Enums,
    /// Locals that a function passes by address, which have made-up ones.
    pub locals: BTreeMap<u32, Vec<Local>>,
    /// Functions that return a float, which no caller finds in EAX.
    pub floats: BTreeSet<u32>,
    /// Functions that were refused before. Their bodies say nothing.
    pub stubs: BTreeSet<u32>,
    /// Functions that a clean caller may call through their declared
    /// signature when they cannot be bound themselves, with what they return.
    /// Empty unless asked for.
    pub bridge: BTreeMap<u32, Answer>,
    /// Of those, the ones refused before binding. Their bodies say nothing.
    pub forced: BTreeSet<u32>,
    /// A provided adapter requires a borrow, even if the lift only has a
    /// dependency expression. Resolve handles at the caller with a null check.
    pub required: BTreeSet<(u32, String)>,
    pub scalars: BTreeMap<(u32,String), String>,
    /// Their inputs that the signature declares as pointers to change.
    pub changed: BTreeSet<(u32, String)>,
    /// Owners with virtual methods that have fields or functions too. Each is
    /// a struct.
    pub split: BTreeSet<String>,
    /// Those with methods that need a trait object. Narrowed to the owners
    /// called by written functions before emission.
    pub boxes: BTreeSet<String>,
    /// Owners that are nothing but their virtual methods.
    pub traits: BTreeSet<String>,
    /// The one function that each place in the table of an owner has.
    pub direct: super::virtuals::Direct,
    /// Name and type of every argument of the other methods.
    pub arguments: BTreeMap<(u32, String), Vec<(String, String)>>,
    pub argument_names: BTreeMap<(u32, String), Vec<Option<String>>>,
    /// What each pointer input points at by its C signature, for the inputs
    /// that no table gives an object.
    pub pointees: BTreeMap<(u32, String), Pointee>,
}

pub(super) use super::virtuals::{INTERFACE, METHODS, interface};

/// The globals, with what finds one fast.
pub(super) struct Globals<'a> {
    all: &'a [Global],
    index: std::sync::OnceLock<GlobalIndex>,
}

struct GlobalIndex {
    /// The first global of each owner, by its name in snake case.
    roots: BTreeMap<String, usize>,
    /// Start, end and place of each global with bytes, by start, unless two
    /// overlap.
    spans: Option<Vec<(u64, u64, usize)>>,
}

impl std::ops::Deref for Globals<'_> {
    type Target = [Global];
    fn deref(&self) -> &[Global] {
        self.all
    }
}

impl<'a> Globals<'a> {
    pub fn new(all: &'a [Global]) -> Self {
        Self {
            all,
            index: std::sync::OnceLock::new(),
        }
    }

    fn index(&self) -> &GlobalIndex {
        self.index.get_or_init(|| {
            let mut roots = BTreeMap::new();
            for (n, g) in self.all.iter().enumerate() {
                roots.entry(snake(&g.owner)).or_insert(n);
            }
            let spans = self.all.iter().enumerate().filter(|(_, g)| g.bytes > 0);
            let span = |(n, g): (usize, &Global)| {
                let start = u64::from(g.address);
                (start, start + u64::from(g.bytes), n)
            };
            let mut spans: Vec<_> = spans.map(span).collect();
            spans.sort();
            let apart = spans.windows(2).all(|w| w[0].1 <= w[1].0);
            GlobalIndex {
                roots,
                spans: apart.then_some(spans),
            }
        })
    }

    /// The first global of the owner called `root` in snake case.
    pub fn of_root(&self, root: &str) -> Option<&'a Global> {
        self.index().roots.get(root).map(|&n| &self.all[n])
    }

    /// The first global that holds an address.
    pub fn at(&self, address: u32) -> Option<&'a Global> {
        let holds = |g: &&Global| address.checked_sub(g.address).is_some_and(|n| n < g.bytes);
        let Some(spans) = &self.index().spans else {
            return self.all.iter().find(holds);
        };
        let at = u64::from(address);
        let n = spans.partition_point(|s| s.0 <= at).checked_sub(1)?;
        let (_, end, n) = spans[n];
        (at < end).then(|| &self.all[n])
    }
}

/// `constant + Σ factor * term`, modulo 2^32.
#[derive(Clone, Default)]
struct Sum {
    constant: u32,
    terms: Vec<(u32, String, Expr)>,
}

impl Sum {
    fn term(e: Expr) -> Self {
        Self {
            constant: 0,
            terms: vec![(1, text(&e), e)],
        }
    }

    fn plus(mut self, other: Self, by: u32) -> Self {
        let constant = other.constant.wrapping_mul(by);
        self.constant = self.constant.wrapping_add(constant);
        for (n, key, e) in other.terms {
            let n = n.wrapping_mul(by);
            match self.terms.iter_mut().find(|t| t.1 == key) {
                Some(t) => t.0 = t.0.wrapping_add(n),
                None => self.terms.push((n, key, e)),
            }
        }
        self.terms.retain(|t| t.0 != 0);
        self
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum To {
    /// One object of a type.
    One(String),
    /// The first of a row of them.
    Many(String),
    /// An object known by its methods.
    Methods(String),
    /// Its table of functions.
    Functions,
}

impl To {
    /// The type it leads to, if it leads to objects.
    fn owner(&self) -> &str {
        match self {
            Self::One(ty) | Self::Many(ty) | Self::Methods(ty) => ty,
            Self::Functions => "",
        }
    }
}

#[derive(Clone)]
struct Pointer {
    to: To,
    /// The place it leads to, or a variable that already is a reference.
    path: Expr,
    reference: bool,
    /// The parameter the path starts at.
    root: String,
    /// The field that holds the pointer.
    held: Option<(String, String)>,
}

impl Pointer {
    fn key(&self) -> String {
        format!("{:?} {}", self.to, text(&self.path))
    }
    fn borrow(&self, mutable: bool) -> Expr {
        let path = &self.path;
        // Its implementation is not known, so the owner holds a box.
        let boxed: Expr;
        let path = match self.to {
            To::Methods(_) if !self.reference => {
                boxed = parse_quote!(*#path);
                &boxed
            }
            _ => path,
        };
        if self.reference || path_name(path).is_some() {
            path.clone()
        } else if mutable {
            parse_quote!(&mut #path)
        } else {
            parse_quote!(&#path)
        }
    }
}

#[derive(Clone, Default)]
struct Var {
    sum: Option<Sum>,
    pointer: Option<Pointer>,
    /// The receiver borrowed by a result of a virtual method.
    borrowed_from: Option<String>,
    /// Null if the callee found nothing. Not a pointer until that is tested.
    maybe: Option<Pointer>,
    /// Read through a pointer whose type is still open: that pointer, and the
    /// offsets followed from it.
    origin: Option<(String, Vec<u32>)>,
    /// The field a plain word was read from.
    from: Option<(String, String)>,
    /// What it was set to, if it never changes.
    value: Option<Expr>,
    /// Where it starts, if it counts steps of this size from there.
    start: Option<(Sum, u32)>,
    /// The refused function that returned it.
    given: Option<u32>,
    /// It was read from where a function is held: a field, for which it says
    /// whether there is one, or else a table.
    function: Option<bool>,
    /// It is a handle: the object that it leads to, or why none can be used.
    /// The variable itself stays a plain word.
    link: Option<Result<Pointer, String>>,
    /// What a callee whose answer is no word left in EAX: the callee.
    nothing: Option<u32>,
}

/// What a function returns in place of EAX.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) enum Answer {
    /// Nothing, or the same number on every path.
    #[default]
    Unit,
    Bool,
    Word,
    /// The position of an element in a collection of an owner.
    Index {
        owner: String,
        field: String,
        ty: String,
        nullable: bool,
    },
    Object {
        ty: String,
        /// The owner that holds it.
        root: String,
        nullable: bool,
    },
}

/// Facts about the whole group. Every pass over it adds some.
#[derive(Clone, Default, PartialEq, Eq)]
pub(super) struct Known {
    /// Pointer fields that lead to more than one element.
    pub many: BTreeSet<(String, String)>,
    /// How each pointer of an open type is used: the offsets followed from it,
    /// the width of the last read, and whether that word is a pointer itself.
    open: BTreeMap<(u32, String), BTreeSet<(Vec<u32>, u32, bool)>>,
    pub inputs: BTreeMap<(u32, String), String>,
    pub answers: BTreeMap<u32, Answer>,
    /// What each word a function returns beside its result is, by its place
    /// among the results (from 1): an object it lends, or a number.
    pub extras: BTreeMap<(u32, usize), Answer>,
    /// Functions whose result some caller reads beyond the low byte.
    wide: BTreeSet<u32>,
    /// The owners each function needs, and whether it changes them.
    pub roots: BTreeMap<u32, BTreeMap<String, bool>>,
    /// Pointer inputs that a function writes through.
    pub written: BTreeSet<(u32, String)>,
    /// Pointer fields that something reads through.
    pub followed: BTreeSet<(String, String)>,
    /// How far each variable that steps through a row can move at once.
    strides: BTreeMap<(u32, String), u32>,
    /// Inputs that the function needs the owner of.
    pub raised: BTreeSet<(u32, String)>,
    /// Functions that something in the group calls.
    called: BTreeSet<u32>,
    /// Those whose first result some caller keeps.
    kept: BTreeSet<u32>,
    /// Inputs that lead to more than one element.
    rows: BTreeSet<(u32, String)>,
    /// Inputs whose type is only what fits a local that some caller passes.
    /// Any other type is better.
    guessed: BTreeSet<(u32, String)>,
    /// The parameters that each function has for objects behind handles. Their
    /// types are among the inputs.
    pub links: BTreeMap<u32, BTreeMap<String, Link>>,
    /// Handles that a function changes, by what they start at.
    relinks: BTreeMap<u32, BTreeSet<links::Changed>>,
    /// What each function reads from behind the payload of a tag.
    behind: BTreeMap<u32, BTreeSet<links::Behind>>,
    /// Inputs without a type that a function follows.
    based: BTreeSet<(u32, String)>,
    /// Inputs that some caller gives a handle which can be null, with the type
    /// that it leads to.
    handed: BTreeMap<(u32, String), String>,
    /// Those that another caller gives an object, so they cannot be handles.
    addressed: BTreeSet<(u32, String)>,
    /// Inputs that a function follows on every way. Known from the start.
    sure: std::sync::Arc<BTreeSet<(u32, String)>>,
    /// The width of each access through an input that its signature calls
    /// `void *`, and 0 for any other use of it.
    untyped: BTreeMap<(u32, String), BTreeSet<u32>>,
    /// Functions of [Tables::bridge] that could not be bound, and why. They
    /// are bound by their inputs and declared result alone.
    pub stubbed: BTreeMap<u32, String>,
}

pub(super) struct Bound {
    pub block: Block,
    /// The variables for its locals, which go in front of that.
    pub locals: Vec<Stmt>,
    /// Rust type of each place it reads or writes.
    pub types: BTreeMap<String, String>,
}

/// `ItemTable` as `item_table`.
pub(super) fn snake(name: &str) -> String {
    let mut out = String::new();
    for c in name.chars() {
        if c.is_ascii_uppercase() && !out.is_empty() {
            out.push('_');
        }
        out.push(c.to_ascii_lowercase());
    }
    out
}

/// The name of a variant without what all of them have.
pub(super) fn variant(name: &str) -> String {
    let short = name
        .strip_suffix("Payload")
        .or_else(|| name.strip_suffix("Definition"));
    snake(short.unwrap_or(name))
}

/// What a slice type holds.
pub(super) fn element(ty: &str) -> Option<&str> {
    ty.strip_prefix('[')?.strip_suffix(']')
}

/// The element of a row that an offset leads to. Leaves the offset in it.
fn element_at(path: &Expr, size: u32, at: &mut u32, terms: &mut Vec<(u32, Expr)>) -> Expr {
    let (whole, part): (Vec<_>, Vec<_>) = std::mem::take(terms)
        .into_iter()
        .partition(|(n, _)| (*n as i32) % size as i32 == 0);
    let whole: Vec<_> = whole
        .into_iter()
        .map(|(n, e)| ((n as i32 / size as i32) as u32, e))
        .collect();
    let first = (*at as i32).div_euclid(size as i32);
    let i = index(first, &whole);
    *at = (*at as i32).rem_euclid(size as i32) as u32;
    *terms = part;
    parse_quote!(#path[#i])
}

/// An element and all that follow it.
fn from_here(path: &Expr) -> Expr {
    match path {
        Expr::Index(i) if number(&i.index) == Some(0) => (*i.expr).clone(),
        Expr::Index(i) => {
            let (row, at) = (&i.expr, &i.index);
            parse_quote!(#row[#at..])
        }
        path => path.clone(),
    }
}

struct Place {
    path: Expr,
    root: String,
    rust: String,
    pointee: Option<String>,
    /// What the handle here leads to, if it is one.
    link: Option<String>,
    held: Option<(String, String)>,
    /// The first bit and the width in bytes, if it is only part of a number.
    part: Option<(u32, u32)>,
    /// The interface of the function it holds.
    function: Option<String>,
}

impl Place {
    /// What a register holds after reading it.
    fn word(&self) -> Expr {
        let path = &self.path;
        let Some((shift, width)) = self.part else {
            return word(path, &self.rust);
        };
        if width == 4 {
            // Half of a number of 64 bits.
            let path: Expr = match self.rust.as_str() {
                "f64" => parse_quote!(f64::to_bits(#path)),
                "i64" => parse_quote!((#path as u64)),
                _ => path.clone(),
            };
            let shift: Expr = syn::parse_str(&format!("{shift}u32")).unwrap();
            return match shift_is_zero(&shift) {
                true => parse_quote!(#path as u32),
                false => parse_quote!((#path >> #shift) as u32),
            };
        }
        let ty = ident(if width == 1 { "u8" } else { "u16" });
        if shift == 0 {
            return parse_quote!(u32::from(#path as #ty));
        }
        let shift: Expr = syn::parse_str(&format!("{shift}u32")).unwrap();
        // Its sign goes with the bits above it.
        parse_quote!(u32::from((#path >> #shift) as #ty))
    }
}

fn shift_is_zero(e: &Expr) -> bool {
    number(e) == Some(0)
}

/// A local that has a variable.
struct Kept<'a> {
    local: &'a Local,
    to: To,
    /// No callee has a type for it.
    guess: bool,
}

pub(super) struct Walk<'a> {
    pub tables: &'a Tables<'a>,
    pub symbols: &'a BTreeMap<String, u32>,
    /// Names of each function's inputs as emitted, in order.
    pub signatures: &'a BTreeMap<u32, Vec<String>>,
    pub known: &'a next::View<'a>,
    pub next: next::Next<'a>,
    pub id: u32,
    vars: BTreeMap<String, Var>,
    /// Its locals that calls can reach.
    locals: BTreeMap<String, Kept<'a>>,
    types: BTreeMap<String, String>,
    pub error: Option<String>,
    /// Every reason this function cannot be clean, in order, not only the first.
    pub errors: Vec<String>,
    /// Inputs that point at numbers only by their signature, and the type of
    /// those numbers.
    declared: BTreeMap<String, String>,
    /// Arguments of a method call seen so far.
    pushed: Vec<Expr>,
    /// The same for a call that leads to one known function, as they came.
    given: Vec<Expr>,
    /// Functions that return more than one word.
    pairs: &'a BTreeSet<u32>,
    /// Calls of imports so far, and the name of what the last one returned.
    calls: usize,
    returned: Option<syn::Ident>,
    /// Variables compared with zero somewhere.
    tested: BTreeSet<String>,
    /// Variables read beyond their low byte.
    whole: BTreeSet<String>,
    /// Variables computed from one that has changed since.
    stale: BTreeSet<String>,
    /// EAX holds an address of no use to any caller.
    leftover: bool,
    /// It returns more than EAX.
    several: bool,
    answers: Vec<Seen>,
    /// What each word beside the result was where it is returned.
    extra_seen: BTreeMap<usize, Vec<Seen>>,
    /// Every handle that this function could follow, by its parameter.
    links: BTreeMap<String, Link>,
    /// Variables with an address from a tag, which has no null, and the field.
    nullable: Vec<(String, (String, String))>,
    /// Variables that nothing may read once their handle is followed.
    loose: BTreeSet<String>,
    /// Variables that step through a row.
    stepping: BTreeSet<String>,
    /// Handles that have changed up to here.
    relinked: BTreeSet<links::Changed>,
    /// How many loops this is in, and what those follow and change.
    loops: u32,
    turn: (BTreeSet<links::Changed>, BTreeSet<links::Changed>),
    /// Bind only the inputs and the declared result, not the body.
    pub stub: bool,
    /// Where the expression being rewritten as a number is used.
    site: &'static str,
    /// Variables whose pointer some address starts from.
    based: std::cell::RefCell<BTreeSet<String>>,
    /// Direct inputs compared with null before binding them as handles.
    null_tests: BTreeSet<String>,
}

/// An argument of a call.
enum Given {
    Word(Expr),
    /// The object of a virtual call.
    Object(Pointer),
}

#[derive(PartialEq)]
enum Seen {
    Number(u64),
    Bool,
    LowBool,
    Word,
    Index(String, String, String),
    Object(String, String),
}

struct Value {
    expr: Expr,
    pointer: Option<Pointer>,
    origin: Option<(String, Vec<u32>)>,
}

type Outcome<T> = Result<T, String>;

/// What a sum starts from, and the constant and terms that are left.
type Start = (Pointer, u32, Vec<(u32, Expr)>);

pub(super) fn size_of(owners: &Table, kind: &Kind) -> Option<u32> {
    owners.size_of(kind)
}

fn named(ty: &str) -> Kind {
    if ty.starts_with(|c: char| c.is_ascii_uppercase()) {
        Kind::Owner(ty.into())
    } else {
        Kind::Scalar(ty.into())
    }
}

/// A place as the word a register would hold.
fn word(path: &Expr, rust: &str) -> Expr {
    match rust {
        "u32" => path.clone(),
        "f32" => parse_quote!(#path.to_bits()),
        "i32" => parse_quote!((#path as u32)),
        "i16" => parse_quote!((#path as u16 as u32)),
        "i8" => parse_quote!((#path as u8 as u32)),
        _ => parse_quote!(u32::from(#path)),
    }
}

fn typed(value: Expr, rust: &str) -> Expr {
    match rust {
        "u32" => value,
        "f32" => parse_quote!(f32::from_bits(#value)),
        "bool" => parse_quote!(((#value) as u8) != 0u8),
        _ => {
            let ty = ident(rust);
            parse_quote!((#value) as #ty)
        }
    }
}

fn index(constant: i32, terms: &[(u32, Expr)]) -> Expr {
    let mut sum: Option<Expr> = None;
    for (n, e) in terms {
        // A cast cannot take a method call without brackets.
        let e: &Expr = &match e {
            Expr::Cast(_) => parse_quote!((#e)),
            _ => e.clone(),
        };
        let part: Expr = if *n == 1 {
            e.clone()
        } else {
            let n: Expr = syn::parse_str(&format!("{n}u32")).unwrap();
            parse_quote!(#e.wrapping_mul(#n))
        };
        sum = Some(match sum {
            None => part,
            Some(s) => parse_quote!(#s.wrapping_add(#part)),
        });
    }
    let whole = |n: i32| -> Expr { syn::parse_str(&n.unsigned_abs().to_string()).unwrap() };
    match sum {
        None => whole(constant),
        Some(s) if constant == 0 => parse_quote!(#s as usize),
        Some(s) => {
            let n = whole(constant);
            if constant > 0 {
                parse_quote!(#s.wrapping_add(#n) as usize)
            } else {
                parse_quote!(#s.wrapping_sub(#n) as usize)
            }
        }
    }
}

impl<'a> Walk<'a> {
    pub fn new(
        tables: &'a Tables<'a>,
        symbols: &'a BTreeMap<String, u32>,
        signatures: &'a BTreeMap<u32, Vec<String>>,
        known: &'a next::View<'a>,
        next: next::Next<'a>,
        pairs: &'a BTreeSet<u32>,
        id: u32,
    ) -> Self {
        Self {
            tables,
            symbols,
            signatures,
            known,
            next,
            id,
            vars: BTreeMap::new(),
            locals: BTreeMap::new(),
            types: BTreeMap::new(),
            error: None,
            errors: Vec::new(),
            declared: BTreeMap::new(),
            pushed: Vec::new(),
            given: Vec::new(),
            pairs,
            calls: 0,
            returned: None,
            tested: BTreeSet::new(),
            whole: BTreeSet::new(),
            stale: BTreeSet::new(),
            leftover: false,
            several: false,
            answers: Vec::new(),
            extra_seen: BTreeMap::new(),
            links: BTreeMap::new(),
            nullable: Vec::new(),
            loose: BTreeSet::new(),
            stepping: BTreeSet::new(),
            relinked: BTreeSet::new(),
            loops: 0,
            turn: Default::default(),
            stub: false,
            site: "",
            based: Default::default(),
            null_tests: BTreeSet::new(),
        }
    }

    pub fn run(&mut self, block: &Block) -> Bound {
        self.next.roots.entry(self.id).or_default();
        self.relearn();
        self.stepping = links::stepping(block);
        for name in &self.signatures[&self.id] {
            if self.handed(name, block) {
                continue;
            }
            let key = (self.id, name.clone());
            let given = self.tables.inputs.get(&key);
            let signed = self.signed(&key);
            let found = given.or_else(|| self.known.inputs.get(&key)).cloned();
            if let Some(ty) = found.or_else(|| signed.clone()) {
                if signed.as_deref() == Some(element(&ty).unwrap_or(&ty)) {
                    self.declared.insert(name.clone(), signed.clone().unwrap());
                }
                let ty = match self.known.rows.contains(&key) && !ty.starts_with('[') {
                    true => format!("[{ty}]"),
                    false => ty,
                };
                if let Some((owner, pointer)) = self.raised(name, &ty) {
                    self.next.inputs.insert(key, owner);
                    let var = Var {
                        pointer: Some(pointer),
                        ..Var::default()
                    };
                    self.vars.insert(name.clone(), var);
                    continue;
                }
                // Another caller may have replaced a guess since.
                if !self.known.guessed.contains(&key) || self.next.guessed.contains(&key) {
                    self.next.inputs.insert(key, ty.clone());
                }
                let x = ident(name);
                let pointer = Pointer {
                    to: self.lead(ty),
                    path: parse_quote!(#x),
                    reference: true,
                    root: name.clone(),
                    held: None,
                };
                let var = Var {
                    pointer: Some(pointer),
                    ..Var::default()
                };
                self.vars.insert(name.clone(), var);
            }
        }
        if self.stub {
            return self.stand_in();
        }
        let locals = self.locals();
        struct Tested<'b>(&'b mut BTreeSet<String>);
        impl<'b> Visit<'b> for Tested<'_> {
            fn visit_expr_binary(&mut self, b: &'b syn::ExprBinary) {
                if number(&b.right) == Some(0) {
                    self.0.extend(path_name(&b.left));
                }
                syn::visit::visit_expr_binary(self, b);
            }
        }
        Tested(&mut self.tested).visit_block(block);
        struct Whole<'b>(&'b mut BTreeSet<String>);
        impl<'b> Visit<'b> for Whole<'_> {
            fn visit_expr(&mut self, e: &'b Expr) {
                if let Expr::Cast(c) = e
                    && text(&c.ty) == "u8"
                    && path_name(&c.expr).is_some()
                {
                    return;
                }
                self.0.extend(path_name(e));
                syn::visit::visit_expr(self, e);
            }
        }
        Whole(&mut self.whole).visit_block(block);
        let stmts = self.block(block, true);
        let answer = self.answer();
        if matches!(answer, Answer::Word | Answer::Bool)
            && self.answers.iter().any(|a| matches!(a, Seen::Object(..)))
        {
            self.fail("mixes a returned object with an incompatible result".into());
        }
        self.next.answers.insert(self.id, answer);
        for (n, seen) in std::mem::take(&mut self.extra_seen) {
            let answer = match &seen[..] {
                [Seen::Object(ty, root), rest @ ..]
                    if rest
                        .iter()
                        .all(|s| *s == Seen::Object(ty.clone(), root.clone())) =>
                {
                    Answer::Object {
                        ty: ty.clone(),
                        root: root.clone(),
                        nullable: false,
                    }
                }
                _ => Answer::Word,
            };
            self.next.extras.insert((self.id, n), answer);
        }
        // A tested input that also supplies a typed base needs the same
        // nullable borrow as a handle passed in from a field. An actual
        // reference supplied by any caller still rules out that interface.
        for name in self.null_tests.intersection(self.based.get_mut()) {
            let key = (self.id, name.clone());
            if let Some(ty) = self.tables.inputs.get(&key)
                && self.tables.owners.types.contains_key(ty)
                && !self.tables.required.contains(&key)
                && !self.tables.bridge.contains_key(&self.id)
                && !self.known.rows.contains(&key)
                && !self.known.raised.contains(&key)
            {
                self.next.handed.entry(key).or_insert(ty.clone());
            }
        }
        self.never_null(block);
        if let Some(links) = self.next.links.get(&self.id)
            && links.values().any(|l| l.selection.is_some())
        {
            let assigned = steps::assigned(block);
            if links.values().any(|l| {
                l.selection.as_ref().is_some_and(|s| assigned.contains(&s.input))
            }) {
                self.fail("changes the input selecting a handle".into());
            }
        }
        self.apart();
        let mut block: Block = parse_quote!({ #(#stmts)* });
        links::prune(&mut block, &self.loose);
        Bound {
            block,
            locals,
            types: std::mem::take(&mut self.types),
        }
    }

    /// A function that is called through its declared signature: what its
    /// inputs lead to, and its declared result. The body is left to do.
    fn stand_in(&mut self) -> Bound {
        let answer = self
            .tables
            .bridge
            .get(&self.id)
            .cloned()
            .unwrap_or_default();
        self.next.answers.insert(self.id, answer);
        for name in &self.signatures[&self.id] {
            let key = (self.id, name.clone());
            if self.next.inputs.contains_key(&key) && self.tables.changed.contains(&key) {
                self.next.written.insert(key);
            }
        }
        Bound {
            block: stand_in_block(),
            locals: Vec::new(),
            types: std::mem::take(&mut self.types),
        }
    }

    /// Choose what each local is. Returns the statements that make them.
    fn locals(&mut self) -> Vec<Stmt> {
        let tables = self.tables;
        let mut out = Vec::new();
        for local in tables.locals.get(&self.id).into_iter().flatten() {
            match self.kept(local) {
                Ok((kept, value)) => {
                    let x = ident(&local.name);
                    let Stmt::Local(mut decl) = parse_quote!(let mut #x = #value;) else {
                        unreachable!()
                    };
                    let at = local.address;
                    decl.attrs.push(parse_quote!(#[__oxidise_address(#at)]));
                    out.push(Stmt::Local(decl));
                    self.locals.insert(local.name.clone(), kept);
                }
                Err(why) => self.fail(why),
            }
        }
        out
    }

    /// The type of a local, which is what its callees take, and its zeros.
    fn kept(&self, local: &'a Local) -> Outcome<(Kept<'a>, Expr)> {
        let owners = self.tables.owners;
        // A declared object takes precedence over an inferred row.
        let mut object: Option<(u32, String)> = None;
        let mut row = None;
        let mut short = None;
        for u in &local.uses {
            let key = (u.callee, u.input.clone());
            if self.known.raised.contains(&key) {
                return Err("passes a local for a part of an owner".into());
            }
            let ty = self.tables.inputs.get(&key);
            let learnt = self.next.inputs.get(&key);
            let learnt = learnt.filter(|_| !self.next.guessed.contains(&key));
            let Some(ty) = ty.or(learnt) else {
                continue;
            };
            let one = element(ty).unwrap_or(ty);
            if one != ty || self.known.rows.contains(&key) {
                row.get_or_insert(one.to_owned());
                continue;
            }
            let kind = named(ty);
            let size = size_of(owners, &kind).unwrap_or(0);
            if u.offset != 0 || size < local.bytes {
                if matches!(kind, Kind::Scalar(_))
                    && size != 0
                    && u.bytes <= size
                    && u.offset % size == 0
                {
                    row.get_or_insert(ty.clone());
                } else {
                    short.get_or_insert(ty);
                }
            } else if object.as_ref().is_none_or(|(most, _)| *most < size) {
                object = Some((size, ty.clone()));
            }
        }
        if let Some((_, ty)) = object {
            let value = match named(&ty) {
                Kind::Owner(_) => {
                    self.clears(&ty)?;
                    let x = ident(&ty);
                    parse_quote!(#x::cleared())
                }
                _ => Self::zero_local(&ty)?,
            };
            let kept = Kept {
                local,
                to: To::One(ty),
                guess: false,
            };
            return Ok((kept, value));
        }
        if let Some(ty) = short.filter(|_| row.is_none()) {
            let bytes = local.bytes;
            return Err(format!("passes a local of {bytes} bytes as one {ty}"));
        }
        let guess = row.is_none();
        let fallback = match local.width {
            1 => "u8",
            2 => "u16",
            _ => "u32",
        };
        let ty = row.unwrap_or_else(|| fallback.to_owned());
        let size = size_of(owners, &named(&ty)).unwrap_or(4);
        if size == 0 {
            return Err(format!("has no size for a row of {ty}"));
        }
        let count: syn::LitInt = syn::parse_str(&local.bytes.div_ceil(size).to_string()).unwrap();
        let value = match named(&ty) {
            Kind::Owner(_) => {
                self.clears(&ty)?;
                let x = ident(&ty);
                parse_quote!(std::array::from_fn::<_, #count, _>(|_| #x::cleared()))
            }
            _ => {
                let zero = Self::zero_local(&ty)?;
                parse_quote!([#zero; #count])
            }
        };
        let to = To::Many(ty);
        let kept = Kept { local, to, guess };
        Ok((kept, value))
    }

    fn zero_local(ty: &str) -> Outcome<Expr> {
        let zero = match ty {
            "bool" => "false".to_owned(),
            "f32" | "f64" => format!("0.0{ty}"),
            _ => format!("0{ty}"),
        };
        syn::parse_str(&zero).map_err(|_| format!("{ty} is no number"))
    }

    /// Whether zeros are a value of an owner, so that a local can start as
    /// one. An address, a table of functions and a tag are none.
    fn clears(&self, ty: &str) -> Outcome<()> {
        let t = self.tables;
        let no = |why: &str| Err(format!("keeps a {ty} in its frame, which {why}"));
        let owner = t.owners.types.get(ty);
        let Some(owner) = owner.filter(|o| o.size.is_some()) else {
            return no("has no known size");
        };
        let of = |key: &(String, String)| key.0 == ty;
        if t.split.contains(ty) || t.traits.contains(ty) {
            return no("has virtual methods");
        }
        if t.variants.contains_key(ty)
            || t.closed.holders.contains(ty)
            || t.closed.has_table(ty)
            || t.globals.iter().any(|g| g.owner == ty)
            || t.buffers.keys().any(of)
            || t.positions.keys().any(of)
            || t.constants.keys().any(of)
            || t.parents.iter().any(|(key, p)| of(key) || p.owner == ty)
        {
            return no("is more than its own bytes");
        }
        for f in &owner.fields {
            let key = (ty.to_owned(), f.name.clone());
            if self.known.followed.contains(&key) {
                return no("leads to another object");
            }
            if t.callbacks.field(ty, &f.name).is_some() {
                return no("holds a function");
            }
            let zero = |e: &super::states::Enum| e.variants.iter().any(|(_, v)| *v == 0);
            if t.enums.get(&key).is_some_and(|e| !zero(e)) {
                return no("has a state without a name for 0");
            }
            let mut kind = &f.kind;
            while let Kind::Array(element, _) = kind {
                kind = element;
            }
            if let Kind::Owner(inner) = kind {
                self.clears(inner)?;
            }
        }
        Ok(())
    }

    /// A reference to pass on. A local is no reference yet.
    fn borrow(&self, p: &Pointer, mutable: bool) -> Expr {
        let local = path_name(&p.path).filter(|_| !p.reference);
        if local.is_some_and(|name| self.locals.contains_key(&name)) {
            let path = &p.path;
            return match mutable {
                true => parse_quote!(&mut #path),
                false => parse_quote!(&#path),
            };
        }
        p.borrow(mutable)
    }

    /// The local at an address, and how far into it that is.
    fn local(&self, at: u32) -> Option<(&Kept<'a>, u32)> {
        let mut all = self.locals.values();
        all.find_map(|kept| {
            let inside = at.checked_sub(kept.local.address)?;
            (inside < kept.local.bytes).then_some((kept, inside))
        })
    }

    fn frame_base(&self, e: &Expr) -> Option<&Kept<'a>> {
        let Expr::Call(c) = bare(e) else { return None };
        if text(&c.func).replace(' ', "") != "core::convert::identity" || c.args.len() != 1 {
            return None;
        }
        let at = u32::try_from(number(c.args.first()?)?).ok()?;
        self.locals.values().find(|kept| kept.local.address == at)
    }

    fn local_pointer(kept: &Kept<'_>) -> Pointer {
        let x = ident(&kept.local.name);
        Pointer {
            to: kept.to.clone(),
            path: parse_quote!(#x),
            reference: false,
            root: kept.local.name.clone(),
            held: None,
        }
    }

    /// The number that an input points at by its signature alone. A `void *`
    /// does so only when every use of it reads or writes single bytes.
    fn signed(&self, key: &(u32, String)) -> Option<String> {
        if self.tables.scalars.contains_key(key) {
            return None;
        }
        match self.tables.pointees.get(key)? {
            Pointee::Scalar(ty) => Some(ty.clone()),
            Pointee::Void => {
                let widths = self.known.untyped.get(key)?;
                widths.iter().eq([&1]).then(|| "u8".to_owned())
            }
            Pointee::Value | Pointee::Untyped(_) => None,
        }
    }

    /// Why an input that a sum starts from has no type, if one of its terms
    /// is an input. Notes the width of an access through a `void *`.
    fn untyped_input(&mut self, sum: &Sum, width: Option<u32>) -> Option<String> {
        let inputs = &self.signatures[&self.id];
        let names = sum.terms.iter().filter(|t| t.0 == 1);
        let mut names = names.filter_map(|t| path_name(&t.2));
        let name = names.find(|n| inputs.contains(n))?;
        let key = (self.id, name.clone());
        let why = match self.tables.pointees.get(&key) {
            None => format!("input `{name}` has no type from a table, a caller or a signature"),
            Some(Pointee::Value) => {
                format!("input `{name}` is followed, but its signature passes it by value")
            }
            Some(Pointee::Untyped(why)) => format!("input `{name}` {why}"),
            Some(Pointee::Void) => {
                let uses = self.next.untyped.entry(key).or_default();
                uses.insert(width.unwrap_or(0));
                match width {
                    Some(1) => format!("input `{name}` is a void * used as bytes and otherwise"),
                    Some(n) => format!(
                        "input `{name}` is a void * used as {n} bytes, which no one type is"
                    ),
                    None => format!("input `{name}` is a void * passed on whole"),
                }
            }
            Some(Pointee::Scalar(ty)) => {
                format!(
                    "input `{name}` points at {ty} by its signature, but is not followed as one"
                )
            }
        };
        Some(why)
    }

    fn lead(&self, ty: String) -> To {
        if let Some(element) = element(&ty) {
            return To::Many(element.into());
        }
        if self.tables.traits.contains(&ty) {
            To::Methods(ty)
        } else {
            To::One(ty)
        }
    }

    fn answer(&self) -> Answer {
        if self.leftover {
            return Answer::Unit;
        }
        let all = &self.answers;
        let numbers: BTreeSet<_> = all
            .iter()
            .filter_map(|a| match a {
                Seen::Number(n) => Some(*n),
                _ => None,
            })
            .collect();
        let only =
            |f: &dyn Fn(&Seen) -> bool| all.iter().all(|a| matches!(a, Seen::Number(_)) || f(a));
        let nullable = numbers.contains(&0);
        let null = numbers.iter().all(|n| *n == 0);
        for a in all {
            match a {
                Seen::Index(o, f, t)
                    if null && only(&|a| matches!(a, Seen::Index(x, y, _) if x == o && y == f)) =>
                {
                    return Answer::Index {
                        owner: o.clone(),
                        field: f.clone(),
                        ty: t.clone(),
                        nullable,
                    };
                }
                Seen::Object(t, root)
                    if null
                        && only(&|a| matches!(a, Seen::Object(x, y) if x == t && y == root)) =>
                {
                    return Answer::Object {
                        ty: t.clone(),
                        root: root.clone(),
                        nullable,
                    };
                }
                _ => {}
            }
        }
        if only(&|_| false) && numbers.len() <= 1 {
            return Answer::Unit;
        }
        let low = !self.known.wide.contains(&self.id);
        if numbers.iter().all(|n| *n <= 1)
            && only(&|a| matches!(a, Seen::Bool) || low && matches!(a, Seen::LowBool))
        {
            return Answer::Bool;
        }
        Answer::Word
    }

    /// Where the pointer in a variable came from, in a few words.
    fn whence(&self, name: &str) -> String {
        let key = (self.id, name.to_owned());
        let Some(var) = self.vars.get(name) else {
            return "unknown".into();
        };
        if self.signatures[&self.id].iter().any(|n| n == name) {
            let from = if let Some(t) = self.tables.inputs.get(&key) {
                format!("params {t}")
            } else if let Some(t) = self.known.inputs.get(&key) {
                format!("callers {t}")
            } else if let Some(t) = self.signed(&key) {
                format!("signature {t}")
            } else {
                "input".into()
            };
            return format!("input {from}");
        }
        let p = var.pointer.as_ref().or(var.maybe.as_ref());
        if let Some(p) = p {
            if let Some((o, f)) = &p.held {
                return format!("field {o}.{f} of {}", p.root);
            }
            if p.root == name {
                return format!("result {}", p.to.owner());
            }
            return format!("from {} {}", p.root, p.to.owner());
        }
        match &var.sum {
            Some(sum) => {
                let terms: Vec<_> = sum.terms.iter().map(|t| t.1.as_str()).collect();
                format!("sum {:#x} + {}", sum.constant, terms.join(" + "))
            }
            None => "other".into(),
        }
    }

    fn fail(&mut self, why: String) {
        if !self.errors.contains(&why) {
            self.errors.push(why.clone());
        }
        self.error.get_or_insert(why);
    }

    fn touch(&mut self, root: &str, write: bool) {
        if self.locals.contains_key(root) {
            return;
        }
        self.take(root);
        let owned = self.tables.globals.of_root(root).is_some();
        if owned {
            let roots = self.next.roots.get_mut(&self.id).unwrap();
            *roots.entry(root.to_owned()).or_default() |= write;
        } else if write {
            let key = (self.id, root.to_owned());
            if self.next.inputs.contains_key(&key) {
                self.next.written.insert(key);
            } else {
                self.fail(format!("writes through the shared reference `{root}`"));
            }
        }
    }

    /// The number that a local read from a field, if the field has only one.
    fn constant(&self, e: &Expr) -> Option<u32> {
        let name = path_name(bare(e)).filter(|n| !self.stale.contains(n))?;
        let from = self.vars.get(&name)?.from.as_ref()?;
        self.tables.constants.get(from).copied()
    }

    fn linear(&mut self, e: &Expr) -> Sum {
        if let Some(n) = number(e) {
            return Sum {
                constant: n as u32,
                terms: Vec::new(),
            };
        }
        match bare(e) {
            Expr::MethodCall(m) => {
                let name = m.method.to_string();
                let arg = m.args.first().cloned();
                match (name.as_str(), arg) {
                    ("wrapping_add", Some(a)) => {
                        let b = self.linear(&a);
                        return self.linear(&m.receiver).plus(b, 1);
                    }
                    ("wrapping_sub", Some(a)) => {
                        let b = self.linear(&a);
                        return self.linear(&m.receiver).plus(b, u32::MAX);
                    }
                    ("wrapping_mul", Some(a)) => {
                        if let Some(n) = number(&a) {
                            return Sum::default().plus(self.linear(&m.receiver), n as u32);
                        }
                        // The size of an element that the object itself has.
                        for (size, by) in [(&*m.receiver, &a), (&a, &*m.receiver)] {
                            if let Some(n) = self.constant(size) {
                                return Sum::default().plus(self.linear(by), n);
                            }
                        }
                    }
                    _ => {}
                }
            }
            Expr::Binary(b) if matches!(b.op, syn::BinOp::Shl(_)) => {
                if let Some(n @ 0..32) = number(&b.right) {
                    return Sum::default().plus(self.linear(&b.left), 1 << n);
                }
            }
            Expr::Path(_) => {
                let name = path_name(e).unwrap_or_default();
                let var = self.vars.get(&name);
                if self.stale.contains(&name) {
                    let sum = var.and_then(|v| v.sum.as_ref());
                    if var.is_some_and(|v| v.pointer.is_some())
                        || sum.is_some_and(|s| self.address(s))
                    {
                        self.fail(format!("`{name}` keeps an address that has moved"));
                    }
                    return Sum::term(bare(e).clone());
                }
                if let Some(sum) = var.and_then(|v| v.sum.clone()) {
                    return sum;
                }
                if var.is_some_and(|v| v.pointer.is_some() || v.origin.is_some()) {
                    return Sum::term(bare(e).clone());
                }
            }
            _ => {}
        }
        Sum::term(self.expr_at(e.clone(), "term"))
    }

    /// Where a sum starts, and what is left of it. Notes what an address
    /// without a known start says about others.
    fn base(&mut self, sum: Sum) -> Outcome<Start> {
        if let Some(start) = self.start(&sum)? {
            return Ok(start);
        }
        let var = |t: &(u32, String, Expr)| (t.0 == 1).then(|| path_name(&t.2)).flatten();
        let open: Vec<_> = sum
            .terms
            .iter()
            .filter_map(|t| self.vars.get(&var(t)?)?.origin.clone())
            .collect();
        for (name, offset) in open {
            let uses = self.next.open.entry((self.id, name)).or_default();
            uses.insert((offset, 4, true));
        }
        let given = sum
            .terms
            .iter()
            .find_map(|t| self.vars.get(&var(t)?)?.given);
        if let Some(id) = given {
            return Err(format!("follows the result of {id:08x}, which is refused"));
        }
        if let Some(why) = self.unled(&sum) {
            return Err(why);
        }
        let terms: Vec<_> = sum.terms.iter().map(|t| t.1.as_str()).collect();
        Err(format!(
            "no typed base in {:#x} + {}",
            sum.constant,
            terms.join(" + ")
        ))
    }

    /// The pointer or global that a sum starts from, if it has one.
    fn start(&self, sum: &Sum) -> Outcome<Option<Start>> {
        let var = |t: &(u32, String, Expr)| (t.0 == 1).then(|| path_name(&t.2)).flatten();
        let found: Vec<_> = sum
            .terms
            .iter()
            .enumerate()
            .filter_map(|(i, t)| {
                let name = var(t)?;
                let p = self.vars.get(&name)?.pointer.clone()?;
                self.based.borrow_mut().insert(name);
                Some((i, p))
            })
            .collect();
        let rest = |skip: Option<usize>| {
            sum.terms
                .iter()
                .enumerate()
                .filter(|(i, _)| Some(*i) != skip)
                .map(|(_, t)| (t.0, t.2.clone()))
                .collect::<Vec<_>>()
        };
        if let Some((i, kept)) = sum.terms.iter().enumerate().find_map(|(i, (scale, _, e))| {
            (*scale == 1)
                .then(|| self.frame_base(e).map(|k| (i, k)))
                .flatten()
        }) {
            return Ok(Some((
                Self::local_pointer(kept),
                sum.constant,
                rest(Some(i)),
            )));
        }
        match &found[..] {
            [(i, p)] => Ok(Some((p.clone(), sum.constant, rest(Some(*i))))),
            [] => {
                if let Some((kept, inside)) = self.local(sum.constant) {
                    let pointer = Self::local_pointer(kept);
                    return Ok(Some((pointer, inside, rest(None))));
                }
                let Some(g) = self.tables.globals.at(sum.constant) else {
                    // Every other base is an address for certain.
                    let handle = self.handle_in(sum);
                    return Ok(handle.map(|(i, p)| (p, sum.constant, rest(Some(i)))));
                };
                let root = snake(&g.owner);
                let (owner, field) = (ident(&root), ident(&g.field));
                let to = match g.array {
                    Some(_) => To::Many(g.rust_type.clone()),
                    None => self.lead(g.rust_type.clone()),
                };
                let pointer = Pointer {
                    to,
                    path: parse_quote!(#owner.#field),
                    reference: false,
                    root,
                    held: (g.kind == "pointer").then(|| (g.owner.clone(), g.field.clone())),
                };
                Ok(Some((pointer, sum.constant - g.address, rest(None))))
            }
            _ => Err("adds two pointers".into()),
        }
    }

    /// Follow an offset into nested fields and elements. Without a width,
    /// stop at an object.
    fn place(&mut self, sum: Sum, width: Option<u32>) -> Outcome<Place> {
        let key: Vec<_> = sum.terms.iter().map(|t| t.1.clone()).collect();
        let address = sum.terms.is_empty().then_some(sum.constant);
        let inputs = sum.clone();
        let (base, mut at, mut terms) = match self.base(sum) {
            Ok(start) => start,
            Err(why) if why.starts_with("no typed base") => {
                return Err(self.untyped_input(&inputs, width).unwrap_or(why));
            }
            Err(why) => return Err(why),
        };
        let Pointer {
            to,
            mut path,
            root,
            held,
            reference,
        } = base;
        // The word of a pointer global is the pointer.
        if let Some((owner, field)) = held.clone()
            && !key.iter().any(|k| {
                self.vars.get(k).is_some_and(|v| {
                    let handle = v.link.as_ref().and_then(|link| link.as_ref().ok());
                    let mut all = v.pointer.iter().chain(handle);
                    all.any(|p| p.held == held)
                })
            })
        {
            if at != 0 || !terms.is_empty() || width != Some(4) {
                return Err(format!("reads inside the pointer {owner}.{field}"));
            }
            let (To::One(ty) | To::Many(ty) | To::Methods(ty)) = to else {
                return Err("points at functions".into());
            };
            return Ok(Place {
                path,
                root,
                rust: "u32".into(),
                pointee: Some(ty),
                link: None,
                held,
                part: None,
                function: None,
            });
        }
        let mut kind = match &to {
            To::One(ty) | To::Methods(ty) => {
                let kind = named(ty);
                let size = size_of(self.tables.owners, &kind);
                if let Some(held) = &held
                    && size.is_some_and(|n| !terms.is_empty() || at >= n)
                {
                    // It has to lead to a row. The next pass will know.
                    return Err(self.row_in(held, ty));
                }
                if held.is_none()
                    && size.is_some_and(|n| !terms.is_empty() || at >= n)
                    && let Some(name) = path_name(&path)
                    && self.signatures[&self.id].contains(&name)
                {
                    let why = format!("`{name}` leads to a row");
                    self.next.rows.insert((self.id, name));
                    return Err(why);
                }
                kind
            }
            To::Many(ty) => Kind::Array(Box::new(named(ty)), u32::MAX),
            To::Functions => return Err("reads a table of functions".into()),
        };
        let mut from = held;
        let mut pointee = None;
        let mut link = None;
        if width.is_some() && reference && matches!(&kind, Kind::Scalar(_)) {
            path = parse_quote!((*#path));
        }
        loop {
            match kind {
                Kind::Array(element, _) => {
                    let size = size_of(self.tables.owners, &element)
                        .ok_or_else(|| format!("no size for the elements of {}", text(&path)))?;
                    if let Some(ty) = self.declared.get(&root)
                        && terms.is_empty()
                        && (at as i32) < 0
                    {
                        return Err(format!(
                            "input `{root}` is used before the first {ty} it points at"
                        ));
                    }
                    // An index is a number; an address cannot count elements.
                    let pointer = |e: &Expr| {
                        let name = path_name(bare(e));
                        let var = name.and_then(|n| self.vars.get(&n));
                        var.is_some_and(|v| v.pointer.is_some() || v.maybe.is_some())
                    };
                    if let Some((_, e)) = terms.iter().find(|(_, e)| pointer(e)) {
                        return Err(format!(
                            "uses the address in `{}` as an index into {}",
                            text(e),
                            text(&path)
                        ));
                    }
                    path = element_at(&path, size, &mut at, &mut terms);
                    kind = *element;
                }
                Kind::Owner(ty) => {
                    if width.is_none() && at == 0 && terms.is_empty() {
                        return Ok(Place {
                            path,
                            root,
                            rust: ty,
                            pointee: None,
                            link: None,
                            held: from,
                            part: None,
                            function: None,
                        });
                    }
                    if self.tables.traits.contains(&ty) {
                        return Err(format!("{ty} is known only by its virtual methods"));
                    }
                    if at < 4 && self.tables.split.contains(&ty) {
                        return Err(format!("uses the table of functions of {ty} as a word"));
                    }
                    let owner = self.tables.owners.types.get(&ty);
                    let owner = owner.ok_or_else(|| format!("{ty} has no table"))?;
                    let inside = |f: &&crate::owners::Field| {
                        at.checked_sub(f.offset).is_some_and(|n| n < f.width)
                    };
                    let fields: Vec<_> = owner.fields.iter().filter(inside).collect();
                    let [f] = fields[..] else {
                        return Err(format!("{ty} has no single field at {at}"));
                    };
                    at -= f.offset;
                    let name = ident(&f.name);
                    path = parse_quote!(#path.#name);
                    let key = (ty.clone(), f.name.clone());
                    let buffer = self.tables.buffers.get(&key);
                    let buffer = buffer.map(|b| b.element.clone());
                    let handle = self.tables.handle(&ty, f).map(str::to_owned);
                    kind = f.kind.clone();
                    if handle.is_some()
                        && let Some(words) = Tables::word(f)
                    {
                        kind = words;
                    }
                    let many = self.known.many.contains(&key);
                    let (row, one) = if many { (handle, None) } else { (None, handle) };
                    pointee = row.or(self.tables.owned(&ty, f).cloned()).or(buffer);
                    link = one;
                    from = Some(key);
                }
                Kind::Scalar(rust) => {
                    let size = size_of(self.tables.owners, &Kind::Scalar(rust.clone()));
                    if let Some(ty) = self.declared.get(&root)
                        && let Some(width) = width
                    {
                        let by = format!("input `{root}` points at {ty} by its signature, but");
                        if !terms.is_empty() {
                            return Err(format!("{by} is indexed in steps of part of one"));
                        }
                        if size != Some(width) {
                            return Err(format!("{by} is used {width} bytes at a time"));
                        }
                        if at != 0 {
                            return Err(format!("{by} is used inside one"));
                        }
                    }
                    if width.is_none() && at == 0 && terms.is_empty() {
                        let rust = match path {
                            Expr::Index(_) => format!("[{rust}]"),
                            _ => rust,
                        };
                        return Ok(Place {
                            path,
                            root,
                            rust,
                            pointee: None,
                            link,
                            held: from,
                            part: None,
                            function: None,
                        });
                    }
                    let whole = at == 0 && size == width;
                    let part = size.zip(width).filter(|(size, width)| {
                        let plain = matches!(rust.as_str(), "u16" | "i16" | "u32" | "i32")
                            || matches!(rust.as_str(), "u64" | "i64" | "f64")
                                && *width == 4
                                && at % 4 == 0;
                        let led = from.as_ref();
                        plain
                            && !whole
                            && at + width <= *size
                            && pointee.is_none()
                            && led.is_none_or(|h| !self.tables.positions.contains_key(h))
                    });
                    if !terms.is_empty() || !whole && part.is_none() {
                        return Err(format!("{} read as another width or place", text(&path)));
                    }
                    let function = self.tables.callbacks.of(address, from.as_ref());
                    if let Some(c) = function {
                        if !whole {
                            let (owner, field) = (&c.owner, &c.field);
                            return Err(format!("reads part of the function in {owner}.{field}"));
                        }
                        self.untyped(&path);
                    } else {
                        self.typed(&path, &rust);
                    }
                    return Ok(Place {
                        path,
                        root,
                        rust,
                        pointee,
                        link: link.filter(|_| whole),
                        held: from,
                        part: part.map(|(_, width)| (8 * at, width)),
                        function: function.map(|c| c.interface.clone()),
                    });
                }
                Kind::Unknown => return Err(format!("{} has no type", text(&path))),
            }
        }
    }

    /// A place that is no number, and neither is every field of that name.
    fn untyped(&mut self, path: &Expr) {
        if let Some(key) = place_key(path) {
            self.types.remove(&key);
        }
        if let Expr::Field(f) = path {
            let short = format!(".{}", text(&f.member));
            self.types.insert(short, String::new());
        }
    }

    /// Note the type of a place, also by its last field if all agree on that.
    fn typed(&mut self, path: &Expr, rust: &str) {
        if let Some(key) = place_key(path) {
            self.types.insert(key, rust.into());
        }
        if let Expr::Field(f) = path {
            let short = format!(".{}", text(&f.member));
            match self.types.get(&short) {
                Some(old) if old != rust => {
                    // An empty type matches nothing.
                    self.types.insert(short, String::new());
                }
                _ => {
                    self.types.insert(short, rust.into());
                }
            }
        }
    }

    /// The object at an address, if it is one.
    fn pointer(&mut self, sum: Sum) -> Outcome<Pointer> {
        if sum.constant == 0
            && let [(1, name, _)] = &sum.terms[..]
            && let Some(p) = self.vars.get(name).and_then(|v| v.pointer.clone())
        {
            return Ok(p);
        }
        if self.led(&sum)
            && let Some((_, p)) = self.handle_in(&sum)
        {
            return Ok(p);
        }
        let place = self.place(sum, None)?;
        // Whoever has it could change the handle, and nothing would tell here.
        if place.link.is_some() {
            return Err(format!(
                "uses the address of the handle {}",
                text(&place.path)
            ));
        }
        let path = match element(&place.rust) {
            Some(_) => from_here(&place.path),
            None => place.path,
        };
        Ok(Pointer {
            to: self.lead(place.rust),
            path,
            reference: false,
            root: place.root,
            held: None,
        })
    }

    /// Whether a sum has a typed base, so that it is an address.
    fn address(&self, sum: &Sum) -> bool {
        let base = |t: &(u32, String, Expr)| {
            t.0 == 1 && self.vars.get(&t.1).is_some_and(|v| v.pointer.is_some())
        };
        sum.terms.iter().any(base)
            || sum
                .terms
                .iter()
                .any(|(scale, _, e)| *scale == 1 && self.frame_base(e).is_some())
            || self.local(sum.constant).is_some()
            || self.tables.globals.at(sum.constant).is_some()
    }

    /// The object that is a struct with virtual methods at exactly this
    /// address, and its type. Learns nothing, so any sum can be tried.
    fn object(&self, sum: &Sum) -> Option<(String, Pointer)> {
        let split = &self.tables.split;
        if split.is_empty() {
            return None;
        }
        let (p, mut at, mut terms) = self.start(sum).ok()??;
        let leads = |t: &(u32, String, Expr)| {
            let var = self.vars.get(&t.1);
            var.is_some_and(|v| v.pointer.is_some() || matches!(v.link, Some(Ok(_))))
        };
        if p.held.is_some() && !sum.terms.iter().any(leads) {
            // The global is only a pointer to it.
            return None;
        }
        let owners = self.tables.owners;
        let mut kind = match &p.to {
            To::One(ty) => {
                if at == 0 && terms.is_empty() && split.contains(ty) {
                    return Some((ty.clone(), p.clone()));
                }
                let kind = named(ty);
                let beyond = |n: u32| !terms.is_empty() || at >= n;
                let input = path_name(&p.path)
                    .is_some_and(|name| self.signatures[&self.id].contains(&name));
                if (p.held.is_some() || input) && size_of(owners, &kind).is_some_and(beyond) {
                    // It leads to a row, which [Self::place] notes.
                    return None;
                }
                kind
            }
            To::Many(ty) => Kind::Array(Box::new(named(ty)), u32::MAX),
            To::Methods(_) | To::Functions => return None,
        };
        let mut path = p.path.clone();
        loop {
            match kind {
                Kind::Array(element, _) => {
                    if (at as i32) < 0 && terms.is_empty() {
                        return None;
                    }
                    let size = size_of(owners, &element).filter(|n| *n != 0)?;
                    path = element_at(&path, size, &mut at, &mut terms);
                    kind = *element;
                }
                Kind::Owner(ty) => {
                    if at == 0 && terms.is_empty() && split.contains(&ty) {
                        let pointer = Pointer {
                            to: To::One(ty.clone()),
                            path,
                            reference: false,
                            root: p.root,
                            held: None,
                        };
                        return Some((ty, pointer));
                    }
                    let inside = |f: &&crate::owners::Field| {
                        at.checked_sub(f.offset).is_some_and(|n| n < f.width)
                    };
                    let fields = owners.types.get(&ty)?.fields.iter();
                    let fields: Vec<_> = fields.filter(inside).collect();
                    let [f] = fields[..] else { return None };
                    at -= f.offset;
                    let name = ident(&f.name);
                    path = parse_quote!(#path.#name);
                    kind = f.kind.clone();
                }
                Kind::Scalar(_) | Kind::Unknown => return None,
            }
        }
    }

    /// `[object] + slot`, as [crate::binary::methods] marks it. None if the
    /// address could stand for methods of several objects. The pointer leads to
    /// what has the method: the object if that is [Self::direct], and the trait
    /// object that it holds if not.
    fn method(&self, sum: &Sum) -> Option<(Pointer, u32, u32)> {
        let at = sum.constant.checked_sub(BASE)?;
        if let [(1, name, _)] = &sum.terms[..]
            && let Some(p) = self.vars.get(name).and_then(|v| v.pointer.as_ref())
            && let To::Methods(owner) = &p.to
        {
            let (slot, n) = (at >> 4, at & 15);
            let known = self.tables.methods.contains_key(&(slot, owner.clone()));
            return known.then(|| (p.clone(), slot, n));
        }
        let mut found: Vec<_> = self.global_method(sum).into_iter().collect();
        // No object is as far up as the imports. A small negative offset is,
        // and that is no method.
        if !self.tables.split.is_empty() && at < IMPORTS + 0x2_0000 {
            for ((slot, owner), m) in self.tables.methods {
                if !self.tables.split.contains(owner) {
                    continue;
                }
                for n in (0..m.arguments).chain([15]) {
                    let rest = at.checked_sub(slot * 16 + n);
                    let Some(constant) = rest.filter(|rest| *rest < IMPORTS) else {
                        continue;
                    };
                    let terms = sum.terms.clone();
                    let Some((ty, p)) = self.object(&Sum { constant, terms }) else {
                        continue;
                    };
                    if ty != *owner {
                        continue;
                    }
                    if self.direct(&p, *slot).is_some() {
                        found.push((p, *slot, n));
                        continue;
                    }
                    let (path, field) = (&p.path, ident(METHODS));
                    let pointer = Pointer {
                        to: To::Methods(ty),
                        path: parse_quote!(#path.#field),
                        reference: false,
                        root: p.root.clone(),
                        held: None,
                    };
                    found.push((pointer, *slot, n));
                }
            }
        }
        let one = found.pop()?;
        found.is_empty().then_some(one)
    }

    /// The one function that a method of an object leads to.
    fn direct(&self, p: &Pointer, slot: u32) -> Option<u32> {
        let key = (slot, p.to.owner().to_owned());
        self.tables.direct.get(&key).copied()
    }

    /// Call that function, with the arguments written so far.
    fn direct_call(&mut self, p: &Pointer, id: u32) -> Option<Expr> {
        let words = std::mem::take(&mut self.given);
        let signatures = self.signatures;
        let symbol = self.symbols.iter().find(|(_, to)| **to == id);
        let (Some(names), Some((symbol, _))) = (signatures.get(&id), symbol) else {
            self.fail(format!("calls {id:08x}, which is refused"));
            return None;
        };
        if self.pairs.contains(&id) {
            self.fail(format!(
                "calls {id:08x} as a method, which returns several words"
            ));
            return None;
        }
        let tables = self.tables;
        let read =
            |(key, to): (&(u32, String), &u32)| *to == id && tables.methods[key].result.is_some();
        if tables.floats.contains(&id) && tables.direct.iter().any(read) {
            self.fail(format!("calls {id:08x} as a method, which returns a float"));
            return None;
        }
        let mut given = Vec::new();
        for name in names {
            let word = || {
                name.strip_prefix("arg_")?
                    .parse::<usize>()
                    .ok()?
                    .checked_sub(1)
            };
            given.push(match word().and_then(|n| words.get(n)) {
                _ if name == "ecx" => Given::Object(p.clone()),
                Some(e) => Given::Word(e.clone()),
                // A call through a table leaves nothing in these. What reads
                // one only hands it back as a result that nobody uses.
                _ if ["eax", "edx"].contains(&name.as_str()) => Given::Word(parse_quote!(0u32)),
                None => {
                    self.fail(format!(
                        "calls {id:08x} as a method, which also reads {name}"
                    ));
                    return None;
                }
            });
        }
        let f = ident_expr(symbol);
        Some(self.call_with(&f, id, given))
    }

    /// The same for an object at a fixed address that is only its methods.
    fn global_method(&self, sum: &Sum) -> Option<(Pointer, u32, u32)> {
        if !sum.terms.is_empty() {
            return None;
        }
        let at = sum.constant.checked_sub(BASE)?;
        let traits = |g: &&Global| self.tables.traits.contains(&g.rust_type);
        self.tables.globals.iter().filter(traits).find_map(|g| {
            let (stride, call, result) = if g.rust_type == IMPORTS_OWNER {
                (IMPORT_STRIDE, IMPORT_CALL, IMPORT_RESULT)
            } else {
                (16, CALL, 15)
            };
            let rest = at.checked_sub(g.address)?;
            let (slot, n) = (rest / stride, rest % stride);
            let m = self.tables.methods.get(&(slot, g.rust_type.clone()))?;
            // The next object can be closer than one slot.
            if m.owner != g.rust_type || n >= m.arguments && n != result && n != call {
                return None;
            }
            let (owner, field) = (ident(&snake(&g.owner)), ident(&g.field));
            let pointer = Pointer {
                to: To::Methods(m.owner.clone()),
                path: parse_quote!(#owner.#field),
                reference: false,
                root: snake(&g.owner),
                held: None,
            };
            Some((pointer, slot, n))
        })
    }

    fn method_result(&self, sum: &Sum) -> Option<(Pointer, u32)> {
        let (p, slot, word) = self.method(sum)?;
        let result = if p.to.owner() == IMPORTS_OWNER {
            IMPORT_RESULT
        } else {
            15
        };
        (word == result).then_some((p, slot))
    }

    /// The address and width of `memory.read(..)?`.
    fn read(e: &Expr) -> Option<(&Expr, u32)> {
        let Expr::Try(t) = bare(e) else { return None };
        let Expr::MethodCall(m) = bare(&t.expr) else {
            return None;
        };
        if path_name(&m.receiver)? != "memory" || m.method != "read" {
            return None;
        }
        Some((m.args.first()?, number(m.args.last()?)? as u32))
    }

    fn target(&self, e: &Expr) -> Option<u32> {
        let e = match bare(e) {
            Expr::Try(t) => bare(&t.expr),
            e => e,
        };
        let Expr::Call(c) = e else { return None };
        let Expr::Path(p) = &*c.func else {
            return None;
        };
        let name = p.path.segments.last()?.ident.to_string();
        self.symbols.get(&name).copied()
    }

    /// Rewrite an expression that yields no pointer.
    fn expr(&mut self, e: Expr) -> Expr {
        let mut e = e;
        Words(self, Vec::new()).visit_expr_mut(&mut e);
        e
    }

    /// The same, saying where the number is used.
    fn expr_at(&mut self, e: Expr, site: &'static str) -> Expr {
        let before = std::mem::replace(&mut self.site, site);
        let e = self.expr(e);
        self.site = before;
        e
    }

    fn call(&mut self, e: &Expr, id: u32) -> Expr {
        let e = match bare(e) {
            Expr::Try(t) => bare(&t.expr),
            e => e,
        };
        let Expr::Call(c) = e else { unreachable!() };
        let given = (c.args.iter())
            .filter(|a| path_name(a).as_deref() != Some("memory"))
            .cloned()
            .map(Given::Word);
        self.call_with(&c.func, id, given.collect())
    }

    /// Keep a generated array's concrete element storage. A read-only
    /// adapter can be instantiated for any header of the same template.
    fn shared_header(&self, key: &(u32, String), p: &Pointer, ty: &str) -> Option<Expr> {
        let To::One(actual) = &p.to else { return None };
        if self.tables.templates.get(actual)?.as_str() != ty
            || !self.tables.required.contains(key)
            || self.tables.changed.contains(key)
            || !matches!(self.tables.bridge.get(&key.0)?, Answer::Unit | Answer::Bool | Answer::Word)
        {
            return None;
        }
        Some(self.borrow(p, false))
    }

    fn call_with(&mut self, f: &Expr, id: u32, given: Vec<Given>) -> Expr {
        let signatures = self.signatures;
        let Some(signature) = signatures.get(&id) else {
            self.fail(format!("calls {id:08x}, which is refused"));
            return parse_quote!(0u32);
        };
        self.next.called.insert(id);
        let mut args: Vec<Expr> = Vec::new();
        let roots = self.known.roots.get(&id).cloned().unwrap_or_default();
        for (root, mutable) in &roots {
            self.touch(root, *mutable);
            args.push(ident_expr(root));
        }
        // What each input gets, and everything that the call borrows.
        let mut objects = BTreeMap::new();
        let mut handed = BTreeMap::new();
        let mut used: Vec<_> = roots.into_iter().collect();
        let first_input = args.len();
        for (name, a) in signature.iter().zip(given) {
            let key = (id, name.clone());
            let found = match a {
                Given::Object(p) => {
                    if self.next.handed.contains_key(&key) {
                        self.next.addressed.insert(key.clone());
                    }
                    Ok(Ok(p))
                }
                Given::Word(a) => {
                    let sum = self.linear(&a);
                    // A proved scalar cannot acquire an object type from
                    // another caller. expr_at still rejects a real address.
                    if self.tables.scalars.contains_key(&key) {
                        args.push(self.expr_at(a, "argument"));
                        continue;
                    }
                    let follows = self.known.based.contains(&key) && self.led(&sum);
                    let required = self.tables.required.contains(&key);
                    let typed = required || follows || self.next.inputs.contains_key(&key);
                    if !required && let Some(to) = self.hand(&key, &sum, typed) {
                        handed.insert(name.clone(), to);
                        Err(a)
                    } else if self.address(&sum) || typed {
                        Ok(self.pointer(sum))
                    } else {
                        Err(a)
                    }
                }
            };
            let word = match found {
                Err(word) => word,
                Ok(mut found) => {
                    let raised = self.known.raised.contains(&key);
                    if raised && let Ok(p) = &found {
                        found = self.raise(&p.clone());
                    }
                    match found {
                        Ok(p) => {
                            let local = self.locals.get(&p.root).map(|kept| kept.guess);
                            let declared = self.tables.inputs.get(&key);
                            // A raised input takes its owner in place of the declared object.
                            let declared_type = declared.filter(|_| !raised);
                            let guessed = self.next.guessed.contains(&key);
                            let inferred = self.next.inputs.get(&key);
                            // A guessed frame row cannot dictate how a known object is passed.
                            let inferred = inferred.filter(|_| !guessed || local == Some(true));
                            let old = declared_type.or(inferred).cloned();
                            let old = old.as_ref();
                            let row = self.known.rows.contains(&key)
                                || old.is_some_and(|ty| element(ty).is_some());
                            let mut p = p;
                            if local.is_some()
                                && !row
                                && let To::Many(ty) = &p.to
                                && old == Some(ty)
                            {
                                let path = &p.path;
                                p.path = parse_quote!(#path[0]);
                                p.to = To::One(ty.clone());
                            }
                            let ty = match p.to.clone() {
                                To::Many(ty) => format!("[{ty}]"),
                                To::One(ty) if row => {
                                    if !matches!(p.path, Expr::Index(_)) {
                                        self.fail(format!("passes one {ty} as a row"));
                                    }
                                    p.path = from_here(&p.path);
                                    format!("[{ty}]")
                                }
                                To::One(ty) | To::Methods(ty) => ty,
                                To::Functions => {
                                    self.fail("passes a table of functions".into());
                                    continue;
                                }
                            };
                            let new = old.is_none();
                            let other = old.is_some_and(|old| {
                                element(old).unwrap_or(old) != element(&ty).unwrap_or(&ty)
                            });
                            if other && let Some(view) = old.and_then(|t| self.shared_header(&key, &p, t)) {
                                self.touch(&p.root, false);
                                used.push((p.root.clone(), false));
                                args.push(view);
                                continue;
                            }
                            // A disagreement can only update an inferred input.
                            // A local takes its type from its callees and can
                            // only replace another guess.
                            if !other
                                || declared.is_none()
                                    && (local.is_none() || local == Some(false) && guessed)
                            {
                                self.next.inputs.insert(key.clone(), ty.clone());
                            }
                            match local {
                                Some(true) if new => _ = self.next.guessed.insert(key.clone()),
                                Some(true) => {}
                                _ => _ = self.next.guessed.remove(&key),
                            }
                            if other {
                                self.fail(format!("passes {ty} for `{name}` of {id:08x}"));
                            }
                            let mutable = self.known.written.contains(&key);
                            self.touch(&p.root, mutable);
                            objects.insert(name.clone(), p.clone());
                            used.push((p.root.clone(), mutable));
                            args.push(self.borrow(&p, mutable));
                        }
                        Err(why) => self.fail(why),
                    }
                    continue;
                }
            };
            args.push(self.expr_at(word, "argument"));
        }
        let links = self.linked(id, &args[first_input..], &objects, &handed, used);
        args.extend(links);
        parse_quote!(#f(#(#args),*))
    }

    /// Bind one variable to a value. Pointers need no variable of their own.
    fn bind(&mut self, name: &str, mutable: bool, init: &Expr) -> Vec<Stmt> {
        let x = ident(name);
        self.stale.remove(name);
        // `memory.read(..)? as u8`
        let inner = match bare(init) {
            Expr::Cast(c) if Self::read(&c.expr).is_some() => &c.expr,
            e => e,
        };
        if let Some((address, width)) = Self::read(inner) {
            let sum = self.linear(address);
            if let Some((ANSWER, _)) = self.marked(&sum) {
                // The word that the function in a field just returned.
                let Some(result) = self.returned.take() else {
                    self.fail("calls through a pointer: nothing comes back".into());
                    return Vec::new();
                };
                let value: Expr = match bare(init) {
                    Expr::Cast(c) => {
                        let ty = &c.ty;
                        parse_quote!(#result as #ty)
                    }
                    _ => parse_quote!(#result),
                };
                return vec![if mutable {
                    parse_quote!(let mut #x = #value;)
                } else {
                    parse_quote!(let #x = #value;)
                }];
            }
            if self.in_table(&sum, width) {
                // The call says which one by its index.
                self.vars.entry(name.into()).or_default().function = Some(false);
                return Vec::new();
            }
            if let Some((p, slot)) = self.method_result(&sum) {
                let m = &self.tables.methods[&(slot, p.to.owner().to_owned())];
                if let Some(result) = self.returned.take() {
                    // The word that the import just returned.
                    return vec![parse_quote!(let #x = #result;)];
                }
                if m.result.is_none() {
                    self.fail(format!("uses the result of {}, which has none", m.name));
                    return Vec::new();
                }
                if let Some(id) = self.direct(&p, slot) {
                    return match self.direct_call(&p, id) {
                        Some(call) => self.answered(name, id, &call),
                        None => Vec::new(),
                    };
                }
                let scalar = m.result.as_deref() == Some("u32");
                // The arguments were written before the result is read.
                let call = self.virtual_call(&p, m, slot);
                if scalar {
                    return vec![parse_quote!(let #x = #call;)];
                }
                let result = m.result.clone().unwrap_or_default();
                let pointer = Pointer {
                    to: self.lead(result),
                    path: parse_quote!(#x),
                    reference: true,
                    root: name.into(),
                    held: None,
                };
                let borrowed_from = self.borrowed_place(&p.path);
                let var = self.vars.entry(name.into()).or_default();
                var.pointer = Some(pointer);
                var.borrowed_from = borrowed_from;
                return vec![parse_quote!(let #x = #call;)];
            }
            if self.functions(&sum, width) {
                let pointer = Pointer {
                    to: To::Functions,
                    path: parse_quote!(#x),
                    reference: true,
                    root: name.into(),
                    held: None,
                };
                self.vars.entry(name.into()).or_default().pointer = Some(pointer);
                return Vec::new();
            }
            if let Some(open) = self.open(&sum, width) {
                if let Err(why) = open {
                    self.fail(why);
                    let from = sum.terms.first().map(|t| (t.1.clone(), vec![sum.constant]));
                    self.vars.entry(name.into()).or_default().origin = from;
                    return Vec::new();
                }
            }
            if let Some((root, path)) = self.beyond(&sum, width) {
                let why = format!("`{root}` could be of several types");
                self.fail(why);
                self.vars.entry(name.into()).or_default().origin = Some((root, path));
                return Vec::new();
            }
            let place = self.place(sum.clone(), Some(width));
            if place.is_err() && let Some(mut value) = self.packed_read(&sum, width) {
                if let Expr::Cast(c) = bare(init) {
                    let ty = &c.ty;
                    value = parse_quote!((#value) as #ty);
                }
                return vec![if mutable {
                    parse_quote!(let mut #x = #value;)
                } else {
                    parse_quote!(let #x = #value;)
                }];
            }
            match place {
                Ok(place) if place.function.is_some() => {
                    self.touch(&place.root, false);
                    let path = &place.path;
                    if mutable || Self::read(init).is_none() {
                        self.fail(format!(
                            "changes the function in {} as a number",
                            text(path)
                        ));
                        return Vec::new();
                    }
                    self.vars.entry(name.into()).or_default().function = Some(true);
                    return vec![parse_quote!(let #x = u32::from(#path.is_some());)];
                }
                Ok(place) => {
                    self.touch(&place.root, false);
                    if let Some(owner) = self.owner(&place) {
                        match owner {
                            Ok(p) => {
                                self.vars.entry(name.into()).or_default().pointer = Some(p);
                            }
                            Err(why) => self.fail(why),
                        }
                        return Vec::new();
                    }
                    if let Some(out) = self.read_position(name, mutable, &place) {
                        return out;
                    }
                    let buffer = place.held.as_ref();
                    let buffer = buffer.and_then(|h| self.tables.buffers.get(h));
                    if let Some(buffer) = buffer {
                        let row = self.row(&place, &buffer.element.clone());
                        if mutable {
                            return self.walker(name, row);
                        }
                        self.vars.entry(name.into()).or_default().sum = Some(row);
                        return Vec::new();
                    }
                    if let Some(ty) = &place.pointee
                        && self.loan(&place).is_some()
                    {
                        // It leads into the list and not into this object.
                        let path = &place.path;
                        let pointer = Pointer {
                            to: self.lead(ty.clone()),
                            path: parse_quote!(#path.ok_or(Outside::Tag)?),
                            reference: true,
                            root: LENT.into(),
                            held: None,
                        };
                        self.vars.entry(name.into()).or_default().pointer = Some(pointer);
                        return Vec::new();
                    }
                    if let Some(ty) = place.pointee {
                        self.next.followed.extend(place.held.clone());
                        self.tagged(name, &place.root, &place.path, place.held.as_ref(), &ty);
                        let held = place.held.as_ref();
                        let many = held.is_some_and(|h| self.known.many.contains(h));
                        let to = if many { To::Many(ty) } else { self.lead(ty) };
                        let pointer = Pointer {
                            to,
                            path: place.path,
                            reference: false,
                            root: place.root,
                            held: place.held,
                        };
                        if mutable {
                            let row = format!("{name}_row");
                            self.vars.entry(row.clone()).or_default().pointer = Some(pointer);
                            return self.walker(name, Sum::term(ident_expr(&row)));
                        }
                        self.vars.entry(name.into()).or_default().pointer = Some(pointer);
                        return Vec::new();
                    }
                    if Self::read(init).is_some() {
                        self.follow(name, mutable, &place);
                    }
                    self.vars.entry(name.into()).or_default().from = place.held.clone();
                    let value = place.word();
                    let value: Expr = match bare(init) {
                        Expr::Cast(c) => {
                            let ty = &c.ty;
                            parse_quote!((#value) as #ty)
                        }
                        _ => value,
                    };
                    return vec![if mutable {
                        parse_quote!(let mut #x = #value;)
                    } else {
                        parse_quote!(let #x = #value;)
                    }];
                }
                Err(why) => {
                    self.fail(why);
                    return Vec::new();
                }
            }
        }
        if let Some(id) = self.target(init) {
            let call = self.call(init, id);
            return self.answered(name, id, &call);
        }
        if let Expr::If(i) = bare(init) {
            return self.choose(&parse_quote!(#x), i);
        }
        let sum = self.linear(init);
        if self.address(&sum) {
            if mutable {
                return self.walker(name, sum);
            }
            let var = self.vars.entry(name.into()).or_default();
            var.sum = Some(sum);
            return Vec::new();
        }
        let value = self.expr_at(init.clone(), "let");
        self.copied(name, mutable, &sum);
        if mutable {
            return vec![parse_quote!(let mut #x = #value;)];
        }
        self.vars.entry(name.into()).or_default().value = Some(value.clone());
        // A sum of parts can still become an index.
        let plain =
            matches!(&sum.terms[..], [(1, key, _)] if sum.constant == 0 && *key == text(&value));
        if !plain {
            self.vars.entry(name.into()).or_default().sum = Some(sum);
        }
        vec![parse_quote!(let #x = #value;)]
    }

    /// Bind a variable to what a function of the group returns.
    fn answered(&mut self, name: &str, id: u32, call: &Expr) -> Vec<Stmt> {
        let x = ident(name);
        self.next.kept.insert(id);
        if self.whole.contains(name) {
            self.next.wide.insert(id);
        }
        if self.tables.stubs.contains(&id) {
            self.vars.entry(name.into()).or_default().given = Some(id);
            return vec![parse_quote!(let #x = #call;)];
        }
        let answer = self.known.answers.get(&id).cloned().unwrap_or_default();
        match answer {
            Answer::Unit => {
                let var = self.vars.entry(name.into()).or_default();
                var.sum = Some(Sum::default());
                var.nothing = Some(id);
                vec![parse_quote!(#call;)]
            }
            Answer::Bool => vec![parse_quote!(let #x = u32::from(#call);)],
            Answer::Word => vec![parse_quote!(let #x = #call;)],
            pointer => {
                if self.bind_pointer_result(name, id, pointer, call) {
                    let why = "the caller tested for this case";
                    vec![parse_quote!(let #x = #call.expect(#why);)]
                } else {
                    vec![parse_quote!(let #x = #call;)]
                }
            }
        }
    }

    /// Bind the primary return after destructuring the call exactly once.
    /// Other result registers do not change its borrow or nullability.
    /// Returns true if the caller still needs to prove presence.
    fn bind_pointer_result(&mut self, name: &str, id: u32, answer: Answer, call: &Expr) -> bool {
        let x = ident(name);
        let mut borrowed_from = None;
        let (pointer, nullable) = match answer {
            Answer::Index {
                owner,
                field,
                ty,
                nullable,
            } => {
                let (o, f) = (ident(&snake(&owner)), ident(&field));
                let pointer = Pointer {
                    to: To::One(ty),
                    path: parse_quote!(#o.#f[#x]),
                    reference: false,
                    root: snake(&owner),
                    held: None,
                };
                (pointer, nullable)
            }
            Answer::Object { ty, nullable, root } => {
                if root != LENT
                    && let Expr::Call(call) = call
                {
                    // Hidden owners come first in the bound call, followed
                    // by the original inputs in their signature order.
                    let owners = self.known.roots.get(&id);
                    let input = owners
                        .and_then(|owners| owners.keys().position(|name| *name == root))
                        .or_else(|| {
                            let n = self.signatures[&id].iter().position(|name| *name == root)?;
                            Some(owners.map_or(0, BTreeMap::len) + n)
                        });
                    borrowed_from = input
                        .and_then(|n| call.args.iter().nth(n))
                        .and_then(|arg| self.borrowed_place(arg));
                }
                let pointer = Pointer {
                    to: self.lead(ty.clone()),
                    path: parse_quote!(#x),
                    reference: true,
                    root: if root == LENT { root } else { name.into() },
                    held: None,
                };
                (pointer, nullable)
            }
            _ => unreachable!("only a pointer or an index"),
        };
        let var = self.vars.entry(name.into()).or_default();
        var.borrowed_from = borrowed_from;
        if !nullable {
            var.pointer = Some(pointer);
            return false;
        }
        if self.tested.contains(name) {
            var.maybe = Some(pointer);
            return false;
        }
        var.pointer = Some(pointer);
        true
    }

    /// The call that reads its result, where nothing uses that.
    fn unread(&mut self, p: &Pointer, slot: u32) -> Option<Stmt> {
        if self.returned.take().is_some() {
            // An import. Its call is written already.
            return None;
        }
        let m = &self.tables.methods[&(slot, p.to.owner().to_owned())];
        if m.result.is_none() && m.arguments != 0 {
            // Its last argument made the call.
            return None;
        }
        if let Some(id) = self.direct(p, slot) {
            let call = self.direct_call(p, id)?;
            return Some(parse_quote!(#call;));
        }
        let call = self.virtual_call(p, m, slot);
        Some(parse_quote!(#call;))
    }

    fn virtual_call(&mut self, p: &Pointer, m: &crate::binary::methods::Method, slot: u32) -> Expr {
        let args = std::mem::take(&mut self.pushed);
        let mutable = m.result.as_deref().is_none_or(|ty| ty == "u32");
        self.touch(&p.root, mutable || !args.is_empty());
        let key = (slot, m.owner.clone());
        let parameters = self.tables.arguments.get(&key).into_iter().flatten();
        let mut borrowed = Vec::new();
        borrowed.extend(self.borrowed_place(&p.path).map(|path| (path, mutable)));
        let within = |whole: &str, part: &str| {
            part.strip_prefix(whole)
                .is_some_and(|suffix| suffix.is_empty() || suffix.starts_with('.'))
        };
        for (arg, (_, ty)) in args.iter().zip(parameters) {
            let Some((_, mutable)) = super::virtuals::reference(ty) else {
                continue;
            };
            let Some(path) = self.borrowed_place(arg) else {
                continue;
            };
            let overlaps = borrowed.iter().any(|(other, written)| {
                (mutable || *written) && (within(other, &path) || within(&path, other))
            });
            if overlaps {
                self.fail(format!(
                    "passes overlapping borrows to {}::{}",
                    m.owner, m.name
                ));
                break;
            }
            borrowed.push((path, mutable));
        }
        super::virtuals::call(&p.path, m, slot, &args)
    }

    /// Rust splits borrows of fields. An indexed place or a borrow returned
    /// by a method keeps its base borrowed.
    fn borrowed_place(&self, e: &Expr) -> Option<String> {
        fn place(walk: &Walk<'_>, e: &Expr) -> Option<(String, bool)> {
            let unsplit = |e: &Expr| place(walk, e).map(|(path, _)| (path, false));
            match bare(e) {
                Expr::Reference(r) => place(walk, &r.expr),
                Expr::Field(f) => {
                    let (mut path, split) = place(walk, &f.base)?;
                    if split {
                        path.push('.');
                        path.push_str(&text(&f.member));
                    }
                    Some((path, split))
                }
                Expr::Index(i) => unsplit(&i.expr),
                Expr::MethodCall(m) => unsplit(&m.receiver),
                Expr::Try(t) => unsplit(&t.expr),
                Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => unsplit(&u.expr),
                _ => {
                    let name = path_name(e)?;
                    match walk.vars.get(&name).and_then(|v| v.borrowed_from.as_ref()) {
                        Some(path) => Some((path.clone(), false)),
                        None => Some((name, true)),
                    }
                }
            }
        }
        place(self, e).map(|(path, _)| path)
    }

    fn virtual_argument(&mut self, value: &Expr, ty: Option<&str>) -> Expr {
        let Some((owner, mutable)) = ty.and_then(super::virtuals::reference) else {
            let value = self.expr_at(value.clone(), "virtual argument");
            return match ty {
                Some("i32") => typed(value, "i32"),
                _ => value,
            };
        };
        let sum = self.linear(value);
        if sum.constant == 0
            && let [(1, name, _)] = &sum.terms[..]
            && self.signatures[&self.id].contains(name)
        {
            // The declaration can give an otherwise untyped input its owner.
            self.next
                .inputs
                .entry((self.id, name.clone()))
                .or_insert_with(|| owner.into());
        }
        match self.pointer(sum) {
            Ok(p) if matches!(&p.to, To::One(ty) if ty == owner) => {
                self.touch(&p.root, mutable);
                self.borrow(&p, mutable)
            }
            _ => {
                self.fail(format!("passes no {owner} for a virtual method argument"));
                parse_quote!(())
            }
        }
    }

    /// Whether a word is the table of functions of an object.
    fn functions(&self, sum: &Sum, width: u32) -> bool {
        if width != 4 {
            return false;
        }
        if let [(1, name, _)] = &sum.terms[..] {
            let pointer = self.vars.get(name).and_then(|v| v.pointer.as_ref());
            match pointer.map(|p| &p.to) {
                Some(To::Methods(_)) => return sum.constant == 0,
                Some(To::Functions) => return true,
                _ => {}
            }
        }
        let traits = &self.tables.traits;
        let mut globals = self.tables.globals.iter();
        sum.terms.is_empty()
            && globals.any(|g| g.address == sum.constant && traits.contains(&g.rust_type))
            || self.object(sum).is_some()
    }

    /// Note a read through a word that itself came from a pointer of an open
    /// type. Returns that pointer and the offsets followed from it.
    fn beyond(&mut self, sum: &Sum, width: u32) -> Option<(String, Vec<u32>)> {
        let [(1, term, _)] = &sum.terms[..] else {
            return None;
        };
        let (root, mut path) = self.vars.get(term)?.origin.clone()?;
        let uses = self.next.open.entry((self.id, root.clone())).or_default();
        uses.insert((path.clone(), 4, true));
        path.push(sum.constant);
        uses.insert((path.clone(), width, false));
        Some((root, path))
    }

    /// The one field that the indices in a path were read from.
    fn index_field(&self, path: &Expr) -> Option<String> {
        struct Names(BTreeSet<String>);
        impl<'a> syn::visit::Visit<'a> for Names {
            fn visit_expr_index(&mut self, e: &'a syn::ExprIndex) {
                struct Inner<'b>(&'b mut BTreeSet<String>);
                impl<'a> syn::visit::Visit<'a> for Inner<'_> {
                    fn visit_expr_path(&mut self, p: &'a syn::ExprPath) {
                        self.0.extend(p.path.get_ident().map(ToString::to_string));
                    }
                }
                Inner(&mut self.0).visit_expr(&e.index);
                self.visit_expr(&e.expr);
            }
        }
        use syn::visit::Visit;
        let mut names = Names(BTreeSet::new());
        names.visit_expr(path);
        let from = |n: &String| self.vars.get(n)?.from.clone();
        let fields: BTreeSet<_> = names.0.iter().map(from).collect();
        match fields.into_iter().collect::<Vec<_>>().as_slice() {
            [Some((owner, field))] => Some(format!("{owner}.{field}")),
            _ => None,
        }
    }

    /// Settle the type behind a pointer that may lead to one of several.
    fn open(&mut self, sum: &Sum, width: u32) -> Option<Outcome<()>> {
        let (name, p) = sum.terms.iter().find_map(|t| {
            let p = self.vars.get(&t.1)?.pointer.clone()?;
            (t.0 == 1).then(|| (t.1.clone(), p))
        })?;
        let To::One(ty) = &p.to else { return None };
        let variants = self.tables.variants.get(ty)?;
        let key = (self.id, name.clone());
        let uses = self.next.open.entry(key.clone()).or_default();
        uses.insert((vec![sum.constant], width, false));
        let mut uses = self.known.open.get(&key).cloned().unwrap_or_default();
        // Even the first pass must check the field that triggered this lookup.
        uses.insert((vec![sum.constant], width, false));
        let owners = self.tables.owners;
        let field = |ty: &str, at: u32, width: u32| {
            let fields = owners.types.get(ty).map_or(&[][..], |o| &o.fields);
            fields.iter().find(|f| f.offset == at && f.width == width)
        };
        let reach = |ty: &str, path: &[u32], width: u32| {
            let (last, before) = path.split_last()?;
            let mut ty = ty.to_string();
            for at in before {
                ty = field(&ty, *at, 4)?.pointee.clone()?;
            }
            field(&ty, *last, width)
        };
        let fits_all = |ty: &str, uses: &BTreeSet<(Vec<u32>, u32, bool)>| {
            uses.iter().all(|(path, width, pointer)| {
                reach(ty, path, *width).is_some_and(|f| !pointer || f.pointee.is_some())
            })
        };
        let fits = |ty: &&String| fits_all(ty, &uses);
        let mut found: Vec<_> = variants.iter().filter(fits).collect();
        // One field holds the indices of one kind, so everything reached
        // through that field tells which.
        let field = self.index_field(&p.path);
        if let Some(field) = &field {
            let shared = self.next.open.entry((0, field.clone())).or_default();
            shared.extend(uses.iter().cloned());
        }
        // Several kinds with a plain word in each place: any of them will do,
        // as the word is read by kind in the end.
        let plain = found.iter().all(|ty| {
            uses.iter().all(|(path, width, _)| {
                reach(ty, path, *width).is_some_and(|f| f.pointee.is_none())
            })
        });
        if found.len() > 1
            && !plain
            && let Some(shared) = field.and_then(|f| self.known.open.get(&(0, f)))
        {
            found.retain(|ty| fits_all(ty, shared));
        }
        let told = self.tables.closed.payloads.get(&(self.id, sum.constant));
        // Several groups can put unrelated words at the same offset. Prefer
        // the method's own group only when it satisfies every observed use.
        let group = self.tables.places.get(&self.id).map(|p| &p.owner);
        let one = match found[..] {
            _ if told.is_some_and(|ty| variants.contains(ty)) => told.unwrap(),
            [one] => one,
            _ if group.is_some_and(|ty| found.contains(&ty)) => group.unwrap(),
            [one, ..] if plain => one,
            _ => return Some(Err(format!("{} could be any of {found:?}", text(&p.path)))),
        };
        let (path, call) = (&p.path, ident(&variant(one)));
        let pointer = Pointer {
            to: To::One(one.clone()),
            path: parse_quote!(#path.#call()),
            ..p.clone()
        };
        let pointer = Pointer {
            held: None,
            ..pointer
        };
        self.vars.get_mut(&name).unwrap().pointer = Some(pointer);
        Some(Ok(()))
    }

    /// `let p = if c { a } else { b };` for one or several values.
    fn choose(&mut self, pattern: &Pat, i: &syn::ExprIf) -> Vec<Stmt> {
        let names: Vec<String> = match pattern {
            Pat::Ident(p) => vec![p.ident.to_string()],
            Pat::Tuple(t) => t
                .elems
                .iter()
                .map(|p| match p {
                    Pat::Ident(p) => p.ident.to_string(),
                    _ => String::new(),
                })
                .collect(),
            _ => Vec::new(),
        };
        let mut leaves: Vec<Vec<Value>> = Vec::new();
        let mut e = self.arms(i, names.len(), &mut leaves);
        if leaves.iter().any(|l| l.len() != names.len()) {
            self.fail("chooses between arms that give a different number of values".into());
            return Vec::new();
        }
        let mut kept = Vec::new();
        for (n, name) in names.iter().enumerate() {
            let pointers: Vec<_> = leaves.iter().filter_map(|l| l[n].pointer.clone()).collect();
            let Some(first) = pointers.first().cloned() else {
                kept.push((n, false));
                continue;
            };
            // Beside a pointer, a word of an open type is one too.
            for (name, offset) in leaves.iter().filter_map(|l| l[n].origin.clone()) {
                let uses = self.next.open.entry((self.id, name)).or_default();
                uses.insert((offset, 4, true));
            }
            let same_type = pointers.iter().all(|p| p.to == first.to);
            if pointers.len() != leaves.len() || !same_type {
                self.fail(format!("`{name}` is only sometimes a pointer to one type"));
                continue;
            }
            let x = ident(name);
            let same = pointers.iter().all(|p| p.key() == first.key());
            let pointer = if same && !first.reference {
                first
            } else {
                if matches!(first.to, To::Many(_)) {
                    self.fail(format!("`{name}` is one of several rows"));
                }
                kept.push((n, true));
                Pointer {
                    path: parse_quote!(#x),
                    reference: true,
                    root: name.clone(),
                    held: None,
                    to: first.to,
                }
            };
            self.vars.entry(name.clone()).or_default().pointer = Some(pointer);
        }
        struct Fill<'b>(&'b [Vec<Value>], &'b [(usize, bool)]);
        impl VisitMut for Fill<'_> {
            fn visit_block_mut(&mut self, b: &mut Block) {
                visit_mut::visit_block_mut(self, b);
                let Some(Stmt::Expr(Expr::Macro(m), None)) = b.stmts.last() else {
                    return;
                };
                let leaf: usize = m.mac.tokens.to_string().parse().unwrap();
                let values: Vec<Expr> = self
                    .1
                    .iter()
                    .map(|&(n, pointer)| {
                        let v = &self.0[leaf][n];
                        match &v.pointer {
                            Some(p) if pointer => p.borrow(false),
                            _ => v.expr.clone(),
                        }
                    })
                    .collect();
                b.stmts.pop();
                match &values[..] {
                    [] => {}
                    [one] => b.stmts.push(Stmt::Expr(one.clone(), None)),
                    _ => {
                        let all = parse_quote!((#(#values),*));
                        b.stmts.push(Stmt::Expr(all, None));
                    }
                }
            }
        }
        Fill(&leaves, &kept).visit_expr_mut(&mut e);
        let kept: Vec<_> = kept.iter().map(|(n, _)| ident(&names[*n])).collect();
        match &kept[..] {
            [] => {
                let empty = matches!(&e, Expr::If(i) if i.then_branch.stmts.is_empty()
                    && i.else_branch.as_ref().is_none_or(|(_, e)| matches!(&**e,
                        Expr::Block(b) if b.block.stmts.is_empty())));
                if empty {
                    Vec::new()
                } else {
                    vec![Stmt::Expr(e, None)]
                }
            }
            [x] => vec![parse_quote!(let #x = #e;)],
            _ => vec![parse_quote!(let (#(#kept),*) = #e;)],
        }
    }

    fn arms(&mut self, i: &syn::ExprIf, count: usize, leaves: &mut Vec<Vec<Value>>) -> Expr {
        let cond = self.expr_at((*i.cond).clone(), "arm condition");
        let yes = self.arm(&i.then_branch, count, leaves);
        let no: Expr = match i.else_branch.as_ref().map(|(_, e)| &**e) {
            Some(Expr::If(i)) => self.arms(i, count, leaves),
            Some(Expr::Block(b)) => {
                let b = self.arm(&b.block, count, leaves);
                parse_quote!(#b)
            }
            _ => {
                self.fail("a value without its other arm".into());
                parse_quote!({})
            }
        };
        parse_quote!(if #cond #yes else #no)
    }

    fn arm(&mut self, b: &Block, count: usize, leaves: &mut Vec<Vec<Value>>) -> Block {
        let Some((Stmt::Expr(last, None), before)) = b.stmts.split_last() else {
            let stmts = self.block(b, false);
            return parse_quote!({ #(#stmts)* });
        };
        let before = Block {
            stmts: before.to_vec(),
            ..b.clone()
        };
        let mut stmts = self.block(&before, false);
        if let Expr::If(i) = last {
            let e = self.arms(i, count, leaves);
            stmts.push(Stmt::Expr(e, None));
            return parse_quote!({ #(#stmts)* });
        }
        let parts: Vec<Expr> = match last {
            Expr::Tuple(t) if count != 1 => t.elems.iter().cloned().collect(),
            e => vec![e.clone()],
        };
        let mut values = Vec::new();
        for (n, e) in parts.into_iter().enumerate() {
            // A read right here still needs a name.
            let e = if Self::read(&e).is_some() {
                let name = format!("chosen_{}_{n}", leaves.len());
                stmts.extend(self.bind(&name, false, &e));
                ident_expr(&name)
            } else {
                e
            };
            let sum = self.linear(&e);
            let pointer = if self.address(&sum) {
                self.pointer(sum).map_err(|why| self.fail(why)).ok()
            } else {
                None
            };
            let var = path_name(&e).and_then(|n| self.vars.get(&n));
            let origin = var.and_then(|v| v.origin.clone());
            let expr = if pointer.is_some() || origin.is_some() {
                e
            } else {
                self.expr_at(e, "value")
            };
            values.push(Value {
                expr,
                pointer,
                origin,
            });
        }
        let leaf = leaves.len();
        let leaf: Expr = syn::parse_str(&format!("leaf!({leaf})")).unwrap();
        leaves.push(values);
        stmts.push(Stmt::Expr(leaf, None));
        parse_quote!({ #(#stmts)* })
    }

    /// Whether this reads a pointer, and not a number.
    fn follows(&mut self, e: &Expr) -> bool {
        let Some((address, 4)) = Self::read(e) else {
            return false;
        };
        let sum = self.linear(address);
        let open = sum.terms.iter().any(|t| {
            let pointer = self.vars.get(&t.1).and_then(|v| v.pointer.as_ref());
            matches!(pointer.map(|p| &p.to), Some(To::One(ty)) if self.tables.variants.contains_key(ty))
        });
        open || self.place(sum, Some(4)).is_ok_and(|p| p.pointee.is_some())
    }

    /// Give the object that a callee found a name before it is returned.
    fn handed_on(&mut self, e: &Expr, out: &mut Vec<Stmt>) -> Expr {
        let inner = match bare(e) {
            Expr::Call(c) if path_name(&c.func).as_deref() == Some("Ok") => &c.args[0],
            e => e,
        };
        if self.follows(inner) {
            out.extend(self.bind("found", false, inner));
            return ident_expr("found");
        }
        let Some(id) = self.target(e).filter(|_| !self.several) else {
            return e.clone();
        };
        if let Some(Answer::Index { nullable: true, .. } | Answer::Object { nullable: true, .. }) =
            self.known.answers.get(&id)
        {
            self.fail("hands on what a callee may not have found".into());
        }
        out.extend(self.bind("found", false, e));
        ident_expr("found")
    }

    /// The value of `Ok(..)`, as this function now returns it.
    fn result(&mut self, e: &Expr) -> Expr {
        let value = match bare(e) {
            Expr::Call(c) if path_name(&c.func).as_deref() == Some("Ok") => c.args[0].clone(),
            e => e.clone(),
        };
        let parts: Vec<Expr> = match bare(&value) {
            Expr::Tuple(t) => t.elems.iter().cloned().collect(),
            e => vec![e.clone()],
        };
        let mut parts = parts.into_iter();
        let Some(first) = parts.next() else {
            return parse_quote!(());
        };
        let outs: Vec<_> = (parts.enumerate())
            .map(|(n, e)| self.extra_result(n + 1, e))
            .collect();
        let sum = self.linear(&first);
        let mut pointer = None;
        let void = self.tables.closed.is_void(self.id);
        if void {
            self.leftover = true;
        } else if self.address(&sum) {
            let globals = &self.tables.globals;
            match self.pointer(sum) {
                Ok(p) if p.root == LENT || globals.of_root(&p.root).is_some() => {
                    pointer = Some(p);
                }
                // It leads into what the caller passed.
                other => {
                    let of =
                        other.map_or_else(|why| why, |p| format!("an address in `{}`", p.root));
                    self.leftover |=
                        self.known.called.contains(&self.id) && !self.known.kept.contains(&self.id);
                    if !self.leftover {
                        self.fail(format!("returns {of}"));
                    }
                    self.answers.push(Seen::Number(0));
                    return match &outs[..] {
                        [one] => one.clone(),
                        _ => parse_quote!((#(#outs),*)),
                    };
                }
            }
        }
        let class = match &pointer {
            Some(p) => match (&p.to, &p.path) {
                // An index alone identifies an object only in a list on
                // the root. A list in a payload also needs the selected tag.
                (To::One(ty), Expr::Index(i))
                    if let Expr::Field(f) = &*i.expr
                        && path_name(&f.base).as_deref() == Some(p.root.as_str()) =>
                {
                    let field = match &f.member {
                        syn::Member::Named(n) => n.to_string(),
                        syn::Member::Unnamed(_) => String::new(),
                    };
                    let owner = self.tables.globals.of_root(&p.root);
                    let owner = owner.map(|g| g.owner.clone()).unwrap_or_default();
                    Seen::Index(owner, field, ty.clone())
                }
                (To::One(ty) | To::Methods(ty), _) => {
                    let lent = self.tables.closed.lends(&p.root);
                    let root = if lent { LENT } else { &p.root };
                    Seen::Object(ty.clone(), root.to_owned())
                }
                _ => Seen::Word,
            },
            None => self.classify(&first),
        };
        let value: Option<Expr> = match self.known.answers.get(&self.id) {
            Some(Answer::Index { nullable, .. }) => match (&pointer, nullable) {
                (Some(p), nullable) => {
                    let Expr::Index(i) = &p.path else {
                        unreachable!()
                    };
                    self.touch(&p.root, false);
                    let i = &i.index;
                    Some(if *nullable {
                        parse_quote!(Some(#i))
                    } else {
                        parse_quote!(#i)
                    })
                }
                (None, _) => Some(parse_quote!(None)),
            },
            Some(Answer::Object { nullable, ty, .. }) => match &pointer {
                Some(p) => {
                    let mutable = self.lead(ty.clone()) == To::Methods(ty.clone());
                    self.touch(&p.root, mutable);
                    let e = p.borrow(mutable);
                    Some(if *nullable { parse_quote!(Some(#e)) } else { e })
                }
                None => Some(parse_quote!(None)),
            },
            // Until the result type settles, keep a borrowed object as
            // such. Trying to read its address as a number here would
            // replace the body with a signature stub on every pass.
            _ if matches!(class, Seen::Object(..)) => {
                let p = pointer.as_ref().unwrap();
                self.touch(&p.root, false);
                Some(p.borrow(false))
            }
            Some(Answer::Bool) => {
                let e = self.expr_at(first.clone(), "bool result");
                Some(super::words::convert(&e, "bool"))
            }
            Some(Answer::Unit) => None,
            _ => Some(self.expr_at(first.clone(), "result")),
        };
        self.answers.push(class);
        let all: Vec<_> = value.into_iter().chain(outs).collect();
        match &all[..] {
            [one] => one.clone(),
            _ => parse_quote!((#(#all),*)),
        }
    }

    /// A word returned beside the result, `n` from 1. An address of an
    /// object that a global lends is returned as that object, as a result is;
    /// anything else as a number.
    fn extra_result(&mut self, n: usize, e: Expr) -> Expr {
        let sum = self.linear(&e);
        let number = self.known.extras.get(&(self.id, n)) == Some(&Answer::Word);
        if !number
            && self.address(&sum)
            && let Ok(p) = self.pointer(sum)
            && let To::One(ty) | To::Methods(ty) = &p.to
            && (p.root == LENT || self.tables.closed.lends(&p.root))
        {
            let ty = ty.clone();
            let seen = Seen::Object(ty.clone(), LENT.into());
            self.extra_seen.entry(n).or_default().push(seen);
            let mutable = self.lead(ty.clone()) == To::Methods(ty);
            self.touch(&p.root, mutable);
            return p.borrow(mutable);
        }
        self.extra_seen.entry(n).or_default().push(Seen::Word);
        self.expr_at(e, "extra result")
    }

    fn classify(&self, e: &Expr) -> Seen {
        if let Some(n) = number(e) {
            return Seen::Number(n);
        }
        let flag = |e: &Expr| {
            matches!(bare(e), Expr::Call(c) if text(&c.func).replace(' ', "") == "u32::from"
                && matches!(bare(&c.args[0]), Expr::Binary(b) if matches!(b.op,
                    syn::BinOp::Eq(_) | syn::BinOp::Ne(_) | syn::BinOp::Lt(_)
                    | syn::BinOp::Le(_) | syn::BinOp::Gt(_) | syn::BinOp::Ge(_))))
        };
        if flag(e) {
            return Seen::Bool;
        }
        if let Expr::Binary(b) = bare(e)
            && matches!(b.op, syn::BinOp::BitOr(_))
            && flag(&b.right)
            && let Expr::Binary(high) = bare(&b.left)
            && matches!(high.op, syn::BinOp::BitAnd(_))
            && number(&high.right) == Some(0xffff_ff00)
        {
            return Seen::LowBool;
        }
        if let Expr::Path(_) = bare(e)
            && let Some(name) = path_name(e)
            && let Some(Some(value)) = self.vars.get(&name).map(|v| &v.value)
        {
            return self.classify(value);
        }
        Seen::Word
    }

    /// `p == 0` or `p != 0` for the object a global root holds through a
    /// pointer. The port builds those objects before any game code runs, so
    /// such a test never finds null (owner, 1b). Whether the test asks for null.
    fn guaranteed(&mut self, e: &Expr) -> Option<bool> {
        let Expr::Binary(b) = bare(e) else {
            return None;
        };
        let null = match b.op {
            syn::BinOp::Eq(_) => true,
            syn::BinOp::Ne(_) => false,
            _ => return None,
        };
        if number(&b.right) != Some(0) {
            return None;
        }
        let name = path_name(bare(&b.left))?;
        let p = self.vars.get(&name)?.pointer.as_ref()?;
        if p.held.is_none() && p.root == name && self.signatures[&self.id].contains(&name) {
            self.null_tests.insert(name);
        }
        let (owner, field) = p.held.as_ref()?;
        let rooted = |g: &Global| g.owner == *owner && g.field == *field && g.kind == "pointer";
        self.tables.globals.iter().any(rooted).then_some(null)
    }

    /// `a == b` or `a != b` for two pointers to objects of one type, outside
    /// one row (a row compares by index): whether they are the same object.
    fn same_object(&mut self, e: &Expr) -> Option<Expr> {
        let Expr::Binary(b) = bare(e) else {
            return None;
        };
        let equal = match b.op {
            syn::BinOp::Eq(_) => true,
            syn::BinOp::Ne(_) => false,
            _ => return None,
        };
        let pointer = |side: &Expr| {
            let name = path_name(bare(side))?;
            self.vars.get(&name)?.pointer.clone()
        };
        let (left, right) = (pointer(&b.left)?, pointer(&b.right)?);
        let (To::One(a), To::One(c)) = (&left.to, &right.to) else {
            return None;
        };
        if a != c {
            return None;
        }
        self.touch(&left.root, false);
        self.touch(&right.root, false);
        let (x, y) = (left.borrow(false), right.borrow(false));
        Some(match equal {
            true => parse_quote!(std::ptr::eq(#x, #y)),
            false => parse_quote!(!std::ptr::eq(#x, #y)),
        })
    }

    /// `if x == 0 { .. }` where a callee may have found nothing.
    fn missing(&self, i: &syn::ExprIf) -> Option<(String, bool)> {
        let Expr::Binary(b) = bare(&i.cond) else {
            return None;
        };
        let name = path_name(&b.left)?;
        self.vars.get(&name)?.maybe.as_ref()?;
        match (&b.op, number(&b.right)?) {
            (syn::BinOp::Eq(_), 0) => Some((name, true)),
            (syn::BinOp::Ne(_), 0) => Some((name, false)),
            _ => None,
        }
    }

    fn block(&mut self, b: &Block, tail: bool) -> Vec<Stmt> {
        let mut out: Vec<Stmt> = Vec::new();
        let count = b.stmts.len();
        for (n, s) in b.stmts.iter().enumerate() {
            let last = tail && n + 1 == count;
            match s {
                Stmt::Local(l) => {
                    let Some(init) = &l.init else {
                        self.fail("a variable without a value".into());
                        continue;
                    };
                    match &l.pat {
                        Pat::Ident(p) => {
                            let name = p.ident.to_string();
                            out.extend(self.bind(&name, p.mutability.is_some(), &init.expr));
                        }
                        Pat::Wild(_) => {
                            if let Some((address, width)) = Self::read(&init.expr) {
                                let sum = self.linear(address);
                                // Nobody reads what the function in a field returned, or
                                // the call says by an index which function it is.
                                let answer = matches!(self.marked(&sum), Some((ANSWER, _)));
                                if let Some((p, slot)) = self.method_result(&sum) {
                                    out.extend(self.unread(&p, slot));
                                } else if !(answer && self.returned.take().is_some()
                                    || self.in_table(&sum, width)
                                    || self.functions(&sum, width))
                                {
                                    if let Some(Err(why)) = self.open(&sum, width) {
                                        self.fail(why);
                                    } else if let Err(why) = self.place(sum, Some(width)) {
                                        self.fail(why);
                                    }
                                }
                            } else if let Some(id) = self.target(&init.expr) {
                                let call = self.call(&init.expr, id);
                                out.push(parse_quote!(#call;));
                            }
                        }
                        Pat::Tuple(t) => {
                            if let Expr::If(i) = bare(&init.expr) {
                                out.extend(self.choose(&l.pat, i));
                                continue;
                            }
                            let Some(id) = self.target(&init.expr) else {
                                self.fail("takes something else apart".into());
                                continue;
                            };
                            let call = self.call(&init.expr, id);
                            if matches!(t.elems.first(), Some(Pat::Ident(_))) {
                                self.next.kept.insert(id);
                            }
                            if let Some(Pat::Ident(p)) = t.elems.first()
                                && self.whole.contains(&p.ident.to_string())
                            {
                                self.next.wide.insert(id);
                            }
                            let answer = self.known.answers.get(&id).cloned();
                            let mut parts: Vec<_> = t.elems.iter().cloned().collect();
                            match answer.unwrap_or_default() {
                                Answer::Unit => {
                                    parts.remove(0);
                                }
                                Answer::Bool => {
                                    if let Pat::Ident(p) = &parts[0] {
                                        let x = &p.ident;
                                        let flag = Var {
                                            sum: Some(Sum::term(parse_quote!(u32::from(#x)))),
                                            ..Var::default()
                                        };
                                        self.vars.insert(x.to_string(), flag);
                                        self.types.insert(x.to_string(), "bool".into());
                                    }
                                }
                                Answer::Word => {}
                                pointer => {
                                    if let Pat::Ident(p) = &parts[0]
                                        && self.bind_pointer_result(&p.ident.to_string(), id, pointer, &call)
                                    {
                                        self.fail("uses an object that a call may not have found".into());
                                    }
                                }
                            }
                            // The words beside it that are objects it lends.
                            for (n, p) in t.elems.iter().enumerate().skip(1) {
                                let Pat::Ident(p) = p else { continue };
                                let lent = self.known.extras.get(&(id, n)).cloned();
                                let Some(Answer::Object { ty, .. }) = lent else {
                                    continue;
                                };
                                let x = &p.ident;
                                let pointer = Pointer {
                                    to: self.lead(ty),
                                    path: parse_quote!(#x),
                                    reference: true,
                                    root: LENT.into(),
                                    held: None,
                                };
                                self.vars.entry(x.to_string()).or_default().pointer = Some(pointer);
                            }
                            out.push(match &parts[..] {
                                [one] => parse_quote!(let #one = #call;),
                                _ => parse_quote!(let (#(#parts),*) = #call;),
                            });
                        }
                        _ => self.fail("an unknown pattern".into()),
                    }
                }
                Stmt::Expr(Expr::If(i), semi) => {
                    if let Some(null) = self.guaranteed(&i.cond) {
                        // Only the way where the object is there is left.
                        let taken = match null {
                            false => Some(i.then_branch.clone()),
                            true => i.else_branch.as_ref().map(|(_, e)| match &**e {
                                Expr::Block(b) => b.block.clone(),
                                e => parse_quote!({ #e }),
                            }),
                        };
                        let taken = taken.unwrap_or_else(|| parse_quote!({}));
                        out.extend(self.block(&taken, last));
                        continue;
                    }
                    if let Some((name, none)) = self.missing(i) {
                        let x = ident(&name);
                        let no = i.else_branch.as_ref().map(|(_, e)| match &**e {
                            Expr::Block(b) => b.block.clone(),
                            e => parse_quote!({ #e }),
                        });
                        let (nothing, found) = if none {
                            (Some(i.then_branch.clone()), no)
                        } else {
                            (no, Some(i.then_branch.clone()))
                        };
                        let nothing = nothing.unwrap_or_else(|| parse_quote!({}));
                        let leaving = last || leaves(&nothing);
                        let mut gone = self.block(&nothing, last);
                        if last && let Some(Stmt::Expr(e, None)) = gone.last().cloned() {
                            gone.pop();
                            gone.push(parse_quote!(return #e;));
                        }
                        let var = self.vars.get_mut(&name).unwrap();
                        var.pointer = var.maybe.take();
                        if leaving {
                            let mut stmt: Stmt = parse_quote!(let Some(#x) = #x else {};);
                            if let Stmt::Local(l) = &mut stmt
                                && let Some((_, e)) =
                                    l.init.as_mut().and_then(|i| i.diverge.as_mut())
                                && let Expr::Block(b) = &mut **e
                            {
                                b.block.stmts = gone;
                            }
                            out.push(stmt);
                            if let Some(found) = found {
                                out.extend(self.block(&found, last));
                            }
                        } else {
                            let found = found.unwrap_or_else(|| parse_quote!({}));
                            let found = self.block(&found, last);
                            let test: syn::ExprIf = parse_quote!(if let Some(#x) = #x {});
                            out.push(Stmt::Expr(with_arms(test, found, gone), None));
                        }
                        continue;
                    }
                    let cond = self.expr_at((*i.cond).clone(), "if");
                    // What one arm changes is lost after it, unless it leaves.
                    let before = self.stale.clone();
                    let linked = self.relinked.clone();
                    let yes = self.block(&i.then_branch, last);
                    let mut lost = std::mem::replace(&mut self.stale, before.clone());
                    let mut relinked = std::mem::replace(&mut self.relinked, linked.clone());
                    if leaves(&i.then_branch) {
                        lost.clone_from(&before);
                        relinked.clone_from(&linked);
                    }
                    let no = i.else_branch.as_ref().map(|(_, e)| {
                        let b = match &**e {
                            Expr::Block(b) => b.block.clone(),
                            e => parse_quote!({ #e }),
                        };
                        let no = self.block(&b, last);
                        if leaves(&b) {
                            self.stale.clone_from(&before);
                            self.relinked.clone_from(&linked);
                        }
                        no
                    });
                    self.stale.extend(lost);
                    self.relinked.extend(relinked);
                    let test: syn::ExprIf = parse_quote!(if #cond {});
                    let e = with_arms(test, yes, no.unwrap_or_default());
                    out.push(Stmt::Expr(e, *semi));
                }
                Stmt::Expr(Expr::Loop(l), semi) => {
                    let mut l = l.clone();
                    l.body.stmts = self.round(&l.body);
                    out.push(Stmt::Expr(Expr::Loop(l), *semi));
                }
                Stmt::Expr(Expr::While(w), semi) => {
                    let mut w = w.clone();
                    self.changed(&steps::assigned(&w.body));
                    *w.cond = self.expr_at((*w.cond).clone(), "while");
                    w.body.stmts = self.round(&w.body);
                    out.push(Stmt::Expr(Expr::While(w), *semi));
                }
                Stmt::Expr(Expr::Return(r), _) => {
                    let e = self.handed_on(r.expr.as_ref().unwrap(), &mut out);
                    let value = self.result(&e);
                    out.push(parse_quote!(return #value;));
                }
                Stmt::Expr(Expr::Assign(a), _) => out.extend(self.assign(a)),
                Stmt::Expr(Expr::Try(t), Some(_)) => out.extend(self.write(&t.expr)),
                Stmt::Expr(e @ (Expr::Continue(_) | Expr::Break(_)), semi) => {
                    out.push(Stmt::Expr(e.clone(), *semi));
                }
                Stmt::Expr(e, None) if last => {
                    let e = self.handed_on(e, &mut out);
                    let value = self.result(&e);
                    out.push(Stmt::Expr(value, None));
                }
                _ => self.fail(format!("cannot follow `{}`", text(s))),
            }
        }
        out
    }

    /// How a field gets what it leads to, if it does not own that.
    fn loan(&self, place: &Place) -> Option<&super::closed::Loan> {
        self.tables.closed.loans.get(place.held.as_ref()?)
    }

    /// Keep a reference to something that a list owns.
    fn lend(&mut self, place: &Place, value: &Expr) -> Vec<Stmt> {
        let path = &place.path;
        self.touch(&place.root, true);
        if number(value) == Some(0) {
            return vec![parse_quote!(#path = None;)];
        }
        let sum = self.linear(value);
        match self.pointer(sum) {
            Ok(p) if p.root == LENT || self.tables.closed.lends(&p.root) => {
                self.touch(&p.root, false);
                let borrow = p.borrow(false);
                vec![parse_quote!(#path = Some(#borrow);)]
            }
            _ => {
                self.fail(format!("keeps another address in {}", text(path)));
                Vec::new()
            }
        }
    }

    fn assign(&mut self, a: &syn::ExprAssign) -> Vec<Stmt> {
        let pairs: Vec<(Expr, Expr)> = match (&*a.left, &*a.right) {
            (Expr::Tuple(l), Expr::Tuple(r)) => l
                .elems
                .iter()
                .cloned()
                .zip(r.elems.iter().cloned())
                .collect(),
            (l, r) => vec![(l.clone(), r.clone())],
        };
        let (mut left, mut right) = (Vec::new(), Vec::new());
        let mut changed = BTreeSet::new();
        for (l, r) in pairs {
            let name = path_name(&l).unwrap_or_default();
            changed.insert(name.clone());
            let var = self.vars.get(&name).cloned().unwrap_or_default();
            if var.pointer.is_some() || var.sum.is_some() {
                let new = self.linear(&r);
                if self.address(&new)
                    && let Some(steps) = self.step(&name, &var, &new)
                {
                    if var.start.is_some() || number(&steps) != Some(0) {
                        left.push(l);
                        right.push(steps);
                    }
                    continue;
                }
                let old = self.linear(&l);
                let (new, old) = (self.pointer(new), self.pointer(old));
                match (new, old) {
                    (Ok(p), Ok(q)) if p.key() == q.key() => {}
                    _ => self.fail(format!("`{name}` leads somewhere else each time")),
                }
                continue;
            }
            left.push(l);
            right.push(self.expr_at(r, "assign"));
        }
        self.changed(&changed);
        match (&left[..], &right[..]) {
            ([], _) => Vec::new(),
            ([l], [r]) => vec![parse_quote!(#l = #r;)],
            _ => vec![parse_quote!((#(#left),*) = (#(#right),*);)],
        }
    }

    fn write(&mut self, e: &Expr) -> Vec<Stmt> {
        let Expr::MethodCall(m) = bare(e) else {
            self.fail(format!("cannot follow `{}`", text(e)));
            return Vec::new();
        };
        if m.method == "copy" || m.method == "fill" {
            return match self.run_of(m) {
                Ok(s) => vec![s],
                Err(why) => {
                    self.fail(why);
                    Vec::new()
                }
            };
        }
        let args: Vec<_> = m.args.iter().collect();
        let (true, [address, width, value]) = (m.method == "write", &args[..]) else {
            self.fail(format!("cannot follow `{}`", text(e)));
            return Vec::new();
        };
        let sum = self.linear(address);
        if let Some((mark, field)) = self.marked(&sum) {
            return self.through(mark, field, value);
        }
        if let Some((p, slot, n)) = self.method(&sum) {
            let m = &self.tables.methods[&(slot, p.to.owner().to_owned())];
            let call_word = if m.owner == IMPORTS_OWNER {
                IMPORT_CALL
            } else {
                CALL
            };
            if n == call_word {
                // An import: every argument is written, and this makes the call.
                let call = self.virtual_call(&p, m, slot);
                self.returned = None;
                if m.result.is_none() {
                    return vec![parse_quote!(#call;)];
                }
                self.calls += 1;
                let result = ident(&format!("{}_{}", m.name, self.calls));
                self.returned = Some(result.clone());
                return vec![parse_quote!(let #result = #call;)];
            }
            let direct = self.direct(&p, slot);
            if direct.is_some() {
                self.given.push((*value).clone());
            } else {
                if m.owner == IMPORTS_OWNER
                    && self
                        .tables
                        .opaque_external_args
                        .get(&slot)
                        .is_some_and(|args| args.contains(&(n as usize)))
                {
                    let argument = self.linear(value);
                    if self.address(&argument) {
                        self.fail(format!(
                            "passes an owned address to opaque argument {} of {}",
                            n + 1,
                            m.name
                        ));
                        return Vec::new();
                    }
                }
                let key = (slot, p.to.owner().to_owned());
                let all = self.tables.arguments.get(&key);
                let ty = all
                    .and_then(|all| all.get(n as usize))
                    .map(|(_, ty)| ty.as_str());
                let arg = self.virtual_argument(value, ty);
                self.pushed.push(arg);
            }
            if n + 1 < m.arguments || m.result.is_some() || m.owner == TABLES_OWNER {
                // With a result, the read of it makes the call. A table has a
                // write of its own for that.
                return Vec::new();
            }
            if let Some(id) = direct {
                let call = self.direct_call(&p, id);
                return call.map(|call| parse_quote!(#call;)).into_iter().collect();
            }
            let call = self.virtual_call(&p, m, slot);
            return vec![parse_quote!(#call;)];
        }
        let width = number(width).unwrap_or(0) as u32;
        if let Some(Err(why)) = self.open(&sum, width) {
            self.fail(why);
            return Vec::new();
        }
        let whole = self.place(sum.clone(), Some(width));
        if whole.is_err()
            && let Some(n) = number(value)
            && let Some(out) = self.spread(&sum, width, n as u32)
        {
            return out;
        }
        if whole.is_err() && let Some(out) = self.packed_write(&sum, width, value) {
            return out;
        }
        match whole {
            Ok(place) => {
                if let Some(interface) = place.function.clone() {
                    return self.keep(&place, &interface, value);
                }
                if let Some(owner) = self.owner(&place) {
                    // It already belongs to that.
                    let sum = self.linear(value);
                    let same = match (owner, self.pointer(sum)) {
                        (Ok(p), Ok(q)) => p.key() == q.key(),
                        _ => false,
                    };
                    if !same {
                        self.fail(format!("gives {} another owner", text(&place.path)));
                    }
                    return Vec::new();
                }
                if let Some((shift, 4)) = place.part
                    && matches!(place.rust.as_str(), "u64" | "i64" | "f64")
                {
                    // One half of a number of 64 bits; the other half stays.
                    self.touch(&place.root, true);
                    let value = typed(self.expr_at((*value).clone(), "store"), "u32");
                    let path = &place.path;
                    let old: Expr = match place.rust.as_str() {
                        "f64" => parse_quote!(f64::to_bits(#path)),
                        "i64" => parse_quote!((#path as u64)),
                        _ => path.clone(),
                    };
                    let new: Expr = match shift {
                        0 => parse_quote!(#old & 0xFFFF_FFFF_0000_0000u64 | u64::from(#value)),
                        _ => parse_quote!(#old & 0xFFFF_FFFFu64 | u64::from(#value) << 32),
                    };
                    return vec![match place.rust.as_str() {
                        "f64" => parse_quote!(#path = f64::from_bits(#new);),
                        "i64" => parse_quote!(#path = (#new) as i64;),
                        _ => parse_quote!(#path = #new;),
                    }];
                }
                if let Some(store) = self.replace_bits(&place, value) {
                    return vec![store];
                }
                if place.part.is_some() {
                    self.fail(format!("changes part of {}", text(&place.path)));
                }
                if self.loan(&place).is_some() {
                    return self.lend(&place, value);
                }
                if place.pointee.is_some() {
                    self.fail(format!("changes the pointer {}", text(&place.path)));
                }
                if !self.keeps(&place, value) {
                    return Vec::new();
                }
                // A typed pointer stored into a field the tables call a
                // number: say which field and which type, so a table pass can
                // make that field a pointer (evidence, not a guess).
                if place.pointee.is_none()
                    && place.function.is_none()
                    && let Some(name) = path_name(value)
                    && let Some(to) = self
                        .vars
                        .get(&name)
                        .and_then(|v| v.pointer.as_ref())
                        .map(|p| p.to.owner().to_owned())
                {
                    let field = place
                        .held
                        .as_ref()
                        .map_or_else(String::new, |(o, f)| format!("{o}.{f}"));
                    self.fail(format!(
                        "stores a pointer to {to} into {} (field {field}), a number field",
                        text(&place.path).replace(' ', ""),
                    ));
                    return Vec::new();
                }
                self.touch(&place.root, true);
                if let Some(value) = self.new_position(&place, value) {
                    let path = &place.path;
                    return vec![parse_quote!(#path = #value;)];
                }
                let value = typed(self.expr_at((*value).clone(), "store"), &place.rust);
                let path = &place.path;
                vec![parse_quote!(#path = #value;)]
            }
            Err(why) => {
                self.fail(why);
                Vec::new()
            }
        }
    }
}

fn ident_expr(name: &str) -> Expr {
    let x = ident(name);
    parse_quote!(#x)
}

/// The word in `Extended::from_f32(word).quiet().to_f32()`. The last step makes
/// a signalling NaN quiet as well.
fn moved(e: &Expr) -> Option<&Expr> {
    let Expr::MethodCall(m) = e else { return None };
    let mut from = bare(&m.receiver);
    if m.method != "to_f32" {
        return None;
    }
    while let Expr::MethodCall(m) = from
        && m.method == "quiet"
    {
        from = bare(&m.receiver);
    }
    let Expr::Call(c) = from else { return None };
    let load = text(&c.func).replace(' ', "") == "Extended::from_f32";
    c.args.first().filter(|_| load)
}

/// Reads and arithmetic inside an expression.
struct Words<'w, 'a>(&'w mut Walk<'a>, Vec<String>);

impl VisitMut for Words<'_, '_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if let Some(new) = self.0.held(e) {
            *e = new;
            return;
        }
        if let Some((address, width)) = Walk::read(e) {
            let sum = self.0.linear(address);
            // A read inside a comparison needs the same concrete payload
            // as a read assigned to a temporary.
            if let Some(Err(why)) = self.0.open(&sum, width) {
                self.0.fail(why);
                *e = parse_quote!(0u32);
                return;
            }
            *e = match self.0.place(sum.clone(), Some(width)) {
                Ok(p) if p.function.is_some() => {
                    self.0.fail(format!(
                        "uses the function in {} as a number",
                        text(&p.path)
                    ));
                    parse_quote!(0u32)
                }
                Ok(p) if self.0.position(&p).is_some() => {
                    self.0
                        .fail(format!("uses the position {} as a number", text(&p.path)));
                    parse_quote!(0u32)
                }
                Ok(p) if p.pointee.is_none() => {
                    self.0.touch(&p.root, false);
                    p.word()
                }
                Ok(p) => {
                    self.0.fail(format!("uses the pointer {}", text(&p.path)));
                    parse_quote!(0u32)
                }
                Err(why) => self.0.packed_read(&sum, width).unwrap_or_else(|| {
                    self.0.fail(why);
                    parse_quote!(0u32)
                }),
            };
            return;
        }
        if let Some(null) = self.0.guaranteed(e) {
            *e = if null {
                parse_quote!(false)
            } else {
                parse_quote!(true)
            };
            return;
        }
        // A null test can survive as a boolean expression without an if.
        if let Expr::Binary(b) = bare(e)
            && number(&b.right) == Some(0)
            && let Some(name) = path_name(&b.left)
            && self.0.vars.get(&name).is_some_and(|v| v.maybe.is_some())
        {
            let x = ident(&name);
            match b.op {
                syn::BinOp::Eq(_) => { *e = parse_quote!(#x.is_none()); return; }
                syn::BinOp::Ne(_) => { *e = parse_quote!(#x.is_some()); return; }
                _ => {}
            }
        }
        if let Some(new) = self.0.compared(e) {
            *e = new;
            return;
        }
        if let Some(new) = self.0.same_object(e) {
            *e = new;
            return;
        }
        if let Some(name) = path_name(e)
            && let Some(var) = self.0.vars.get(&name)
        {
            if let Some(id) = var.nothing {
                self.0.fail(format!(
                    "reads `{name}`, which {id:08x} gives back nothing in"
                ));
            } else if var.function.is_some() {
                self.0
                    .fail(format!("uses the function in `{name}` as a number"));
            } else if var.pointer.is_some() || var.maybe.is_some() {
                let kind = if var.pointer.is_some() {
                    "pointer"
                } else {
                    "maybe"
                };
                let whence = self.0.whence(&name);
                let why = format!(
                    "uses the address in `{name}` as a number [{kind} | {} | {} | {whence}]",
                    self.0.site,
                    self.1.last().map_or("", |s| s.as_str())
                );
                self.0.fail(why);
            } else if let Some(sum) = &var.sum
                && self.0.address(sum)
            {
                let whence = self.0.whence(&name);
                let why = format!(
                    "uses the address in `{name}` as a number [sum | {} | {} | {whence}]",
                    self.0.site,
                    self.1.last().map_or("", |s| s.as_str())
                );
                self.0.fail(why);
            } else if self.0.types.get(&name).is_some_and(|t| t == "bool") {
                let x = ident(&name);
                *e = parse_quote!(u32::from(#x));
            }
            return;
        }
        if let Some(from) = moved(e) {
            // Loaded onto the x87 stack and stored again.
            let mut from = from.clone();
            self.visit_expr_mut(&mut from);
            *e = parse_quote!(Float32::quiet(#from));
            return;
        }
        if let Expr::Call(c) = e {
            // SSE arithmetic on words that hold floats.
            let name = text(&c.func).replace(' ', "");
            let op: Option<syn::BinOp> = match name.as_str() {
                "Float32::add" => Some(parse_quote!(+)),
                "Float32::sub" => Some(parse_quote!(-)),
                "Float32::mul" => Some(parse_quote!(*)),
                "Float32::div" => Some(parse_quote!(/)),
                _ => None,
            };
            if let Some(op) = op {
                visit_mut::visit_expr_call_mut(self, c);
                let (a, b) = (&c.args[0], &c.args[1]);
                *e = parse_quote!((f32::from_bits(#a) #op f32::from_bits(#b)).to_bits());
                return;
            }
        }
        if let Expr::Try(_) = e {
            self.0.fail(format!("cannot follow `{}`", text(e)));
            return;
        }
        self.1.push(role(e));
        if let Expr::Unary(u) = e
            && matches!(u.op, UnOp::Not(_))
        {
            self.visit_expr_mut(&mut u.expr);
            self.1.pop();
            return;
        }
        visit_mut::visit_expr_mut(self, e);
        self.1.pop();
    }
}

/// What an expression does with what it holds, in a few words.
fn role(e: &Expr) -> String {
    let all = text(e).replace('\n', " ");
    let all: String = all.chars().take(90).collect();
    let kind = match e {
        Expr::Binary(b) => format!("binary {}", text(&b.op)),
        Expr::MethodCall(m) => format!("method {}", m.method),
        Expr::Call(c) => format!("call {}", text(&c.func).replace(' ', "")),
        Expr::Unary(u) => format!("unary {}", text(&u.op)),
        Expr::Cast(_) => "cast".into(),
        Expr::Paren(_) => "paren".into(),
        Expr::If(_) => "if".into(),
        Expr::Index(_) => "index".into(),
        Expr::Tuple(_) => "tuple".into(),
        Expr::Block(_) => "block".into(),
        _ => "other".into(),
    };
    format!("{kind} | {all}")
}

/// Whether a function returns more than one word.
pub(super) fn several(output: &syn::ReturnType) -> bool {
    text(output).replace("()", "").contains("(u")
}

/// Bind every function of a group. Runs until nothing new is learnt about any
/// of them, because each depends on what the others take and return.
pub(super) fn bind(
    tables: &Tables<'_>,
    symbols: &BTreeMap<String, u32>,
    functions: &BTreeMap<u32, syn::ItemFn>,
) -> (Known, BTreeMap<u32, Result<Bound, String>>) {
    let signatures: BTreeMap<u32, Vec<String>> = functions
        .iter()
        .map(|(&id, f)| {
            let names = f.sig.inputs.iter().filter_map(|a| match a {
                syn::FnArg::Typed(t) => match &*t.pat {
                    Pat::Ident(p) => Some(p.ident.to_string()),
                    _ => None,
                },
                syn::FnArg::Receiver(_) => None,
            });
            (id, names.filter(|n| n != "memory").collect())
        })
        .collect();
    let pairs = functions.iter().filter(|(_, f)| several(&f.sig.output));
    let pairs: BTreeSet<u32> = pairs.map(|(&id, _)| id).collect();
    let mut known = Known {
        sure: links::surely(functions, symbols, &signatures).into(),
        ..Known::default()
    };
    let mut round = 0;
    // Each function sees what those before it showed. For a whole program that
    // is too much to hand over every time.
    let step = functions.len() / 500 + 1;
    let list: Vec<Shared<(u32, &syn::ItemFn)>> =
        functions.iter().map(|(&id, f)| Shared((id, f))).collect();
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    let walk = |seen: &Known, base: &Known, &Shared((id, f)): &Shared<(u32, &syn::ItemFn)>| {
        walk_one(tables, symbols, &signatures, &pairs, seen, base, id, f)
    };
    // How many are walked beside each other before what they learnt is
    // applied, in whole steps. It grows while few have to be walked again,
    // and shrinks when many do.
    let mut wide = threads * 4;
    loop {
        round += 1;
        let mut out = BTreeMap::new();
        let mut learnt = known.clone();
        let mut at = 0;
        while at < list.len() {
            let end = list.len().min(at + wide.div_ceil(step) * step);
            let window = &list[at..end];
            let walked = match window {
                [one] => vec![Shared(walk(&learnt, &learnt, one))],
                _ => parallel(window, threads, |item| Shared(walk(&learnt, &learnt, item))),
            };
            let mut walked = walked.into_iter();
            // When each key changed, by the place of the walk in the round.
            let mut changed = next::Changed::default();
            let mut again = 0;
            for (c, chunk) in window.chunks(step).enumerate() {
                let start = at + c * step;
                // A walk saw what was learnt before its step, and learnt on
                // from what was learnt before itself.
                let mine = walked.by_ref().take(chunk.len());
                // What was changed in this step, to see what it saw.
                let mut undo = next::Undo::default();
                let mut seen = None;
                for (k, (item, Shared(w))) in chunk.iter().zip(mine).enumerate() {
                    let n = start + k;
                    let w = match w.delta.stale(&changed, start, n) {
                        true => {
                            again += 1;
                            let shown = match k {
                                0 => &learnt,
                                _ => seen.get_or_insert_with(|| {
                                    let mut seen = learnt.clone();
                                    undo.revert(&mut seen);
                                    seen
                                }),
                            };
                            walk(shown, &learnt, item)
                        }
                        false => w,
                    };
                    let id = item.0.0;
                    if let Some((errors, memory)) = &w.blockers {
                        record_blockers(id, errors, *memory);
                    }
                    w.delta.apply(&mut learnt, &mut changed, n, &mut undo);
                    out.insert(id, w.result);
                }
            }
            if again * 20 < window.len() {
                wide = (wide * 2).min(4096);
            } else if again * 5 > window.len() {
                wide = (wide / 2).max(threads);
            }
            at = end;
        }
        if learnt == known || round == 32 {
            return (known, out);
        }
        known = learnt;
    }
}

/// Lets syntax trees cross threads. Their tokens share counts that are not
/// atomic, which is safe as long as no two threads touch one tree at once:
/// each function is walked by one thread, and what a walk returns is only
/// used once its thread has finished.
struct Shared<T>(T);
unsafe impl<T> Send for Shared<T> {}
unsafe impl<T> Sync for Shared<T> {}

/// `f` of each item, on up to `threads` threads, in order.
fn parallel<T: Sync, R: Send>(items: &[T], threads: usize, f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let at = std::sync::atomic::AtomicUsize::new(0);
    let mut out: Vec<Option<R>> = items.iter().map(|_| None).collect();
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads.min(items.len()))
            .map(|_| {
                scope.spawn(|| {
                    let mut done = Vec::new();
                    loop {
                        let n = at.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some(item) = items.get(n) else { break };
                        done.push((n, f(item)));
                    }
                    done
                })
            })
            .collect();
        for worker in workers {
            for (n, r) in worker.join().unwrap() {
                out[n] = Some(r);
            }
        }
    });
    out.into_iter().map(|r| r.unwrap()).collect()
}

/// One walk over a function: its result, what it learnt, and its blockers
/// unless it is forced.
struct Walked {
    result: Result<Bound, String>,
    delta: next::Delta,
    blockers: Option<(Vec<String>, bool)>,
}

#[allow(clippy::too_many_arguments)]
fn walk_one(
    tables: &Tables<'_>,
    symbols: &BTreeMap<String, u32>,
    signatures: &BTreeMap<u32, Vec<String>>,
    pairs: &BTreeSet<u32>,
    seen: &Known,
    base: &Known,
    id: u32,
    f: &syn::ItemFn,
) -> Walked {
    let forced = tables.forced.contains(&id);
    let view = next::View::of(seen);
    let mut walk = Walk::new(
        tables,
        symbols,
        signatures,
        &view,
        next::Next::over(base),
        pairs,
        id,
    );
    walk.several = pairs.contains(&id);
    walk.stub = forced;
    let bound = walk.run(&f.block);
    {
        let based = walk.based.borrow();
        for e in walk.errors.iter_mut() {
            if e.starts_with("uses the address in `")
                && let Some(name) = e.split('`').nth(1)
            {
                let used = if based.contains(name) {
                    "followed"
                } else {
                    "never followed"
                };
                if let Some(i) = e.rfind(']') {
                    e.insert_str(i, &format!(" | {used}"));
                }
            }
        }
    }
    let memory = super::flow::names(&bound.block, "memory");
    let blockers = (!forced).then(|| (walk.errors.clone(), memory));
    let result = match walk.error.take() {
        Some(why) => Err(why),
        None if memory => Err("still uses memory".into()),
        None => Ok(bound),
    };
    if result.is_err() {
        walk.next.discard_specializations(|key| {
            key.0 != id && tables.forced.contains(&key.0)
                && !tables.inputs.contains_key(key)
                && matches!(tables.pointees.get(key), Some(Pointee::Void))
        });
    }
    walk.next.stubbed.remove(&id);
    // What cannot be bound is called through its declared signature.
    let result = match result {
        Err(why) if !forced && tables.bridge.contains_key(&id) => {
            let mut next = std::mem::replace(&mut walk.next, next::Next::over(base));
            next.roots.insert(id, BTreeMap::new());
            next.discard_selections(id);
            next.stubbed.insert(id, why);
            walk = Walk::new(tables, symbols, signatures, &view, next, pairs, id);
            walk.several = pairs.contains(&id);
            walk.stub = true;
            Ok(walk.run(&f.block))
        }
        result => result,
    };
    let result = result.map(|mut b| {
        super::flow::merge(&signatures[&id], &mut b.block);
        // After that, as it can take two alike for one.
        b.block.stmts.splice(0..0, std::mem::take(&mut b.locals));
        b
    });
    let next = std::mem::replace(&mut walk.next, next::Next::over(base));
    drop(walk);
    Walked {
        result,
        delta: next::Delta::new(next, &view),
        blockers,
    }
}

/// `test` with these arms, as `if test { yes } else { no }` without an empty
/// `else`. The arms are bound already, so they are put in place as they are:
/// the body that holds them is read again from its text in the end.
fn with_arms(mut test: syn::ExprIf, yes: Vec<Stmt>, no: Vec<Stmt>) -> Expr {
    test.then_branch.stmts = yes;
    if !no.is_empty() {
        let block = Block {
            brace_token: Default::default(),
            stmts: no,
        };
        let no = Expr::Block(syn::ExprBlock {
            attrs: Vec::new(),
            label: None,
            block,
        });
        test.else_branch = Some((Default::default(), Box::new(no)));
    }
    Expr::If(test)
}

/// The body of a function that is only called through its signature.
pub(super) fn stand_in_block() -> Block {
    parse_quote!({ todo!("not converted yet: called through its declared signature") })
}

/// What stands for a register that a call left undefined.
fn leftover(b: &Block) -> Option<u64> {
    struct Find(Option<u64>);
    impl<'a> Visit<'a> for Find {
        fn visit_expr_lit(&mut self, l: &'a syn::ExprLit) {
            let n = number(&Expr::Lit(l.clone()));
            let mark = u64::from(crate::binary::methods::CLOBBERED) >> 8;
            self.0 = self.0.or(n.filter(|n| n >> 8 == mark));
        }
    }
    let mut find = Find(None);
    find.visit_block(b);
    find.0
}

/// One function of a group in its final types.
pub(super) struct Owned {
    pub block: Block,
    /// Owners first, then the other inputs: name, type.
    pub inputs: Vec<(String, String)>,
    /// Lifted name of each input, indexed by its name before any words join.
    pub lifted_inputs: BTreeMap<String, String>,
    /// Old input names for each parameter that now holds both words.
    pub wide_inputs: BTreeMap<String, [String; 2]>,
    /// How many of them are owners.
    pub owners: usize,
    pub answer: Answer,
    /// Type of each part of the result. Empty for an index or object.
    pub results: Vec<String>,
    /// Whether it returns an error where the original leaves the objects.
    pub stops: bool,
    /// Whether one context stands for its owners.
    pub context: bool,
    /// Types of places.
    pub types: BTreeMap<String, String>,
}

/// Why each function of a program cannot be bound, for those that cannot.
pub(super) fn reasons(
    tables: &Tables<'_>,
    symbols: &BTreeMap<String, u32>,
    functions: &mut BTreeMap<u32, syn::ItemFn>,
) -> BTreeMap<u32, String> {
    ready(functions, symbols);
    let (_, bound) = bind(tables, symbols, functions);
    let refused = bound.into_iter().filter_map(|(id, b)| Some((id, b.err()?)));
    refused.collect()
}

/// Bring the lifted code into the form that is bound.
fn ready(functions: &mut BTreeMap<u32, syn::ItemFn>, symbols: &BTreeMap<String, u32>) {
    super::words::trim(functions, symbols);
    for f in functions.values_mut() {
        super::prepare::matches(&mut f.block);
        super::prepare::masks(&mut f.block);
        super::prepare::divisions(&mut f.block);
        super::runs::settle(&mut f.block);
    }
}

/// Bind a closed group and give every word its type. `results` has the declared
/// type of some results.
pub(super) fn group(
    tables: &Tables<'_>,
    symbols: &BTreeMap<String, u32>,
    functions: &mut BTreeMap<u32, syn::ItemFn>,
    results: &BTreeMap<u32, String>,
    spelling: &super::names::Spelling,
) -> (Known, BTreeMap<u32, Result<Owned, String>>) {
    ready(functions, symbols);
    let (known, bound) = bind(tables, symbols, functions);
    let mut out = BTreeMap::new();
    let mut typed = BTreeMap::new();
    for (id, result) in bound {
        let b = match result {
            Ok(b) => b,
            Err(why) => {
                out.insert(id, Err(why));
                continue;
            }
        };
        let mut inputs = Vec::new();
        for (root, mutable) in &known.roots[&id] {
            let owner = tables.globals.of_root(root);
            let owner = &owner.unwrap().owner;
            let by = if *mutable { "&mut " } else { "&" };
            inputs.push((root.clone(), format!("{by}{owner}")));
        }
        for a in &functions[&id].sig.inputs {
            let syn::FnArg::Typed(t) = a else { continue };
            let name = text(&t.pat);
            if name == "memory" {
                continue;
            }
            let key = (id, name.clone());
            let ty = match known.inputs.get(&key) {
                Some(ty) if known.written.contains(&key) => format!("&mut {ty}"),
                Some(ty) => format!("&{ty}"),
                None => "u32".into(),
            };
            inputs.push((name, ty));
        }
        // The objects behind handles come last.
        for (name, link) in known.links.get(&id).into_iter().flatten() {
            let by = match known.written.contains(&(id, name.clone())) {
                true => "&mut ",
                false => "&",
            };
            inputs.push((name.clone(), format!("Option<{by}{}>", link.ty)));
        }
        let answer = match &known.answers[&id] {
            Answer::Unit => None,
            Answer::Word => Some("u32".to_owned()),
            Answer::Bool => Some("bool".to_owned()),
            Answer::Index { .. } | Answer::Object { .. } => Some(String::new()),
        };
        let words = match &functions[&id].sig.output {
            syn::ReturnType::Type(_, t) => {
                let commas = text(t).matches(',').count();
                // One belongs to `Result<_, E>`.
                commas - usize::from(text(t).starts_with("Result"))
            }
            syn::ReturnType::Default => 0,
        };
        let outs = (1..=words).map(|n| match known.extras.get(&(id, n)) {
            Some(Answer::Object { ty, .. }) => format!("&{LENT} {ty}"),
            _ => "u32".to_owned(),
        });
        let results: Vec<_> = answer.into_iter().chain(outs).collect();
        typed.insert(
            id,
            super::words::Typed {
                block: b.block,
                owners: known.roots[&id].len(),
                inputs,
                types: b.types,
                results,
                stems: BTreeMap::new(),
            },
        );
    }
    let peek = |at: &str, typed: &BTreeMap<u32, super::words::Typed>| {
        if let Some(id) = std::env::var("OXIDISE_PEEK")
            .ok()
            .and_then(|s| u32::from_str_radix(&s, 16).ok())
            && let Some(f) = typed.get(&id)
        {
            eprintln!("PEEK {at}: {:?} {}", f.inputs, text(&f.block));
        }
    };
    super::words::declared(&mut typed, symbols, &tables.scalars);
    peek("typed", &typed);
    let floats = results.iter().filter(|(_, ty)| *ty == "f32");
    let floats = floats.filter(|(id, _)| known.answers.get(id) == Some(&Answer::Word));
    super::words::floats(&mut typed, symbols, &floats.map(|(&id, _)| id).collect());
    super::words::settle(&mut typed, symbols, super::surface::tidy);
    peek("settle", &typed);
    for f in typed.values_mut() {
        super::read::finish(&mut f.block);
    }
    super::words::signs(&mut typed, symbols, super::surface::tidy);
    peek("signs", &typed);
    super::words::results(&mut typed, symbols, super::surface::tidy);
    peek("results", &typed);
    super::words::settle(&mut typed, symbols, super::surface::tidy);
    for f in typed.values_mut() {
        super::read::counted(&mut f.block, &f.types);
        super::read::finish(&mut f.block);
    }
    let answers = known.answers.iter().filter_map(|(&id, a)| {
        let ty = match a {
            // The last word says what it is.
            Answer::Index { ty, .. } => &ty[ty.rfind(|c: char| c.is_uppercase())?..],
            Answer::Object { ty, .. } => ty.strip_suffix("Interface").unwrap_or(ty),
            _ => return None,
        };
        Some((id, snake(ty)))
    });
    let lifted: BTreeMap<u32, Vec<String>> = typed
        .iter()
        .map(|(&id, f)| {
            (
                id,
                f.inputs
                    .iter()
                    .skip(f.owners)
                    .map(|(name, _)| name.clone())
                    .collect(),
            )
        })
        .collect();
    super::names::choose(
        &mut typed,
        |_| symbols,
        &answers.collect(),
        spelling,
        &tables.argument_names,
    );
    for (id, mut f) in typed {
        let mutable = f.inputs.iter().filter(|(_, t)| t.starts_with("&mut"));
        let mutable = mutable.map(|(n, _)| n.clone()).collect();
        super::names::inline(&mut f.block, &mutable);
        super::names::renumber(&mut f, &spelling.reserved);
        let mut types = f.types.clone();
        types.extend(f.inputs.iter().cloned());
        super::surface::tidy(&mut f.block, &types);
        super::names::updates(&mut f.block);
        super::read::finish(&mut f.block);
        super::surface::polish(&mut f.block);
        if let Some(left) = leftover(&f.block) {
            out.insert(id, Err(format!("reads a register nobody set ({left:#x})")));
            continue;
        }
        out.insert(
            id,
            Ok(Owned {
                block: f.block,
                owners: known.roots[&id].len(),
                lifted_inputs: f
                    .inputs
                    .iter()
                    .skip(f.owners)
                    .map(|(name, _)| name.clone())
                    .zip(lifted[&id].iter().cloned())
                    .collect(),
                inputs: f.inputs,
                wide_inputs: BTreeMap::new(),
                answer: known.answers[&id].clone(),
                results: f.results,
                stops: false,
                context: false,
                types,
            }),
        );
    }
    (known, out)
}

/// A bound function for the tests of the passes that come after this one.
#[cfg(test)]
pub(super) fn example(source: &str, types: &[(&str, &str)]) -> Owned {
    let of = |ty: &syn::Type| text(ty).replace(' ', "").replace("&mut", "&mut ");
    let f: syn::ItemFn = syn::parse_str(source).unwrap();
    let inputs: Vec<_> = f
        .sig
        .inputs
        .iter()
        .map(|i| match i {
            syn::FnArg::Typed(t) => (text(&t.pat), of(&t.ty)),
            syn::FnArg::Receiver(_) => unreachable!(),
        })
        .collect();
    Owned {
        lifted_inputs: inputs
            .iter()
            .map(|(name, _)| (name.clone(), name.clone()))
            .collect(),
        inputs,
        wide_inputs: BTreeMap::new(),
        block: *f.block,
        owners: 0,
        answer: Answer::Unit,
        results: Vec::new(),
        stops: false,
        context: false,
        types: types
            .iter()
            .map(|(k, t)| ((*k).into(), (*t).into()))
            .collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::super::virtuals::settle;
    use super::super::{Binding, bind::globals, closed::Closed, group, tree::Tree};
    use super::*;

    const OWNERS: &str = "type\toriginal\tsize\tcrate\tside\tsource
Bell\tbell\t4\ta\tb\tt
Door\tdoor\t64\ta\tb\tt
Hall\thall\t136\ta\tb\tt
";
    const FIELDS: &str = "type\tfield\toffset\twidth\trust_type\tpointee\tsource
Door\ttable\t0\t4\tu32\t\tt
Door\tstate\t4\t4\tu32\t\tt
Hall\tsize\t0\t4\tu32\t\tt
Hall\tfront\t8\t64\tDoor\t\tt
Hall\tback\t72\t64\tDoor\t\tt
";
    const METHODS: &str = "owner\tslot\tname\targuments\tresult
Bell\t4\tring\t1\t
Door\t8\tcheck\t1\tu32
Door\t12\tclose\t0\t
";

    fn binding(fields: &str, methods: &str, inputs: &[(&str, &str)]) -> Binding {
        let inputs = inputs.iter();
        let inputs = inputs.map(|(name, ty)| ((1, (*name).into()), (*ty).into()));
        Binding {
            owners: Table::from_tsv(OWNERS, fields).unwrap(),
            methods: crate::binary::methods::from_tsv(methods).unwrap(),
            inputs: inputs.collect(),
            ..Binding::default()
        }
    }

    /// The bound text of a function that takes `x` and `n`.
    fn bound(binding: &Binding, body: &str) -> Result<String, String> {
        beside(binding, body, &[], &[])
    }

    /// The same beside other functions, which are 2, 3 and so on. Those in
    /// `floats` return one.
    fn beside(
        binding: &Binding,
        body: &str,
        others: &[&str],
        floats: &[u32],
    ) -> Result<String, String> {
        let source = format!(
            "fn f<M: Memory>(memory: &mut M, x: u32, n: u32) -> Result<u32, M::Error> {{ {body} }}"
        );
        let mut functions: BTreeMap<u32, syn::ItemFn> =
            [(1, syn::parse_str(&source).unwrap())].into();
        let mut symbols = BTreeMap::new();
        for (id, other) in (2..).zip(others) {
            let f: syn::ItemFn = syn::parse_str(other).unwrap();
            symbols.insert(f.sig.ident.to_string(), id);
            functions.insert(id, f);
        }
        let closed = Closed::default();
        let tables = Tables {
            floats: floats.iter().copied().collect(),
            ..group::tables(binding, &closed, None).unwrap()
        };
        let (_, mut all) = bind(&tables, &symbols, &functions);
        let mut out = all.remove(&1).unwrap()?;
        super::super::virtuals::retain_called(&mut BTreeSet::new(), [&mut out.block]);
        Ok(text(&out.block).replace(char::is_whitespace, ""))
    }

    #[test]
    fn inline_read_uses_the_matching_payload_group() {
        let fields = "type\tfield\toffset\twidth\trust_type\tpointee\tsource
Door\tother\t4\t4\tu32\t\tt
Hall\tcount\t4\t4\ti32\t\tt
Door\tstate\t8\t4\tu32\t\tt
";
        let mut b = binding(fields, "", &[("x", "Bell")]);
        b.variants
            .insert("Bell".into(), vec!["Door".into(), "Hall".into()]);
        let places = "entry\tfile\towner\tname\n00000001\thall\tHall\tcheck_count\n";
        b.tree = Tree::from_tsv(places, "", "", "").unwrap();
        let body = "if n == 0u32 || memory.read(x.wrapping_add(4u32), 4u32)? <= n {
            return Ok(0u32);
        } Ok(n)";
        let out = bound(&b, body).unwrap();
        assert!(out.contains(".hall().count"), "{out}");
        let other = bound(&b, &body.replace("add(4u32)", "add(8u32)")).unwrap();
        assert!(other.contains(".door().state"), "{other}");
        assert!(bound(&b, &body.replace("add(4u32)", "add(12u32)")).is_err());
    }

    #[test]
    fn a_result_in_a_payload_keeps_the_selected_group() {
        let fields = "type\tfield\toffset\twidth\trust_type\tpointee\tsource
Hall\tcount\t4\t4\ti32\t\tt
Hall\tdoors\t8\t128\t[Door; 2]\t\tt
";
        let mut b = binding(fields, "", &[]);
        b.variants.insert("Bell".into(), vec!["Hall".into()]);
        let row = "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource
00460000\t4\tHouse\tvalue\tpointer\t\t\tBell\tt
";
        b.globals = globals(row).unwrap();
        let f = parse_quote! {
            fn f<M: Memory>(memory: &mut M, n: u32) -> Result<u32, M::Error> {
                let p = memory.read(0x460000u32, 4u32)?;
                if memory.read(p.wrapping_add(4u32), 4u32)? <= n { return Ok(0u32); }
                Ok(p.wrapping_add(8u32).wrapping_add(n.wrapping_mul(64u32)))
            }
        };
        let closed = Closed::default();
        let mut tables = group::tables(&b, &closed, None).unwrap();
        tables.bridge.insert(1, Answer::Word);
        let (known, mut all) = bind(&tables, &BTreeMap::new(), &[(1, f)].into());
        let out = text(&all.remove(&1).unwrap().unwrap().block).replace(' ', "");
        assert!(known.stubbed.is_empty(), "{:?}", known.stubbed);
        assert!(out.contains("Some(&house.value.hall().doors["), "{out}");
    }

    /// The mark of a word of a method, on an object at an offset from `x`.
    fn mark(offset: u32, slot: u32, word: u32) -> String {
        format!("x.wrapping_add({}u32)", BASE + offset + slot * 16 + word)
    }

    #[test]
    fn an_owner_with_fields_or_functions_is_a_struct() {
        let names = |all: &[&str]| all.iter().map(|n| (*n).to_owned()).collect::<BTreeSet<_>>();
        let mut b = binding(FIELDS, METHODS, &[]);
        let split = |b: &Binding| settle(b, None).map(|v| (v.split, v.traits)).unwrap();
        assert_eq!(split(&b), (names(&["Door"]), names(&["Bell"])));
        // The address of the table alone is no field.
        let bare = FIELDS.replace("Door\tstate\t4\t4\tu32\t\tt\n", "");
        let only = binding(&bare, METHODS, &[]);
        assert_eq!(split(&only), (names(&[]), names(&["Bell", "Door"])));
        let places = "entry\tfile\towner\tname\n00000001\thall\tBell\tmute\n";
        b.tree = Tree::from_tsv(places, "", "", "").unwrap();
        assert_eq!(split(&b), (names(&["Bell", "Door"]), names(&[])));
    }

    #[test]
    fn something_else_in_place_of_the_table_keeps_a_trait() {
        let wide = FIELDS.replace("Door\ttable\t0\t4\tu32", "Door\tsides\t0\t2\tu16");
        let mut b = binding(&wide, METHODS, &[("x", "Door")]);
        assert!(settle(&b, None).unwrap().traits.contains("Door"));
        let why = bound(
            &b,
            "let v = memory.read(x.wrapping_add(4u32), 4u32)?; Ok(v)",
        );
        assert!(why.unwrap_err().contains("only by its virtual methods"));
        let places = "entry\tfile\towner\tname\n00000001\thall\tDoor\topen\n";
        b.tree = Tree::from_tsv(places, "", "", "").unwrap();
        assert!(settle(&b, None).unwrap_err().contains("`sides`"));
    }

    #[test]
    fn a_struct_calls_through_its_methods_and_keeps_its_fields() {
        let b = binding(FIELDS, METHODS, &[("x", "Door")]);
        let body = format!(
            "let t = memory.read(x, 4u32)?;
            let _ = memory.read(t.wrapping_add(8u32), 4u32)?;
            memory.write({}, 4u32, n)?;
            let v = memory.read({}, 4u32)?;
            memory.write(x.wrapping_add(4u32), 4u32, v)?;
            let _ = memory.read({}, 4u32)?;
            Ok(0u32)",
            mark(0, 8, 0),
            mark(0, 8, 15),
            mark(0, 12, 15)
        );
        let out = bound(&b, &body).unwrap();
        assert!(out.contains("letv=x.methods.check(n);x.state=v;"), "{out}");
        assert!(out.contains("x.methods.close();"), "{out}");
    }

    const CHECK: &str = "fn check<M: Memory>(memory: &mut M, ecx: u32, arg_1: u32) -> Result<u32, M::Error> { let v = memory.read(ecx.wrapping_add(4u32), 4u32)?; Ok(v.wrapping_add(arg_1)) }";
    const CLOSE: &str = "fn close<M: Memory>(memory: &mut M, ecx: u32) -> Result<u32, M::Error> { memory.write(ecx.wrapping_add(4u32), 4u32, 0u32)?; Ok(0u32) }";

    #[test]
    fn a_method_with_one_function_is_a_plain_call() {
        let mut b = binding(FIELDS, METHODS, &[("x", "Door")]);
        let places =
            "entry\tfile\towner\tname\n00000002\thall\tDoor\tcheck\n00000003\thall\tDoor\tclose\n";
        b.tree = Tree::from_tsv(places, "", "", "").unwrap();
        let body = format!(
            "memory.write({}, 4u32, n)?;
            let v = memory.read({}, 4u32)?;
            let _ = memory.read({}, 4u32)?;
            Ok(v)",
            mark(0, 8, 0),
            mark(0, 8, 15),
            mark(0, 12, 15)
        );
        let out = beside(&b, &body, &[CHECK, CLOSE], &[]).unwrap();
        assert!(out.contains("=check(x,n);"), "{out}");
        assert!(out.contains("close(x);"), "{out}");
        assert!(!out.contains("methods"), "{out}");
        // One that needs more than the object and its arguments is no method.
        let more = CHECK.replace("arg_1: u32", "arg_1: u32, edi: u32");
        let why = beside(&b, &body, &[&more, CLOSE], &[]).unwrap_err();
        assert!(why.contains("also reads edi"), "{why}");
        // The caller of a method finds its result in EAX, and a float is not there.
        let why = beside(&b, &body, &[CHECK, CLOSE], &[2]).unwrap_err();
        assert!(why.contains("which returns a float"), "{why}");
        assert!(beside(&b, &body, &[CHECK, CLOSE], &[3]).is_ok());
        // Without the function there is nothing to call.
        assert!(
            bound(&b, &body)
                .unwrap_err()
                .contains("00000002, which is refused")
        );
    }

    #[test]
    fn a_result_that_nothing_reads_still_has_its_call() {
        let b = binding(FIELDS, METHODS, &[("x", "Door")]);
        let body = format!(
            "memory.write({}, 4u32, n)?; let _ = memory.read({}, 4u32)?; Ok(0u32)",
            mark(0, 8, 0),
            mark(0, 8, 15)
        );
        let out = bound(&b, &body).unwrap();
        assert!(out.contains("x.methods.check(n);"), "{out}");
        // A method without a result has none to use.
        let body = format!("let v = memory.read({}, 4u32)?; Ok(v)", mark(0, 12, 15));
        let why = bound(&b, &body).unwrap_err();
        assert!(why.contains("close, which has none"), "{why}");
    }

    #[test]
    fn a_masked_input_selects_a_handle_in_a_global_row() {
        let fields = format!("{FIELDS}Door\troom\t8\t4\tu32\tHall\tt\n");
        let mut b = binding(&fields, METHODS.lines().next().unwrap(), &[]);
        let row = "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n00460000\t256\tHouse\tdoors\tarray\t64\t4\tDoor\tt\n";
        b.globals = globals(row).unwrap();
        let body = "let slot = n & 3u32; let offset = slot.wrapping_mul(64u32);
            let room = memory.read(offset.wrapping_add(0x460008u32), 4u32)?;
            let size = memory.read(room, 4u32)?; Ok(size)";
        let out = bound(&b, body).unwrap();
        assert!(out.contains(".ok_or(Outside::Null)?.size"), "{out}");
        // A load is not an immutable input, even if its bits are masked.
        let loaded = body.replace("n &", "memory.read(0x460004u32, 4u32)? &");
        assert!(bound(&b, &loaded).is_err());
    }

    fn indexed_call(selector: Expr, result: Expr) -> (Known, Result<String, String>) {
        let fields = format!("{FIELDS}Door\troom\t8\t4\tu32\tHall\tt\n");
        let mut b = binding(&fields, NO_METHODS, &[]);
        b.globals = globals("address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n00460000\t256\tHouse\tdoors\tarray\t64\t4\tDoor\tt\n").unwrap();
        let f = parse_quote! {
            fn f<M: Memory>(memory: &mut M, x: u32, n: u32) -> Result<u32, M::Error> {
                let slot = #selector;
                let size = g(memory, n, slot)?;
                Ok(size)
            }
        };
        let g = parse_quote! {
            fn g<M: Memory>(memory: &mut M, value: u32, n: u32) -> Result<u32, M::Error> {
                let offset = (n & 3u32).wrapping_mul(64u32);
                let room = memory.read(offset.wrapping_add(0x460008u32), 4u32)?;
                memory.write(room, 4u32, value)?;
                Ok(#result)
            }
        };
        let closed = Closed::default();
        let mut tables = group::tables(&b, &closed, None).unwrap();
        tables.bridge.insert(2, Answer::Word);
        let (known, mut all) = bind(&tables, &[("g".into(), 2)].into(), &[(1, f), (2, g)].into());
        let caller = all.remove(&1).unwrap().map(|b| text(&b.block).replace(' ', ""));
        (known, caller)
    }

    #[test]
    fn indexed_calls_forward_the_actual_input_and_combine_masks() {
        let (known, caller) = indexed_call(parse_quote!(x & 5u32), parse_quote!(value));
        assert!(known.stubbed.is_empty(), "{:?}", known.stubbed);
        let caller = caller.unwrap();
        let link = &known.links[&1]["room"];
        let selected = link.selection.as_ref().unwrap();
        assert_eq!((&*selected.input, selected.mask), ("x", 1));
        assert!(caller.contains("room.as_deref_mut()"), "{caller}");
    }

    #[test]
    fn an_indexed_call_cannot_substitute_a_loaded_word() {
        let (known, caller) = indexed_call(
            parse_quote!(memory.read(0x460004u32, 4u32)?),
            parse_quote!(value),
        );
        assert!(known.stubbed.is_empty(), "{:?}", known.stubbed);
        assert!(caller.is_err());
    }

    #[test]
    fn a_declared_callee_drops_the_failed_bodys_indexed_borrow() {
        let (known, caller) = indexed_call(
            parse_quote!(memory.read(0x460004u32, 4u32)?),
            parse_quote!(memory.read(room.wrapping_add(136u32), 4u32)?),
        );
        assert!(known.stubbed.contains_key(&2));
        assert!(!known.links.contains_key(&2));
        assert!(!known.inputs.contains_key(&(2, "room".into())));
        assert!(!known.written.contains(&(2, "room".into())));
        let caller = caller.unwrap();
        assert!(caller.contains("g(") && !caller.contains("room"), "{caller}");
    }

    #[test]
    fn an_out_of_range_projection_cannot_turn_every_handle_into_a_row() {
        let fields = format!("{FIELDS}Door\tbell\t8\t4\tu32\tBell\tt\nBell\tvolume\t0\t4\tu32\t\tt\n");
        let mut b = binding(&fields, METHODS.lines().next().unwrap(), &[]);
        let row = "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n00460000\t256\tHouse\tdoors\tarray\t64\t4\tDoor\tt\n";
        b.globals = globals(row).unwrap();
        let body = "let slot = n & 3u32; let offset = slot.wrapping_mul(64u32);
            let bell = memory.read(offset.wrapping_add(0x460008u32), 4u32)?;
            let volume = memory.read(bell.wrapping_add(4u32), 4u32)?; Ok(volume)";
        let why = bound(&b, body).unwrap_err();
        assert!(why.contains("does not prove a row"), "{why}");
    }

    #[test]
    fn a_guarded_output_keeps_null_and_borrows_only_on_the_write_path() {
        let b = binding(FIELDS, METHODS.lines().next().unwrap(), &[("x", "Door")]);
        let body = "if x != 0u32 { memory.write(x.wrapping_add(4u32), 4u32, n)?; } Ok(n)";
        let out = bound(&b, body).unwrap();
        assert!(out.contains("ifx!=0u32") && out.contains(".as_deref_mut().ok_or(Outside::Null)?.state=n"), "{out}");
        assert!(bound(&b, &body.replace("0u32", "1u32")).is_err());
    }

    #[test]
    fn packed_reads_join_whole_fields_in_little_endian_order() {
        let fields = format!("{FIELDS}Door\tcode\t8\t2\ti16\t\tt\nDoor\tflags\t10\t2\t[u8; 2]\t\tt\n");
        let b = binding(&fields, METHODS.lines().next().unwrap(), &[("x", "Door")]);
        let read = "memory.read(x.wrapping_add(8u32), 4u32)?";
        for body in [format!("let w = {read}; Ok(w)"), format!("Ok({read})")] {
            let out = bound(&b, &body).unwrap();
            assert!(out.contains("x.codeasu16asu32") && out.contains("x.flags[0])<<16") && out.contains("x.flags[1])<<24"), "{out}");
        }
        // The last byte has no declared field.
        assert!(bound(&b, &format!("Ok({})", read.replace("8u32", "9u32"))).is_err());
    }

    #[test]
    fn packed_writes_read_the_source_once_before_splitting() {
        let fields = format!("{FIELDS}Door\tbytes\t8\t8\t[u8; 8]\t\tt\n");
        let b = binding(&fields, METHODS.lines().next().unwrap(), &[("x", "Door")]);
        let body = "memory.write(x.wrapping_add(9u32), 4u32, memory.read(x.wrapping_add(8u32), 4u32)?)?; Ok(n)";
        let out = bound(&b, body).unwrap();
        assert_eq!(out.matches("x.bytes[0]").count(), 1, "{out}");
        assert!(out.contains("x.bytes[4]=(packed_word>>24u32)asu8"), "{out}");
    }

    #[test]
    fn partial_store_preserves_the_other_bytes_and_rejects_handles() {
        let fields = format!("{FIELDS}Door\tnext\t8\t4\tu32\tDoor\tt\n");
        let b = binding(&fields, METHODS.lines().next().unwrap(), &[("x", "Door")]);
        let body = "memory.write(x.wrapping_add(5u32), 2u32, n)?; Ok(n)";
        let out = bound(&b, body).unwrap();
        assert!(out.contains("x.state&!16776960u32") && out.contains("<<8u32)&16776960u32"), "{out}");
        assert!(bound(&b, &body.replace("5u32", "9u32")).is_err());
    }

    #[test]
    fn what_a_handle_leads_to_comes_from_the_caller() {
        let fields = format!("{FIELDS}Door\tnext\t8\t4\tu32\tDoor\tt\n");
        let methods = METHODS.lines().next().unwrap();
        let b = binding(&fields, methods, &[("x", "Door")]);
        let read = "let p = memory.read(x.wrapping_add(8u32), 4u32)?;";
        let run = |body: &str| bound(&b, &format!("{read} {body}"));
        let out = run("let v = memory.read(p.wrapping_add(4u32), 4u32)?; Ok(v)").unwrap();
        assert!(out.contains("next.ok_or(Outside::Null)?.state"), "{out}");
        assert!(!out.contains("letp="), "{out}");
        // That door can be `x` itself, which nobody else may change then.
        let why = run("memory.write(p.wrapping_add(4u32), 4u32, n)?; Ok(0u32)").unwrap_err();
        assert!(why.contains("can be the same object"), "{why}");
        // As a word it needs nothing.
        let out = run("memory.write(x.wrapping_add(4u32), 4u32, p)?; Ok(0u32)").unwrap();
        assert!(out.contains("letp=x.next;x.state=p;"), "{out}");
        // Afterwards it is another object than the caller passed.
        let why = run("memory.write(x.wrapping_add(8u32), 4u32, n)?;
            let q = memory.read(x.wrapping_add(8u32), 4u32)?;
            let v = memory.read(q.wrapping_add(4u32), 4u32)?; Ok(v)");
        let why = why.unwrap_err();
        assert!(why.contains("Door.next after it changed that"), "{why}");
    }

    #[test]
    fn a_struct_inside_another_is_found_unless_two_fit() {
        let b = binding(FIELDS, METHODS, &[("x", "Hall")]);
        let body = format!(
            "memory.write({}, 4u32, n)?; let _ = memory.read({}, 4u32)?; Ok(0u32)",
            mark(8, 8, 0),
            mark(8, 8, 15)
        );
        let out = bound(&b, &body).unwrap();
        assert!(out.contains("x.front.methods.check(n);"), "{out}");
        // The second object is 64 bytes on, as far as one place of the table.
        let more = METHODS.replace("\t12\tclose", "\t4\tclose");
        let b = binding(FIELDS, &more, &[("x", "Hall")]);
        assert!(bound(&b, &body).is_err());
    }

    #[test]
    fn a_struct_at_a_fixed_address_is_a_field_of_its_global() {
        let mut b = binding(FIELDS, METHODS, &[]);
        let row = "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n00460000\t64\tHouse\tdoor\tscalar\t\t\tDoor\tt\n";
        b.globals = globals(row).unwrap();
        let at = BASE + 0x46_0000 + 12 * 16 + 15;
        let body = format!("let _ = memory.read({at}u32, 4u32)?; Ok(0u32)");
        let out = bound(&b, &body).unwrap();
        assert!(out.contains("house.door.methods.close();"), "{out}");
    }

    #[test]
    fn the_object_a_global_root_holds_is_never_null() {
        // Table-driven: the test, and whether the way after it is the one kept.
        let cases = [
            ("if p == 0u32 { return Ok(1u32); }", "state"),
            ("if p != 0u32 { } else { return Ok(1u32); }", "state"),
        ];
        let mut b = binding(FIELDS, METHODS, &[]);
        let row = "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n00460000\t4\tDoorRoot\tvalue\tpointer\t\t\tDoor\tt\n";
        b.globals = globals(row).unwrap();
        for (test, field) in cases {
            let body = format!(
                "let p = memory.read(0x460000u32, 4u32)?; {test} let s = memory.read(p.wrapping_add(4u32), 4u32)?; Ok(s)"
            );
            let out = bound(&b, &body).unwrap();
            assert!(out.contains(field), "{out}");
            assert!(
                !out.contains("Ok(1u32)") && !out.contains("1u32"),
                "{test}: {out}"
            );
        }
    }

    #[test]
    fn two_pointers_to_one_type_compare_as_the_same_object() {
        let mut b = binding(FIELDS, METHODS, &[]);
        let row = "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n00460000\t4\tDoorRoot\tvalue\tpointer\t\t\tDoor\tt\n00460004\t4\tOtherDoorRoot\tvalue\tpointer\t\t\tDoor\tt\n";
        b.globals = globals(row).unwrap();
        let body = "let p = memory.read(0x460000u32, 4u32)?; let q = memory.read(0x460004u32, 4u32)?; let s = memory.read(p.wrapping_add(4u32), 4u32)?; let t = memory.read(q.wrapping_add(4u32), 4u32)?; if p == q { return Ok(s); } Ok(t)";
        let out = bound(&b, body).unwrap();
        assert!(out.contains("std::ptr::eq("), "{out}");
    }

    #[test]
    fn the_table_of_a_struct_is_no_word() {
        let b = binding(FIELDS, METHODS, &[("x", "Door")]);
        let why = bound(&b, "memory.write(x, 4u32, 4096u32)?; Ok(0u32)").unwrap_err();
        assert!(why.contains("table of functions of Door"), "{why}");
    }

    /// What two functions become. The first has a local of some bytes at
    /// [LOCALS] and passes it to the second, `fill`, as `x`.
    fn with_local(b: &Binding, bytes: u32, more: &[(u32, &str)]) -> Vec<Result<String, String>> {
        use super::super::locals::{LOCALS, Use};
        let (first, second) = (LOCALS, LOCALS + 4);
        let caller = format!(
            "fn f<M: Memory>(memory: &mut M) -> Result<u32, M::Error> {{
            memory.write({second}u32, 4u32, 7u32)?; let _ = fill(memory, {first}u32)?;
            let v = memory.read({second}u32, 4u32)?; Ok(v) }}"
        );
        let fill = "fn fill<M: Memory>(memory: &mut M, x: u32) -> Result<u32, M::Error> {
            memory.write(x.wrapping_add(4u32), 4u32, 1u32)?; Ok(0u32) }";
        let all = [(1, &*caller), (2, fill)];
        let all = all.iter().chain(more);
        let functions: BTreeMap<u32, syn::ItemFn> = all
            .map(|(id, source)| (*id, syn::parse_str(source).unwrap()))
            .collect();
        let local = Local {
            name: "local_1".into(),
            address: LOCALS,
            bytes,
            width: 4,
            uses: vec![Use {
                offset: 0,
                callee: 2,
                input: "x".into(),
                bytes: 8,
            }],
        };
        let closed = Closed::default();
        let tables = Tables {
            locals: [(1, vec![local])].into(),
            ..group::tables(b, &closed, None).unwrap()
        };
        let symbols = [("fill".to_owned(), 2)].into();
        let (_, all) = bind(&tables, &symbols, &functions);
        let text = |mut b: Bound| {
            super::super::locals::addresses(&mut b.block, |_, _, _| Vec::new());
            text(&b.block).replace(char::is_whitespace, "")
        };
        all.into_values().map(|b| b.map(text)).collect()
    }

    const NO_METHODS: &str = "owner\tslot\tname\targuments\tresult\n";

    #[test]
    fn a_local_has_the_type_that_its_callee_takes() {
        let mut b = binding(FIELDS, NO_METHODS, &[]);
        b.inputs.insert((2, "x".into()), "Door".into());
        let out = with_local(&b, 8, &[]);
        let caller = out[0].as_ref().unwrap();
        let start = "{letmutlocal_1=Door::cleared();local_1.state=7u32;fill(&mutlocal_1);";
        assert!(caller.starts_with(start), "{caller}");
        assert!(caller.ends_with("local_1.state}"), "{caller}");
        let fill = out[1].as_ref().unwrap();
        assert!(fill.contains("x.state=1u32;"), "{fill}");
    }

    #[test]
    fn a_local_that_nothing_types_is_a_row_of_words() {
        let out = with_local(&binding(FIELDS, NO_METHODS, &[]), 8, &[]);
        let caller = out[0].as_ref().unwrap();
        let start = "{letmutlocal_1=[0u32;2];local_1[1]=7u32;fill(&mutlocal_1);";
        assert!(caller.starts_with(start), "{caller}");
        assert!(caller.ends_with("local_1[1]}"), "{caller}");
        let fill = out[1].as_ref().unwrap();
        assert!(fill.contains("x[1]=1u32;"), "{fill}");
    }

    #[test]
    fn a_subtracted_index_keeps_its_frame_region() {
        use super::super::locals::LOCALS;
        let second = LOCALS + 96;
        let source = format!(
            "fn check<M: Memory>(memory: &mut M, c: u32) -> Result<u32, M::Error> {{
                let i = c.wrapping_sub(65);
                if i < 26 {{
                    let v = memory.read(core::convert::identity({second}u32).wrapping_add(i), 1u32)?;
                    Ok(v)
                }} else {{ Ok(0) }}
            }}"
        );
        let make = |n, address, bytes| Local {
            name: format!("local_{n}"),
            address,
            bytes,
            width: 1,
            uses: Vec::new(),
        };
        let locals = vec![make(1, LOCALS, 80), make(2, second, 26)];
        let functions = [(1, syn::parse_str(&source).unwrap())].into();
        let binding = Binding::default();
        let closed = Closed::default();
        let tables = Tables {
            locals: [(1, locals)].into(),
            ..group::tables(&binding, &closed, None).unwrap()
        };
        let (_, all) = bind(&tables, &BTreeMap::new(), &functions);
        let body = text(&all[&1].as_ref().unwrap().block).replace(char::is_whitespace, "");
        assert!(
            body.contains("local_2[") && !body.contains("local_1["),
            "{body}"
        );
    }

    #[test]
    fn a_guess_gives_way_to_what_another_caller_passes() {
        let mut b = binding(FIELDS, NO_METHODS, &[]);
        b.inputs.insert((3, "y".into()), "Hall".into());
        let other = "fn g<M: Memory>(memory: &mut M, y: u32) -> Result<u32, M::Error> {
            let _ = fill(memory, y.wrapping_add(8u32))?; Ok(0u32) }";
        let out = with_local(&b, 8, &[(3, other)]);
        let caller = out[0].as_ref().unwrap();
        assert!(caller.contains("Door::cleared()"), "{caller}");
        let other = out[2].as_ref().unwrap();
        assert!(other.contains("fill(&muty.front);"), "{other}");
    }

    #[test]
    fn a_local_that_cannot_be_its_type_is_refused() {
        // More of the frame than the type has.
        let mut b = binding(FIELDS, NO_METHODS, &[]);
        b.inputs.insert((2, "x".into()), "Door".into());
        let why = with_local(&b, 80, &[]).remove(0).unwrap_err();
        assert!(why.contains("80 bytes as one Door"), "{why}");
        // It would need an implementation of its methods.
        b.methods = crate::binary::methods::from_tsv(METHODS).unwrap();
        let why = with_local(&b, 8, &[]).remove(0).unwrap_err();
        assert!(why.contains("has virtual methods"), "{why}");
        // Zero is none of its states.
        let mut b = binding(FIELDS, NO_METHODS, &[]);
        b.inputs.insert((2, "x".into()), "Door".into());
        let states = "owner\tfield\tenum\tvariant\tvalue\nDoor\tstate\tDoorState\tOpen\t1\n";
        b.enums = super::super::states::from_tsv(states).unwrap();
        let why = with_local(&b, 8, &[]).remove(0).unwrap_err();
        assert!(why.contains("without a name for 0"), "{why}");
        // A call through its field has no place in the replay.
        let mut b = binding(FIELDS, NO_METHODS, &[]);
        b.inputs.insert((2, "x".into()), "Door".into());
        let row =
            "owner\tfield\tname\targuments\tconvention\tresult\nDoor\tstate\ttold\t0\tcdecl\t\n";
        b.callbacks = Callbacks::from_tsv(row, &b.owners, &[]).unwrap();
        let why = with_local(&b, 8, &[]).remove(0).unwrap_err();
        assert!(why.contains("holds a function"), "{why}");
    }

    #[test]
    fn a_type_that_is_a_local_can_start_as_zeros() {
        let b = binding(FIELDS, NO_METHODS, &[]);
        let closed = Closed::default();
        let emit = super::super::emit::Emit {
            tables: &group::tables(&b, &closed, None).unwrap(),
            known: &Known::default(),
            shared: None,
            handles: None,
            flags: None,
            placed: None,
            options: None,
            states: None,
            names: None,
        };
        let source = "fn f() { let mut local = Hall::cleared(); g(&mut local); }";
        let f = example(source, &[]);
        let out = emit.cleared(&[(1, f)].into()).source();
        assert!(out.contains("front: Door::cleared(),"), "{out}");
        assert!(out.contains("impl Door {"), "{out}");
        // Neither has the bytes that no field covers.
        assert!(!out.contains("gap_") && !out.contains("[0; "), "{out}");
        assert!(syn::parse_file(&out).is_ok(), "{out}");
    }

    #[test]
    fn half_of_a_number_of_64_bits_keeps_the_other_half() {
        let fields = "type\tfield\toffset\twidth\trust_type\tpointee\tsource
Hall\twide\t0\t8\tf64\t\tt
Hall\tlong\t8\t8\ti64\t\tt
";
        let b = binding(fields, METHODS, &[("x", "Hall")]);
        let body = "memory.write(x, 4u32, n)?;
            let v = memory.read(x.wrapping_add(4u32), 4u32)?;
            memory.write(x.wrapping_add(12u32), 4u32, v)?;
            Ok(0u32)";
        let out = bound(&b, body).unwrap();
        for part in [
            "x.wide=f64::from_bits(f64::to_bits(x.wide)&0xFFFF_FFFF_0000_0000u64|",
            "f64::to_bits(x.wide)>>32u32",
            "x.long=((x.longasu64)&0xFFFF_FFFFu64|",
        ] {
            assert!(out.contains(part), "{part} in {out}");
        }
        // Across the two halves.
        let body = "let v = memory.read(x.wrapping_add(2u32), 4u32)?; Ok(v)";
        assert!(bound(&b, body).is_err());
    }

    #[test]
    fn a_word_through_the_x87_stack_is_a_quiet_word() {
        let b = binding(FIELDS, METHODS, &[]);
        let ok = |value: &str| bound(&b, &format!("Ok({value})")).unwrap();
        let out = ok("Extended::from_f32(n).quiet().to_f32()");
        assert!(out.contains("Float32::quiet(n)"), "{out}");
        // Arithmetic in between stays as it is.
        let out = ok("Extended::from_f32(n).plus(Extended::from_f32(x)).to_f32()");
        assert!(out.contains(".plus(") && !out.contains("Float32"), "{out}");
        let out = ok("Float32::trunc_i32(n)");
        assert!(out.contains("Float32::trunc_i32(n)"), "{out}");
    }

    /// The bound text of a function whose `x` points at what its signature
    /// says, and what the group learnt about `x`.
    fn signed(pointee: Pointee, body: &str) -> (Result<String, String>, Option<String>, bool) {
        let b = binding(FIELDS, METHODS, &[]);
        let source = format!(
            "fn f<M: Memory>(memory: &mut M, x: u32, n: u32) -> Result<u32, M::Error> {{ {body} }}"
        );
        let functions: BTreeMap<u32, syn::ItemFn> = [(1, syn::parse_str(&source).unwrap())].into();
        let closed = Closed::default();
        let tables = Tables {
            pointees: [((1, "x".into()), pointee)].into(),
            ..group::tables(&b, &closed, None).unwrap()
        };
        let (known, mut all) = bind(&tables, &BTreeMap::new(), &functions);
        let key = (1, "x".to_owned());
        let out = all.remove(&1).unwrap();
        let out = out.map(|b| text(&b.block).replace(char::is_whitespace, ""));
        (
            out,
            known.inputs.get(&key).cloned(),
            known.written.contains(&key),
        )
    }

    fn number(ty: &str) -> Pointee {
        Pointee::Scalar(ty.into())
    }

    #[test]
    fn a_pointer_to_one_number_is_a_reference_to_it() {
        let read = "let v = memory.read(x, 4u32)?; Ok(v)";
        let (out, ty, written) = signed(number("f32"), read);
        assert_eq!(out.unwrap(), "{(*x).to_bits()}");
        assert_eq!((ty.as_deref(), written), (Some("f32"), false));
        let write = "memory.write(x, 4u32, n)?; Ok(0u32)";
        let (out, ty, written) = signed(number("i32"), write);
        assert_eq!(out.unwrap(), "{(*x)=(n)asi32;()}");
        assert_eq!((ty.as_deref(), written), (Some("i32"), true));
    }

    #[test]
    fn a_pointer_read_beyond_one_number_is_a_slice() {
        let cases = [
            (
                "let v = memory.read(x.wrapping_add(8u32), 4u32)?; Ok(v)",
                "x[2]",
            ),
            (
                "let v = memory.read(x.wrapping_add(n.wrapping_mul(4u32)), 4u32)?; Ok(v)",
                "x[nasusize]",
            ),
        ];
        for (body, place) in cases {
            let (out, ty, _) = signed(number("f32"), body);
            let out = out.unwrap();
            assert!(out.contains(place), "{out}");
            assert_eq!(ty.as_deref(), Some("[f32]"));
        }
        let bytes = "let v = memory.read(x.wrapping_add(n), 1u32)?; Ok(v)";
        let (out, ty, _) = signed(number("u8"), bytes);
        assert!(out.unwrap().contains("x[nasusize]"));
        assert_eq!(ty.as_deref(), Some("[u8]"));
    }

    #[test]
    fn a_use_that_disagrees_with_the_signature_says_how() {
        let cases = [
            (
                "let v = memory.read(x, 1u32)?; Ok(v)",
                "i32 by its signature, but is used 1 bytes at a time",
            ),
            (
                "let v = memory.read(x.wrapping_add(2u32), 4u32)?; Ok(v)",
                "i32 by its signature, but is used inside one",
            ),
            (
                "let v = memory.read(x.wrapping_add(n), 4u32)?; Ok(v)",
                "i32 by its signature, but is indexed in steps of part of one",
            ),
            (
                "let v = memory.read(x.wrapping_sub(4u32), 4u32)?; Ok(v)",
                "is used before the first i32 it points at",
            ),
        ];
        for (body, why) in cases {
            let said = signed(number("i32"), body).0.unwrap_err();
            assert!(
                said.starts_with("input `x`") && said.contains(why),
                "{body}: {said}"
            );
        }
    }

    #[test]
    fn a_void_pointer_is_bytes_only_when_each_use_is_one() {
        let bytes =
            "let v = memory.read(x.wrapping_add(n), 1u32)?; memory.write(x, 1u32, v)?; Ok(0u32)";
        let (out, ty, written) = signed(Pointee::Void, bytes);
        assert!(out.unwrap().contains("x[nasusize]"));
        assert_eq!((ty.as_deref(), written), (Some("[u8]"), true));
        let mixed =
            "let v = memory.read(x, 1u32)?; let w = memory.read(x, 4u32)?; Ok(v.wrapping_add(w))";
        let (out, ty, _) = signed(Pointee::Void, mixed);
        let said = out.unwrap_err();
        assert!(said.contains("input `x` is a void * used as"), "{said}");
        assert_eq!(ty, None);
    }

    #[test]
    fn an_input_without_a_type_says_why() {
        let body = "let v = memory.read(x.wrapping_add(4u32), 4u32)?; Ok(v)";
        let cases = [
            (
                Pointee::Value,
                "input `x` is followed, but its signature passes it by value",
            ),
            (
                Pointee::Untyped("points at a pointer, by its signature".into()),
                "input `x` points at a pointer",
            ),
        ];
        for (pointee, why) in cases {
            let said = signed(pointee, body).0.unwrap_err();
            assert!(said.contains(why), "{said}");
        }
        let b = binding(FIELDS, METHODS, &[]);
        let said = bound(&b, body).unwrap_err();
        assert!(
            said.contains("input `x` has no type from a table, a caller or a signature"),
            "{said}"
        );
    }

    #[test]
    fn a_table_type_comes_before_the_signature() {
        let b = binding(FIELDS, METHODS, &[("x", "Door")]);
        let closed = Closed::default();
        let source = "fn f<M: Memory>(memory: &mut M, x: u32, n: u32) -> Result<u32, M::Error> { memory.write(x.wrapping_add(4u32), 4u32, n)?; Ok(0u32) }";
        let functions: BTreeMap<u32, syn::ItemFn> = [(1, syn::parse_str(source).unwrap())].into();
        let tables = Tables {
            pointees: [((1, "x".into()), number("f32"))].into(),
            ..group::tables(&b, &closed, None).unwrap()
        };
        let (known, mut all) = bind(&tables, &BTreeMap::new(), &functions);
        let out = text(&all.remove(&1).unwrap().unwrap().block).replace(char::is_whitespace, "");
        assert!(out.contains("x.state=n"), "{out}");
        assert_eq!(known.inputs[&(1, "x".to_owned())], "Door");
    }
}

/// Every blocker of every function, from the last round that walked it.
pub(crate) static BLOCKERS: std::sync::Mutex<BTreeMap<u32, Vec<String>>> =
    std::sync::Mutex::new(BTreeMap::new());

fn record_blockers(id: u32, errors: &[String], memory: bool) {
    let mut all = errors.to_vec();
    if memory {
        all.push("still uses memory".into());
    }
    BLOCKERS.lock().unwrap().insert(id, all);
}

/// Rows `entry blocker`, one per blocker, for every walked function.
pub(crate) fn blocker_rows() -> String {
    let mut rows = String::new();
    for (id, all) in BLOCKERS.lock().unwrap().iter() {
        for why in all {
            rows.push_str(&format!("{id:08x}\t{}\n", why.replace(['\t', '\n'], " ")));
        }
    }
    rows
}

//! Turn exported Rust into a small tree with every name resolved. Scopes and
//! jump targets follow the language, so a plain `break` leaves the innermost
//! loop here as well.
use crate::ir::LinkedGraph;
use quote::ToTokens;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Num {
    /// A literal takes the type of whatever it meets.
    Weak,
    U8,
    U16,
    U32,
    U64,
    I8,
    I16,
    I32,
    I64,
    Usize,
    I128,
    U128,
}

impl Num {
    pub fn new(name: &str) -> Option<Self> {
        Some(match name {
            "u8" => Self::U8,
            "u16" => Self::U16,
            "u32" => Self::U32,
            "u64" => Self::U64,
            "i8" => Self::I8,
            "i16" => Self::I16,
            "i32" => Self::I32,
            "i64" => Self::I64,
            "usize" => Self::Usize,
            "i128" => Self::I128,
            "u128" => Self::U128,
            _ => return None,
        })
    }

    pub fn bits(self) -> u32 {
        match self {
            Self::U8 | Self::I8 => 8,
            Self::U16 | Self::I16 => 16,
            Self::U32 | Self::I32 => 32,
            Self::U64 | Self::I64 | Self::Usize | Self::Weak => 64,
            Self::I128 | Self::U128 => 127,
        }
    }

    pub fn signed(self) -> bool {
        matches!(
            self,
            Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::I128 | Self::Weak
        )
    }

    pub fn wrap(self, v: i128) -> i128 {
        let bits = self.bits();
        if bits == 127 {
            return v;
        }
        let v = v & ((1 << bits) - 1);
        if self.signed() && v >> (bits - 1) != 0 {
            v - (1 << bits)
        } else {
            v
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum To {
    Num(Num),
    F32,
    F64,
}

/// How a parameter is passed.
#[derive(Clone, Debug)]
pub enum Kind {
    Num(Num),
    Bool,
    Host,
    /// A closure that reads memory, for functions that do nothing else.
    Reader,
    Object(Arc<str>),
    Other,
}

#[derive(Debug)]
pub enum Pattern {
    Slot(usize),
    Wild,
    List(Vec<Pattern>),
    Literal(Box<Node>),
    /// Inclusive.
    Range(i128, i128),
    Or(Vec<Pattern>),
    Some(Box<Pattern>),
    None,
    Ok(Box<Pattern>),
    Err,
}

#[derive(Debug)]
pub enum Place {
    Slot(usize),
    Wild,
    Item(Box<Place>, Box<Node>),
    Field(Box<Place>, String),
    List(Vec<Place>),
}

#[derive(Debug)]
pub struct Body {
    /// Position in the function's list of blocks.
    pub id: usize,
    pub steps: Vec<Node>,
    /// Whether the last step is the value of the block.
    pub value: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Math {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug)]
pub enum Node {
    Number(Num, i128),
    Bool(bool),
    Text,
    Slot(usize),
    Constant(String),
    Let(Pattern, Option<Box<Node>>, Option<Body>),
    /// `let` as a condition.
    Test(Pattern, Box<Node>),
    Assign(Place, Box<Node>),
    Update(Math, Place, Box<Node>),
    Math(Math, Box<Node>, Box<Node>),
    Both(Box<Node>, Box<Node>),
    Either(Box<Node>, Box<Node>),
    Not(Box<Node>),
    Negate(Box<Node>),
    Cast(Box<Node>, To),
    If(Box<Node>, Body, Option<Box<Node>>),
    Match(Box<Node>, Vec<(Pattern, Option<Node>, Body)>),
    Loop(usize, Body),
    While(usize, Box<Node>, Body),
    For(usize, Pattern, Box<Node>, Body),
    Range(Box<Node>, Box<Node>, bool),
    Block(Option<usize>, Body),
    Break(usize, Option<Box<Node>>),
    Continue(usize),
    Return(Option<Box<Node>>),
    List(Vec<Node>),
    Repeat(Box<Node>, usize),
    Item(Box<Node>, Box<Node>),
    Field(Box<Node>, String),
    New(Arc<str>, Vec<(String, Node)>),
    /// A tuple structure used as a function.
    Maker(Arc<str>),
    /// A structure or variant of the runtime that the interpreter knows.
    Known(String, Vec<(String, Node)>),
    Try(Box<Node>),
    /// A function of the export by its guest address.
    Linked(u32, Vec<Node>),
    /// A runtime function such as `Float32::add`.
    Runtime(String, Vec<Node>),
    Static(Arc<str>, String, Vec<Node>),
    Invoke(usize, Vec<Node>),
    Method(Box<Node>, String, Option<usize>, Vec<Node>),
    Closure(Arc<Closure>),
}

#[derive(Debug)]
pub struct Closure {
    pub parameters: Vec<Pattern>,
    pub body: Node,
}

#[derive(Debug)]
pub struct Code {
    pub parameters: Vec<(usize, Kind)>,
    pub slots: usize,
    pub blocks: usize,
    pub body: Body,
}

type Built = Result<Arc<Code>, String>;

#[derive(Default)]
pub struct Program {
    entries: HashMap<u32, Built>,
    /// By type, then name.
    methods: HashMap<Arc<str>, HashMap<String, Built>>,
    pub fields: HashMap<Arc<str>, Vec<String>>,
    pub constants: HashMap<String, Result<Node, String>>,
}

/// What a file can name.
struct Scope<'a> {
    unit: &'a str,
    /// Types of other crates that the file imports, by the name it gives them.
    imported: HashMap<String, Arc<str>>,
    types: &'a HashMap<String, Arc<str>>,
    symbols: &'a HashMap<String, Option<u32>>,
}

impl Scope<'_> {
    fn ty(&self, name: &str) -> Option<Arc<str>> {
        if let Some(ty) = self.imported.get(name) {
            return Some(ty.clone());
        }
        let own = format!("{}/{name}", self.unit);
        let shared = || self.types.get(&format!("runtime/{name}"));
        self.types.get(&own).or_else(shared).cloned()
    }

    /// Paths start at `self`, `super` or a crate. The rest is the symbol.
    fn symbol(&self, segments: &[String]) -> Option<u32> {
        (0..segments.len()).find_map(|n| {
            let id = self.symbols.get(&segments[n..].join("::"))?;
            *id
        })
    }
}

/// Follow `use ::ox_crate::module::Name`. The crate lies in the directory
/// `crate`, and types are known by that and their own name.
fn imports(
    tree: &syn::UseTree,
    unit: Option<&str>,
    types: &HashMap<String, Arc<str>>,
    out: &mut HashMap<String, Arc<str>>,
) {
    let mut add = |name: &syn::Ident, from: &syn::Ident| {
        let ty = unit.and_then(|unit| types.get(&format!("{unit}/{from}")));
        out.extend(ty.map(|ty| (name.to_string(), ty.clone())));
    };
    match tree {
        syn::UseTree::Path(p) => {
            let first = p.ident.to_string();
            let unit = unit.or_else(|| first.strip_prefix("ox_"));
            imports(&p.tree, unit, types, out);
        }
        syn::UseTree::Name(n) => add(&n.ident, &n.ident),
        syn::UseTree::Rename(r) => add(&r.rename, &r.ident),
        syn::UseTree::Group(g) => g.items.iter().for_each(|t| imports(t, unit, types, out)),
        syn::UseTree::Glob(_) => {}
    }
}

fn sources(dir: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for entry in std::fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            sources(&path, out)?;
        } else if path.extension().is_some_and(|e| e == "rs") {
            out.push(path);
        }
    }
    Ok(())
}

/// Do the work of each item on every core and keep the order.
fn spread<T: Sync, R: Send>(items: &[T], work: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let workers = std::thread::available_parallelism().map_or(1, usize::from);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut done: Vec<(usize, R)> = std::thread::scope(|scope| {
        let run = || {
            let mut part = Vec::new();
            loop {
                let n = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some(item) = items.get(n) else {
                    return part;
                };
                part.push((n, work(item)));
            }
        };
        let running: Vec<_> = (0..workers)
            .map(|_| {
                std::thread::Builder::new()
                    .stack_size(256 << 20)
                    .spawn_scoped(scope, run)
                    .expect("reader")
            })
            .collect();
        running
            .into_iter()
            .flat_map(|t| t.join().expect("reader"))
            .collect()
    });
    done.sort_by_key(|(n, _)| *n);
    done.into_iter().map(|(_, r)| r).collect()
}

struct File {
    path: String,
    unit: String,
    text: String,
}

/// Types that this interpreter computes with directly.
const NATIVE: [&str; 3] = ["Extended", "Float32", "DivideError"];

impl Program {
    pub fn load(dir: &Path, graph: &LinkedGraph) -> Result<Self, String> {
        let error = |e: std::io::Error| format!("{}: {e}", dir.display());
        let index = std::fs::read_to_string(dir.join("index.tsv")).map_err(error)?;
        let mut names = HashMap::<(&str, &str), u32>::new();
        for row in index.lines().skip(1) {
            let row: Vec<_> = row.split('\t').collect();
            let [entry, symbol, _, file, ..] = row.as_slice() else {
                return Err("malformed index.tsv".into());
            };
            let entry = u32::from_str_radix(entry, 16).map_err(|e| e.to_string())?;
            let name = symbol.rsplit("::").next().unwrap_or(symbol);
            names.insert((file, name), entry);
        }
        let mut symbols = HashMap::new();
        for (&id, f) in &graph.functions {
            let clash = |old: &mut Option<u32>| *old = None;
            symbols
                .entry(f.symbol.clone())
                .and_modify(clash)
                .or_insert(Some(id));
        }
        let mut paths = Vec::new();
        sources(&dir.join("crates"), &mut paths).map_err(error)?;
        paths.sort();
        let files = spread(&paths, |path| {
            let text = std::fs::read_to_string(path).map_err(error)?;
            let path = path.strip_prefix(dir).unwrap().to_string_lossy();
            let unit = path.split('/').nth(1).unwrap_or_default().to_owned();
            Ok(File {
                path: path.into_owned(),
                unit,
                text,
            })
        });
        let files: Vec<File> = files.into_iter().collect::<Result<_, String>>()?;
        let files: Vec<File> = files
            .into_iter()
            .filter(|f| !f.path.contains("/src/stubs/") && !f.path.contains("/tests/"))
            .collect();
        let mut types = HashMap::new();
        for file in &files {
            // A comment can say `struct` too.
            let code = file
                .text
                .lines()
                .filter(|l| !l.trim_start().starts_with("//"));
            for name in code.filter_map(|l| Some(l.split_once("struct ")?.1)) {
                let end = name
                    .find(|c: char| !c.is_alphanumeric() && c != '_')
                    .unwrap_or(name.len());
                let key = format!("{}/{}", file.unit, &name[..end]);
                types.insert(key.clone(), Arc::from(key));
            }
        }
        let parts = spread(&files, |file| {
            let scope = Scope {
                unit: &file.unit,
                imported: HashMap::new(),
                types: &types,
                symbols: &symbols,
            };
            read(file, scope, &names)
        });
        let mut program = Self::default();
        for part in parts {
            let part = part?;
            program.entries.extend(part.entries);
            program.constants.extend(part.constants);
            program.fields.extend(part.fields);
            for (ty, methods) in part.methods {
                let known = program.methods.entry(ty).or_default();
                for (name, code) in methods {
                    known
                        .entry(name.clone())
                        .and_modify(|old| *old = Err(format!("two methods named {name}")))
                        .or_insert(code);
                }
            }
        }
        Ok(program)
    }

    pub fn entry(&self, id: u32) -> Result<&Code, String> {
        match self.entries.get(&id) {
            Some(Ok(code)) => Ok(code),
            Some(Err(why)) => Err(why.clone()),
            None => Err("no function in the export".into()),
        }
    }

    pub fn method(&self, ty: &str, name: &str) -> Result<&Code, String> {
        match self.methods.get(ty).and_then(|m| m.get(name)) {
            Some(Ok(code)) => Ok(code),
            Some(Err(why)) => Err(format!("{ty}::{name}: {why}")),
            None => Err(format!("no method {ty}::{name}")),
        }
    }
}

fn read(
    file: &File,
    mut scope: Scope<'_>,
    names: &HashMap<(&str, &str), u32>,
) -> Result<Program, String> {
    let ast = syn::parse_file(&file.text).map_err(|e| format!("{}: {e}", file.path))?;
    for item in &ast.items {
        // Paths within the crate need no import here: its types share one space.
        if let syn::Item::Use(u) = item
            && u.leading_colon.is_some()
        {
            imports(&u.tree, None, scope.types, &mut scope.imported);
        }
    }
    let scope = &scope;
    let mut program = Program::default();
    let mut work: Vec<_> = ast.items.into_iter().collect();
    while let Some(item) = work.pop() {
        match item {
            syn::Item::Mod(m) => work.extend(m.content.into_iter().flat_map(|c| c.1)),
            syn::Item::Fn(f) => {
                let name = f.sig.ident.to_string();
                if let Some(&id) = names.get(&(file.path.as_str(), name.as_str())) {
                    program
                        .entries
                        .insert(id, build(&f.sig, &f.block, None, scope));
                }
            }
            syn::Item::Struct(s) => {
                let Some(ty) = scope.ty(&s.ident.to_string()) else {
                    continue;
                };
                let fields = s.fields.iter().enumerate();
                let fields = fields.map(|(n, f)| {
                    (f.ident.as_ref()).map_or_else(|| n.to_string(), ToString::to_string)
                });
                program.fields.insert(ty, fields.collect());
            }
            syn::Item::Const(c) if file.unit == "runtime" => {
                let mut maker = Maker::new(scope, None);
                let value = maker.node(&c.expr);
                program.constants.insert(c.ident.to_string(), value);
            }
            syn::Item::Impl(i) if i.trait_.is_none() => {
                let Some(name) = type_name(&i.self_ty) else {
                    continue;
                };
                if NATIVE.contains(&name.as_str()) {
                    continue;
                }
                let Some(ty) = scope.ty(&name) else { continue };
                for item in &i.items {
                    if let syn::ImplItem::Fn(f) = item {
                        let name = f.sig.ident.to_string();
                        let code = build(&f.sig, &f.block, Some(&ty), scope);
                        if let Some(&id) = names.get(&(file.path.as_str(), name.as_str())) {
                            program.entries.insert(id, code.clone());
                        }
                        let methods = program.methods.entry(ty.clone()).or_default();
                        methods.insert(name, code);
                    }
                }
            }
            _ => {}
        }
    }
    Ok(program)
}

fn type_name(ty: &syn::Type) -> Option<String> {
    match ty {
        syn::Type::Path(p) => Some(p.path.segments.last()?.ident.to_string()),
        syn::Type::Paren(p) => type_name(&p.elem),
        syn::Type::Group(p) => type_name(&p.elem),
        _ => None,
    }
}

fn build(
    sig: &syn::Signature,
    block: &syn::Block,
    own: Option<&Arc<str>>,
    scope: &Scope<'_>,
) -> Built {
    let mut maker = Maker::new(scope, own.cloned());
    // Generic parameters bounded by a trait stand for memory or a closure.
    let mut hosts = Vec::new();
    for p in sig.generics.type_params() {
        let bounds = p.bounds.iter().any(|b| match b {
            syn::TypeParamBound::Trait(t) => {
                let name = t.path.segments.last().map(|s| s.ident.to_string());
                name.is_some_and(|n| {
                    ["Memory", "Host", "WordHost", "WideMemory", "Machine"].contains(&n.as_str())
                })
            }
            _ => false,
        });
        if bounds {
            hosts.push(p.ident.to_string());
        }
    }
    let mut parameters = Vec::new();
    for input in &sig.inputs {
        match input {
            syn::FnArg::Receiver(_) => {
                let slot = maker.declare("self");
                let kind = own.map_or(Kind::Other, |ty| Kind::Object(ty.clone()));
                parameters.push((slot, kind));
            }
            syn::FnArg::Typed(p) => {
                let name = match &*p.pat {
                    syn::Pat::Ident(i) => i.ident.to_string(),
                    syn::Pat::Wild(_) => "_".into(),
                    _ => return Err("parameter pattern".into()),
                };
                let kind = maker.kind(&p.ty, &hosts);
                parameters.push((maker.declare(&name), kind));
            }
        }
    }
    let body = maker.body(block)?;
    Ok(Arc::new(Code {
        parameters,
        slots: maker.slots,
        blocks: maker.blocks,
        body,
    }))
}

type Made<T> = Result<T, String>;

struct Maker<'a> {
    scope: &'a Scope<'a>,
    own: Option<Arc<str>>,
    names: Vec<(String, usize)>,
    slots: usize,
    blocks: usize,
    labels: usize,
    /// Loops and labelled blocks from the outside in.
    open: Vec<(Option<String>, usize, bool)>,
}

impl<'a> Maker<'a> {
    fn new(scope: &'a Scope<'a>, own: Option<Arc<str>>) -> Self {
        Self {
            scope,
            own,
            names: Vec::new(),
            slots: 0,
            blocks: 0,
            labels: 0,
            open: Vec::new(),
        }
    }

    fn declare(&mut self, name: &str) -> usize {
        self.slots += 1;
        self.names.push((name.to_owned(), self.slots - 1));
        self.slots - 1
    }

    fn find(&self, name: &str) -> Option<usize> {
        let found = self.names.iter().rev().find(|(n, _)| n == name);
        found.map(|(_, slot)| *slot)
    }

    fn kind(&self, ty: &syn::Type, hosts: &[String]) -> Kind {
        match ty {
            syn::Type::Reference(r) => self.kind(&r.elem, hosts),
            syn::Type::Paren(p) => self.kind(&p.elem, hosts),
            syn::Type::ImplTrait(t) => {
                let closure = t.bounds.iter().any(|b| match b {
                    syn::TypeParamBound::Trait(t) => t
                        .path
                        .segments
                        .last()
                        .is_some_and(|s| s.ident.to_string().starts_with("Fn")),
                    _ => false,
                });
                if closure { Kind::Reader } else { Kind::Host }
            }
            syn::Type::Path(_) => {
                let name = type_name(ty).unwrap_or_default();
                if let Some(num) = Num::new(&name) {
                    Kind::Num(num)
                } else if name == "bool" {
                    Kind::Bool
                } else if hosts.contains(&name) {
                    Kind::Host
                } else if name == "Self"
                    && let Some(own) = &self.own
                {
                    Kind::Object(own.clone())
                } else if let Some(ty) = (!NATIVE.contains(&name.as_str()))
                    .then(|| self.scope.ty(&name))
                    .flatten()
                {
                    Kind::Object(ty)
                } else {
                    Kind::Other
                }
            }
            _ => Kind::Other,
        }
    }

    fn body(&mut self, block: &syn::Block) -> Made<Body> {
        let id = self.blocks;
        self.blocks += 1;
        let known = self.names.len();
        let mut steps = Vec::new();
        let mut value = false;
        for stmt in &block.stmts {
            value = false;
            match stmt {
                syn::Stmt::Local(l) => steps.push(self.local(l)?),
                syn::Stmt::Expr(e, end) => {
                    steps.push(self.node(e)?);
                    value = end.is_none();
                }
                syn::Stmt::Item(syn::Item::Use(_)) => {}
                _ => return Err("item or macro in a body".into()),
            }
        }
        self.names.truncate(known);
        Ok(Body { id, steps, value })
    }

    /// One expression with a block of its own, such as a match arm.
    fn arm(&mut self, e: &syn::Expr) -> Made<Body> {
        if let syn::Expr::Block(b) = e
            && b.label.is_none()
        {
            return self.body(&b.block);
        }
        let id = self.blocks;
        self.blocks += 1;
        Ok(Body {
            id,
            steps: vec![self.node(e)?],
            value: true,
        })
    }

    fn local(&mut self, l: &syn::Local) -> Made<Node> {
        let (pat, mut length) = match &l.pat {
            syn::Pat::Type(t) => {
                let length = match &*t.ty {
                    syn::Type::Array(a) => Some(size(&a.len)?),
                    _ => None,
                };
                (&*t.pat, length)
            }
            pat => (pat, None),
        };
        if let syn::Pat::Slice(s) = pat {
            length = Some(s.elems.len());
        }
        let Some(init) = &l.init else {
            return Ok(Node::Let(self.pattern(pat)?, None, None));
        };
        let value = self.sized(&init.expr, length)?;
        let other = match &init.diverge {
            Some((_, e)) => Some(self.arm(e)?),
            None => None,
        };
        Ok(Node::Let(self.pattern(pat)?, Some(Box::new(value)), other))
    }

    fn pattern(&mut self, p: &syn::Pat) -> Made<Pattern> {
        Ok(match p {
            syn::Pat::Ident(i) if i.subpat.is_none() => {
                let name = i.ident.to_string();
                if name == "None" {
                    return Ok(Pattern::None);
                }
                if name.starts_with(char::is_uppercase) {
                    return Err(format!("pattern {name}"));
                }
                Pattern::Slot(self.declare(&name))
            }
            syn::Pat::Wild(_) => Pattern::Wild,
            syn::Pat::Paren(p) => self.pattern(&p.pat)?,
            syn::Pat::Type(p) => self.pattern(&p.pat)?,
            syn::Pat::Reference(p) => self.pattern(&p.pat)?,
            syn::Pat::Tuple(t) => Pattern::List(self.patterns(&t.elems)?),
            syn::Pat::Slice(t) => Pattern::List(self.patterns(&t.elems)?),
            syn::Pat::Lit(l) => Pattern::Literal(Box::new(literal(&l.lit)?)),
            syn::Pat::Or(o) => {
                let slots = self.slots;
                let found = self.patterns(&o.cases)?;
                if self.slots != slots {
                    return Err("names in alternatives".into());
                }
                Pattern::Or(found)
            }
            syn::Pat::Range(r) => {
                let mut end = |e: &Option<Box<syn::Expr>>, open| match e {
                    Some(e) => self.constant(e),
                    None => Ok(open),
                };
                let low = end(&r.start, i128::MIN)?;
                let high = end(&r.end, i128::MAX)?;
                let closed = matches!(r.limits, syn::RangeLimits::Closed(_));
                Pattern::Range(low, high - i128::from(!closed && r.end.is_some()))
            }
            syn::Pat::Path(p) => match p.path.segments.last() {
                Some(s) if s.ident == "None" => Pattern::None,
                _ => Pattern::Literal(Box::new(self.path(&p.path)?)),
            },
            syn::Pat::TupleStruct(t) => {
                let name = t.path.segments.last().unwrap().ident.to_string();
                let inner = match t.elems.first() {
                    Some(p) if t.elems.len() == 1 => self.pattern(p)?,
                    _ => return Err(format!("pattern {name}")),
                };
                match name.as_str() {
                    "Some" => Pattern::Some(Box::new(inner)),
                    "Ok" => Pattern::Ok(Box::new(inner)),
                    "Err" => Pattern::Err,
                    _ => return Err(format!("pattern {name}")),
                }
            }
            p => return Err(format!("pattern {}", shown(p))),
        })
    }

    fn patterns<'p>(&mut self, list: impl IntoIterator<Item = &'p syn::Pat>) -> Made<Vec<Pattern>> {
        list.into_iter().map(|p| self.pattern(p)).collect()
    }

    fn constant(&mut self, e: &syn::Expr) -> Made<i128> {
        match self.node(e)? {
            Node::Number(_, n) => Ok(n),
            Node::Negate(n) => match *n {
                Node::Number(_, n) => Ok(-n),
                _ => Err("constant".into()),
            },
            Node::Constant(name) => limit(&name).ok_or_else(|| format!("constant {name}")),
            _ => Err("constant".into()),
        }
    }

    fn place(&mut self, e: &syn::Expr) -> Made<Place> {
        Ok(match e {
            syn::Expr::Infer(_) => Place::Wild,
            syn::Expr::Paren(p) => self.place(&p.expr)?,
            syn::Expr::Path(p) => {
                let name = p.path.get_ident().map(ToString::to_string);
                let name = name.ok_or("assigned path")?;
                if name == "_" {
                    return Ok(Place::Wild);
                }
                Place::Slot(self.find(&name).ok_or(format!("no variable {name}"))?)
            }
            syn::Expr::Index(i) => {
                let index = self.node(&i.index)?;
                Place::Item(Box::new(self.place(&i.expr)?), Box::new(index))
            }
            syn::Expr::Field(f) => Place::Field(Box::new(self.place(&f.base)?), member(&f.member)),
            syn::Expr::Tuple(t) => {
                let list: Made<_> = t.elems.iter().map(|e| self.place(e)).collect();
                Place::List(list?)
            }
            syn::Expr::Array(t) => {
                let list: Made<_> = t.elems.iter().map(|e| self.place(e)).collect();
                Place::List(list?)
            }
            syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => self.place(&u.expr)?,
            _ => return Err("assigned expression".into()),
        })
    }

    fn list<'e>(&mut self, list: impl IntoIterator<Item = &'e syn::Expr>) -> Made<Vec<Node>> {
        list.into_iter().map(|e| self.node(e)).collect()
    }

    fn boxed(&mut self, e: &syn::Expr) -> Made<Box<Node>> {
        self.node(e).map(Box::new)
    }

    /// An array read takes its length from the pattern around it.
    fn sized(&mut self, e: &syn::Expr, length: Option<usize>) -> Made<Node> {
        match e {
            syn::Expr::Try(t) => Ok(Node::Try(Box::new(self.sized(&t.expr, length)?))),
            syn::Expr::Paren(p) => self.sized(&p.expr, length),
            syn::Expr::MethodCall(m) => {
                let mut given = None;
                if let Some(t) = &m.turbofish
                    && let Some(syn::GenericArgument::Const(n)) = t.args.first()
                {
                    given = Some(size(n)?);
                }
                let receiver = self.boxed(&m.receiver)?;
                let arguments = self.list(&m.args)?;
                Ok(Node::Method(
                    receiver,
                    m.method.to_string(),
                    given.or(length),
                    arguments,
                ))
            }
            e => self.node(e),
        }
    }

    fn enter<T>(
        &mut self,
        label: &Option<syn::Label>,
        looped: bool,
        inside: impl FnOnce(&mut Self) -> Made<T>,
    ) -> Made<(usize, T)> {
        self.labels += 1;
        let id = self.labels;
        let name = label.as_ref().map(|l| l.name.ident.to_string());
        self.open.push((name, id, looped));
        let made = inside(self);
        self.open.pop();
        Ok((id, made?))
    }

    fn target(&self, label: &Option<syn::Lifetime>, again: bool) -> Made<usize> {
        match label {
            Some(l) => {
                let found = self.open.iter().rev();
                let mut found = found.filter(|(n, ..)| n.as_deref() == Some(&l.ident.to_string()));
                match found.next() {
                    Some((_, id, looped)) if *looped || !again => Ok(*id),
                    _ => Err(format!("no label {l}")),
                }
            }
            None => match self.open.last() {
                Some((_, id, true)) => Ok(*id),
                Some(_) => Err("a plain jump in a labelled block".into()),
                None => Err("a jump outside a loop".into()),
            },
        }
    }

    fn path(&mut self, path: &syn::Path) -> Made<Node> {
        let names: Vec<_> = path.segments.iter().map(|s| s.ident.to_string()).collect();
        if let [name] = names.as_slice()
            && let Some(slot) = self.find(name)
        {
            return Ok(Node::Slot(slot));
        }
        let name = match names.as_slice() {
            [.., ty, name] if ty.starts_with(char::is_uppercase) || Num::new(ty).is_some() => {
                format!("{ty}::{name}")
            }
            [.., name] => name.clone(),
            [] => return Err("empty path".into()),
        };
        if let Some(n) = limit(&name) {
            return Ok(Node::Number(
                Num::new(name.split("::").next().unwrap()).unwrap(),
                n,
            ));
        }
        if let Some(ty) = self.scope.ty(&name) {
            return Ok(Node::Maker(ty));
        }
        if name.starts_with(char::is_uppercase) {
            Ok(Node::Constant(name))
        } else {
            Err(format!("no variable {name}"))
        }
    }

    fn call(&mut self, c: &syn::ExprCall) -> Made<Node> {
        let syn::Expr::Path(p) = strip(&c.func) else {
            return Err("computed callee".into());
        };
        let names: Vec<_> = (p.path.segments.iter())
            .map(|s| s.ident.to_string())
            .collect();
        let arguments = self.list(&c.args)?;
        if let [name] = names.as_slice()
            && let Some(slot) = self.find(name)
        {
            return Ok(Node::Invoke(slot, arguments));
        }
        let last = names.last().unwrap();
        if ["Some", "Ok", "Err"].contains(&last.as_str())
            && (names.len() == 1 || names[names.len() - 2] == "Option")
        {
            return Ok(Node::Runtime(last.clone(), arguments));
        }
        if names.len() > 1 {
            let owner = &names[names.len() - 2];
            let known = NATIVE.contains(&owner.as_str())
                || Num::new(owner).is_some()
                || ["f32", "f64", "bool"].contains(&owner.as_str());
            if known {
                return Ok(Node::Runtime(format!("{owner}::{last}"), arguments));
            }
        }
        if let Some(id) = self.scope.symbol(&names) {
            return Ok(Node::Linked(id, arguments));
        }
        let own = |name: &str| match &self.own {
            Some(own) if name == "Self" => Some(own.clone()),
            _ => self.scope.ty(name),
        };
        if last.starts_with(char::is_uppercase)
            && let Some(ty) = own(last)
        {
            let fields = arguments.into_iter().enumerate();
            let fields = fields.map(|(n, a)| (n.to_string(), a)).collect();
            return Ok(Node::New(ty, fields));
        }
        if names.len() > 1
            && let Some(ty) = own(&names[names.len() - 2])
        {
            return Ok(Node::Static(ty, last.clone(), arguments));
        }
        Err(format!("call to {}", names.join("::")))
    }

    fn node(&mut self, e: &syn::Expr) -> Made<Node> {
        use syn::Expr as E;
        Ok(match e {
            E::Lit(l) => literal(&l.lit)?,
            E::Paren(p) => self.node(&p.expr)?,
            E::Group(p) => self.node(&p.expr)?,
            E::Reference(r) => self.node(&r.expr)?,
            E::Path(p) => self.path(&p.path)?,
            E::MethodCall(_) => self.sized(e, None)?,
            E::Call(c) => self.call(c)?,
            E::Try(t) => Node::Try(self.boxed(&t.expr)?),
            E::Cast(c) => {
                let value = self.boxed(&c.expr)?;
                let name = type_name(&c.ty).unwrap_or_default();
                let to = match (Num::new(&name), name.as_str()) {
                    (Some(num), _) => To::Num(num),
                    (_, "f32") => To::F32,
                    (_, "f64") => To::F64,
                    _ => return Err(format!("cast to {name}")),
                };
                Node::Cast(value, to)
            }
            E::Unary(u) => {
                let value = self.boxed(&u.expr)?;
                match u.op {
                    syn::UnOp::Not(_) => Node::Not(value),
                    syn::UnOp::Neg(_) => Node::Negate(value),
                    syn::UnOp::Deref(_) => *value,
                    _ => return Err("unary operator".into()),
                }
            }
            E::Binary(b) => {
                let (math, update) = match operator(&b.op) {
                    Ok(found) => found,
                    Err(both) => {
                        let (a, b) = (self.boxed(&b.left)?, self.boxed(&b.right)?);
                        return Ok(if both {
                            Node::Both(a, b)
                        } else {
                            Node::Either(a, b)
                        });
                    }
                };
                if update {
                    let value = self.boxed(&b.right)?;
                    Node::Update(math, self.place(&b.left)?, value)
                } else {
                    Node::Math(math, self.boxed(&b.left)?, self.boxed(&b.right)?)
                }
            }
            E::Assign(a) => {
                let length = match &*a.left {
                    E::Array(l) => Some(l.elems.len()),
                    _ => None,
                };
                let value = self.sized(&a.right, length)?;
                Node::Assign(self.place(&a.left)?, Box::new(value))
            }
            E::Let(l) => {
                let value = self.boxed(&l.expr)?;
                Node::Test(self.pattern(&l.pat)?, value)
            }
            E::If(i) => {
                // Names bound by the condition reach the first block only.
                let known = self.names.len();
                let condition = self.boxed(&i.cond)?;
                let yes = self.body(&i.then_branch)?;
                self.names.truncate(known);
                let no = match &i.else_branch {
                    Some((_, e)) => Some(self.boxed(e)?),
                    None => None,
                };
                Node::If(condition, yes, no)
            }
            E::Match(m) => {
                let value = self.boxed(&m.expr)?;
                let mut arms = Vec::new();
                for arm in &m.arms {
                    let known = self.names.len();
                    let (pat, guard) = self.guarded(arm)?;
                    let body = self.arm(&arm.body)?;
                    self.names.truncate(known);
                    arms.push((pat, guard, body));
                }
                Node::Match(value, arms)
            }
            E::Loop(l) => {
                let (id, body) = self.enter(&l.label, true, |m| m.body(&l.body))?;
                Node::Loop(id, body)
            }
            E::While(l) => {
                let known = self.names.len();
                let (id, (test, body)) = self.enter(&l.label, true, |m| {
                    let test = m.boxed(&l.cond)?;
                    Ok((test, m.body(&l.body)?))
                })?;
                self.names.truncate(known);
                Node::While(id, test, body)
            }
            E::ForLoop(l) => {
                let range = self.boxed(&l.expr)?;
                let known = self.names.len();
                let (id, (pat, body)) = self.enter(&l.label, true, |m| {
                    let pat = m.pattern(&l.pat)?;
                    Ok((pat, m.body(&l.body)?))
                })?;
                self.names.truncate(known);
                Node::For(id, pat, range, body)
            }
            E::Range(r) => {
                let (Some(a), Some(b)) = (&r.start, &r.end) else {
                    return Err("open range".into());
                };
                let closed = matches!(r.limits, syn::RangeLimits::Closed(_));
                Node::Range(self.boxed(a)?, self.boxed(b)?, closed)
            }
            E::Block(b) if b.label.is_some() => {
                let (id, body) = self.enter(&b.label, false, |m| m.body(&b.block))?;
                Node::Block(Some(id), body)
            }
            E::Block(b) => Node::Block(None, self.body(&b.block)?),
            E::Break(b) => {
                let value = match &b.expr {
                    Some(e) => Some(self.boxed(e)?),
                    None => None,
                };
                Node::Break(self.target(&b.label, false)?, value)
            }
            E::Continue(c) => Node::Continue(self.target(&c.label, true)?),
            E::Return(r) => Node::Return(match &r.expr {
                Some(e) => Some(self.boxed(e)?),
                None => None,
            }),
            E::Tuple(t) => Node::List(self.list(&t.elems)?),
            E::Array(t) => Node::List(self.list(&t.elems)?),
            E::Repeat(r) => Node::Repeat(self.boxed(&r.expr)?, size(&r.len)?),
            E::Index(i) => Node::Item(self.boxed(&i.expr)?, self.boxed(&i.index)?),
            E::Field(f) => Node::Field(self.boxed(&f.base)?, member(&f.member)),
            E::Struct(s) => {
                if s.rest.is_some() {
                    return Err("struct update".into());
                }
                let mut fields = Vec::new();
                for f in &s.fields {
                    fields.push((member(&f.member), self.node(&f.expr)?));
                }
                let name = s.path.segments.last().unwrap().ident.to_string();
                match self.scope.ty(&name) {
                    _ if name == "Self" => {
                        Node::New(self.own.clone().ok_or("Self outside a type")?, fields)
                    }
                    Some(ty) if name != "FrameError" && name != "TargetError" => {
                        Node::New(ty, fields)
                    }
                    _ => Node::Known(name, fields),
                }
            }
            E::Closure(c) => {
                let known = self.names.len();
                let open = std::mem::take(&mut self.open);
                let parameters = self.patterns(&c.inputs)?;
                let body = self.node(&c.body)?;
                self.open = open;
                self.names.truncate(known);
                Node::Closure(Arc::new(Closure { parameters, body }))
            }
            e => {
                return Err(format!("expression {}", shown(e)));
            }
        })
    }

    fn guarded(&mut self, arm: &syn::Arm) -> Made<(Pattern, Option<Node>)> {
        match &arm.pat {
            syn::Pat::Guard(g) => {
                let pat = self.pattern(&g.pat)?;
                Ok((pat, Some(self.node(&g.guard)?)))
            }
            pat => Ok((self.pattern(pat)?, None)),
        }
    }
}

fn shown(code: &impl ToTokens) -> String {
    let text = code.to_token_stream().to_string();
    text.chars().take(60).collect()
}

fn strip(e: &syn::Expr) -> &syn::Expr {
    match e {
        syn::Expr::Paren(p) => strip(&p.expr),
        syn::Expr::Group(p) => strip(&p.expr),
        e => e,
    }
}

fn member(m: &syn::Member) -> String {
    match m {
        syn::Member::Named(n) => n.to_string(),
        syn::Member::Unnamed(n) => n.index.to_string(),
    }
}

fn size(e: &syn::Expr) -> Made<usize> {
    match strip(e) {
        syn::Expr::Lit(l) => match &l.lit {
            syn::Lit::Int(n) => n.base10_parse().map_err(|e| e.to_string()),
            _ => Err("array length".into()),
        },
        _ => Err("array length".into()),
    }
}

fn limit(name: &str) -> Option<i128> {
    let (ty, end) = name.split_once("::")?;
    let num = Num::new(ty)?;
    let bits = num.bits() - u32::from(num.signed());
    match end {
        "MAX" => Some((1 << bits) - 1),
        "MIN" if num.signed() => Some(-(1 << bits)),
        "MIN" => Some(0),
        "BITS" => Some(num.bits().into()),
        _ => None,
    }
}

fn literal(l: &syn::Lit) -> Made<Node> {
    Ok(match l {
        syn::Lit::Int(n) => {
            let num = match n.suffix() {
                "" => Num::Weak,
                s => Num::new(s).ok_or(format!("literal {n}"))?,
            };
            Node::Number(num, n.base10_parse().map_err(|e| e.to_string())?)
        }
        syn::Lit::Bool(b) => Node::Bool(b.value),
        syn::Lit::Str(_) => Node::Text,
        _ => return Err("literal".into()),
    })
}

/// The operation and whether it assigns. Short circuits come back as errors.
fn operator(op: &syn::BinOp) -> Result<(Math, bool), bool> {
    use syn::BinOp as B;
    Ok(match op {
        B::Add(_) => (Math::Add, false),
        B::Sub(_) => (Math::Sub, false),
        B::Mul(_) => (Math::Mul, false),
        B::Div(_) => (Math::Div, false),
        B::Rem(_) => (Math::Rem, false),
        B::BitAnd(_) => (Math::And, false),
        B::BitOr(_) => (Math::Or, false),
        B::BitXor(_) => (Math::Xor, false),
        B::Shl(_) => (Math::Shl, false),
        B::Shr(_) => (Math::Shr, false),
        B::Eq(_) => (Math::Eq, false),
        B::Ne(_) => (Math::Ne, false),
        B::Lt(_) => (Math::Lt, false),
        B::Le(_) => (Math::Le, false),
        B::Gt(_) => (Math::Gt, false),
        B::Ge(_) => (Math::Ge, false),
        B::AddAssign(_) => (Math::Add, true),
        B::SubAssign(_) => (Math::Sub, true),
        B::MulAssign(_) => (Math::Mul, true),
        B::DivAssign(_) => (Math::Div, true),
        B::RemAssign(_) => (Math::Rem, true),
        B::BitAndAssign(_) => (Math::And, true),
        B::BitOrAssign(_) => (Math::Or, true),
        B::BitXorAssign(_) => (Math::Xor, true),
        B::ShlAssign(_) => (Math::Shl, true),
        B::ShrAssign(_) => (Math::Shr, true),
        B::And(_) => return Err(true),
        _ => return Err(false),
    })
}

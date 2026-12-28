//! Names for the variables and inputs of a bound group. A word is called
//! after the field it comes from or goes to, or after what a callee calls it.
//! Then a value used once, right where nothing changes it, needs no name.
use super::flow::text;
use super::surface::{bare, ident, number, path_name};
use super::words::Typed;
use std::collections::{BTreeMap, BTreeSet};
use syn::visit::Visit;
use syn::visit_mut::{self, VisitMut};
use syn::{BinOp, Block, Expr, Member, Pat, Stmt, Type};

/// The last named field of a place, including globals written as constants.
fn field(e: &Expr) -> Option<String> {
    let name = match bare(e) {
        Expr::Field(f) => match &f.member {
            Member::Named(name) => name.to_string(),
            Member::Unnamed(_) => return None,
        },
        Expr::Path(p) => {
            let name = p.path.segments.last()?.ident.to_string();
            if !name.starts_with(|c: char| c.is_ascii_uppercase())
                || !name.bytes().all(|c| !c.is_ascii_lowercase())
                || number(e).is_some()
            {
                return None;
            }
            crate::signatures::snake(&name)
        }
        Expr::Index(i) => return Some(element(&field(&i.expr)?)),
        Expr::Reference(r) => return field(&r.expr),
        Expr::Cast(c) => return field(&c.expr),
        Expr::MethodCall(m) if m.method == "count" && m.args.is_empty() => {
            return Some(format!("{}_count", counted(&m.receiver)?));
        }
        Expr::MethodCall(m)
            if m.args.is_empty()
                && !matches!(
                    m.method.to_string().as_str(),
                    "to_bits" | "len" | "iter" | "iter_mut"
                ) =>
        {
            m.method.to_string()
        }
        Expr::MethodCall(m) if m.method == "expect" => return field(&m.receiver),
        Expr::If(i) => {
            let end = |b: &Block| match b.stmts.last() {
                Some(Stmt::Expr(e, None)) => field(e),
                _ => None,
            };
            return end(&i.then_branch).or_else(|| field(&i.else_branch.as_ref()?.1));
        }
        Expr::Block(b) => {
            return match b.block.stmts.last() {
                Some(Stmt::Expr(e, None)) => field(e),
                _ => None,
            };
        }
        _ => return None,
    };
    field_name(&name)
}

fn field_name(name: &str) -> Option<String> {
    let name = name.strip_prefix("r#").unwrap_or(name);
    (super::unnamed::index(name).is_none() && !crate::owners::generated(name))
        .then(|| name.to_owned())
}

fn element(name: &str) -> String {
    name.strip_suffix('s')
        .filter(|stem| {
            !stem.is_empty()
                && ![
                    "ss", "us", "is", "ies", "ves", "ches", "shes", "sses", "xes", "zzes", "oes",
                ]
                .iter()
                .any(|&end| name.ends_with(end))
        })
        .unwrap_or(name)
        .to_owned()
}

/// A value carried through casts or a primitive conversion.
fn source(e: &Expr) -> &Expr {
    match bare(e) {
        Expr::Cast(c) => source(&c.expr),
        Expr::Reference(r) => source(&r.expr),
        Expr::Try(t) => source(&t.expr),
        Expr::Call(c) if c.args.len() == 1 => {
            if let Expr::Path(p) = bare(&c.func)
                && p.path.segments.len() == 2
                && primitive(&p.path.segments[0].ident.to_string())
                && matches!(
                    p.path.segments[1].ident.to_string().as_str(),
                    "from" | "from_bits"
                )
            {
                return source(&c.args[0]);
            }
            bare(e)
        }
        Expr::MethodCall(m) if m.method == "to_bits" && m.args.is_empty() => source(&m.receiver),
        e => e,
    }
}

fn primitive(ty: &str) -> bool {
    matches!(
        ty,
        "bool"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "f32"
            | "f64"
    )
}

fn type_name(ty: &str) -> Option<String> {
    if primitive(ty) {
        return None;
    }
    let ty = syn::parse_str::<Type>(ty).ok()?;
    let ty = match &ty {
        Type::Reference(r) => &*r.elem,
        ty => ty,
    };
    let Type::Path(p) = ty else { return None };
    let last = p.path.segments.last()?;
    let name = last.ident.to_string();
    (name.starts_with(|c: char| c.is_ascii_uppercase())
        && matches!(last.arguments, syn::PathArguments::None))
    .then(|| crate::signatures::snake(&name))
}

/// The number before or after another one.
fn neighbour(e: &Expr) -> Option<String> {
    let Expr::MethodCall(m) = bare(e) else {
        return None;
    };
    if m.args.len() != 1 || number(&m.args[0]) != Some(1) {
        return None;
    }
    match m.method.to_string().as_str() {
        "wrapping_sub" => Some("last".into()),
        "wrapping_add" => Some("next".into()),
        _ => None,
    }
}

/// Names the lifter makes up.
pub(super) fn made_up(name: &str) -> bool {
    let stem = name.split('_').next().unwrap_or(name);
    let xmm = stem
        .strip_prefix("xmm")
        .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()));
    (xmm || [
        "word",
        "value",
        "halfword",
        "byte",
        "selected",
        "result",
        "condition",
        "flag",
        "arg",
        "argument",
        "eax",
        "ecx",
        "edx",
        "ebx",
        "esi",
        "edi",
        "ebp",
        "esp",
        "stack",
        "state",
        "local",
        "unused",
        "index",
    ]
    .contains(&stem))
        && name[stem.len()..].split('_').all(|p| {
            p.trim_start_matches('v')
                .bytes()
                .all(|b| b.is_ascii_digit())
        })
}

struct Find<'a> {
    symbols: &'a BTreeMap<String, u32>,
    /// What a function returns: type name for an index or object.
    answers: &'a BTreeMap<u32, String>,
    called: &'a BTreeMap<u32, String>,
    methods: &'a BTreeMap<(u32, String), Vec<Option<String>>>,
    copies: BTreeMap<String, String>,
    from: BTreeMap<String, String>,
    to: BTreeMap<String, String>,
    /// What a variable is counted with.
    like: BTreeMap<String, String>,
    compared: BTreeMap<String, String>,
    index: BTreeMap<String, String>,
    argument: BTreeMap<String, String>,
    /// What the object is called whose field a variable goes to.
    within: BTreeMap<String, String>,
    passed: Vec<(String, (u32, usize))>,
    /// Variables that take a part of a function's result.
    taken: Vec<(String, (u32, usize))>,
    /// Expressions that callers give for an input.
    given: BTreeMap<(u32, usize), BTreeSet<String>>,
    result: BTreeMap<String, String>,
}

impl Find<'_> {
    fn usage(&self, name: &str) -> Option<&String> {
        self.to
            .get(name)
            .or_else(|| self.index.get(name))
            .or_else(|| self.argument.get(name))
            .or_else(|| self.like.get(name))
    }

    /// The field a value is, also through a variable that holds it.
    fn seen(&self, e: &Expr) -> Option<String> {
        let e = source(e);
        field(e).or_else(|| self.from.get(&path_name(e)?).cloned())
    }

    fn target(&self, c: &syn::ExprCall) -> Option<u32> {
        let Expr::Path(p) = bare(&c.func) else {
            return None;
        };
        let name = p
            .path
            .get_ident()
            .map_or_else(|| text(&p.path), ToString::to_string);
        self.symbols.get(&name).copied()
    }
}

impl<'a> Visit<'a> for Find<'_> {
    fn visit_field_value(&mut self, f: &'a syn::FieldValue) {
        syn::visit::visit_field_value(self, f);
        if let Member::Named(name) = &f.member
            && let (Some(value), Some(name)) =
                (path_name(source(&f.expr)), field_name(&name.to_string()))
        {
            self.to.entry(value).or_insert(name);
        }
    }

    fn visit_local(&mut self, l: &'a syn::Local) {
        syn::visit::visit_local(self, l);
        let Some(init) = &l.init else { return };
        let mut e = source(&init.expr);
        if let Expr::MethodCall(m) = e
            && m.method == "expect"
        {
            e = source(&m.receiver);
        }
        let call = match e {
            Expr::Call(c) => self.target(c),
            _ => None,
        };
        match &l.pat {
            Pat::Ident(p) => {
                let name = p.ident.to_string();
                if p.mutability.is_none()
                    && init.diverge.is_none()
                    && let Some(from) = path_name(source(&init.expr))
                    && from != name
                {
                    let from = self.copies.get(&from).cloned().unwrap_or(from);
                    self.copies.entry(name.clone()).or_insert(from);
                }
                if let Some(id) = call {
                    self.taken.push((name.clone(), (id, 0)));
                    if let Some(called) = self.called.get(&id)
                        && let Some(result) = call_result(called)
                    {
                        self.result.entry(name.clone()).or_insert(result);
                    }
                }
                let new = call
                    .and_then(|id| self.answers.get(&id).cloned())
                    .or_else(|| self.seen(&init.expr))
                    .or_else(|| neighbour(&init.expr));
                if let Some(new) = new {
                    self.from.entry(name).or_insert(new);
                }
            }
            Pat::Tuple(t) => {
                for (n, p) in t.elems.iter().enumerate() {
                    if let (Some(id), Pat::Ident(p)) = (call, p) {
                        self.taken.push((p.ident.to_string(), (id, n)));
                    }
                }
            }
            _ => {}
        }
    }
    fn visit_expr_assign(&mut self, a: &'a syn::ExprAssign) {
        syn::visit::visit_expr_assign(self, a);
        if let Some((value, high)) = half(a)
            && let (Some(x), Some(f)) = (path_name(value), field(&a.left))
        {
            let part = if high { "high" } else { "low" };
            self.to.entry(x).or_insert(format!("{f}_{part}"));
            return;
        }
        if let (Some(x), Some(f)) = (path_name(source(&a.right)), field(&a.left)) {
            if let Expr::Field(at) = bare(&a.left)
                && let Some(object) = field(&at.base)
            {
                self.within.entry(x.clone()).or_insert(object);
            }
            self.to.entry(x).or_insert(f);
        }
    }
    fn visit_expr_binary(&mut self, b: &'a syn::ExprBinary) {
        syn::visit::visit_expr_binary(self, b);
        if !matches!(b.op, BinOp::Eq(_) | BinOp::Ne(_)) {
            return;
        }
        // What is compared with a field is one of those.
        for (x, f) in [(&b.left, &b.right), (&b.right, &b.left)] {
            let f = source(f);
            if matches!(f, Expr::Field(_))
                && let (Some(x), Some(f)) = (path_name(source(x)), field(f))
            {
                self.compared.entry(x).or_insert(f);
            }
        }
    }
    fn visit_expr_index(&mut self, i: &'a syn::ExprIndex) {
        syn::visit::visit_expr_index(self, i);
        if let (Some(index), Some(thing)) = (path_name(source(&i.index)), self.seen(&i.expr)) {
            self.index
                .entry(index)
                .or_insert(format!("{}_index", element(&thing)));
        }
    }
    fn visit_expr_method_call(&mut self, m: &'a syn::ExprMethodCall) {
        syn::visit::visit_expr_method_call(self, m);
        if let Some(args) = super::virtuals::entry(m).and_then(|key| self.methods.get(&key)) {
            for (a, name) in m.args.iter().zip(args) {
                if let Some(name) = name
                    && let Some(x) = path_name(argument(a))
                {
                    self.argument.entry(x).or_insert_with(|| name.clone());
                }
            }
            return;
        }
        if matches!(m.method.to_string().as_str(), "get" | "get_mut")
            && m.args.len() == 1
            && let (Some(index), Some(thing)) =
                (path_name(source(&m.args[0])), self.seen(&m.receiver))
        {
            self.index
                .entry(index)
                .or_insert(format!("{}_index", element(&thing)));
        }
        // What is added to a count of things is some more of them.
        if m.method == "wrapping_add"
            && let Some(x) = m.args.first().and_then(|a| path_name(a))
            && let Some(f) = self.seen(&m.receiver)
            && let Some(things) = f.strip_suffix("_count")
        {
            self.like.entry(x).or_insert(format!("{things}s"));
        }
    }
    fn visit_expr_call(&mut self, c: &'a syn::ExprCall) {
        syn::visit::visit_expr_call(self, c);
        let Some(id) = self.target(c) else {
            return;
        };
        for (n, a) in c.args.iter().enumerate() {
            let e = argument(a);
            if let Some(x) = path_name(e) {
                self.passed.push((x, (id, n)));
            } else if let Some(f) = field(e) {
                self.given.entry((id, n)).or_default().insert(f);
            }
        }
    }
}

fn argument(e: &Expr) -> &Expr {
    match source(e) {
        Expr::Binary(b) if matches!(b.op, BinOp::Ne(_)) && number(&b.right) == Some(0) => {
            source(&b.left)
        }
        e => e,
    }
}

fn call_result(name: &str) -> Option<String> {
    if name.starts_with("sub_") || crate::owners::generated(name) {
        return None;
    }
    let name = ["get_", "floor_", "ceil_", "compute_", "calculate_"]
        .iter()
        .find_map(|&prefix| name.strip_prefix(prefix))
        .unwrap_or(name);
    (!name.is_empty()).then(|| crate::signatures::snake(name))
}

fn stem(name: &str) -> String {
    let name = name.strip_prefix("r#").unwrap_or(name);
    if name != "gen" && syn::parse_str::<syn::Ident>(name).is_ok() {
        return name.to_owned();
    }
    let escaped = format!("{name}_");
    if syn::parse_str::<syn::Ident>(&escaped).is_ok() {
        return escaped;
    }
    crate::signatures::snake(name)
}

/// Zero-based positions in the signature, continuing with aa, ab, ...
pub(super) fn position(mut n: usize) -> String {
    let mut reversed = Vec::new();
    loop {
        reversed.push(char::from(b'a' + (n % 26) as u8));
        if n < 26 {
            return reversed.into_iter().rev().collect();
        }
        n = n / 26 - 1;
    }
}

pub(super) fn free(
    stem: &str,
    taken: &mut BTreeSet<String>,
    reserved: &BTreeSet<String>,
) -> String {
    let mut name = stem.to_owned();
    let mut n = 2;
    while reserved.contains(&name) || !taken.insert(name.clone()) {
        name = if stem.ends_with('_') {
            format!("{stem}{n}")
        } else {
            format!("{stem}_{n}")
        };
        n += 1;
    }
    name
}

#[derive(Default)]
pub(super) struct Spelling {
    pub given: BTreeMap<(u32, String), String>,
    pub fallback: BTreeMap<(u32, String), String>,
    pub called: BTreeMap<u32, String>,
    pub reserved: BTreeSet<String>,
}

impl Spelling {
    pub fn from_homes(homes: &BTreeMap<u32, (String, String)>) -> Self {
        let mut out = Self {
            reserved: [
                "owners",
                "Outside",
                "Held",
                "Box",
                "Vec",
                "Option",
                "Some",
                "None",
                "Result",
                "Ok",
                "Err",
                "std",
                "core",
                "virtual_arguments",
            ]
            .map(str::to_owned)
            .into(),
            ..Self::default()
        };
        for (&id, (module, name)) in homes {
            out.called.insert(id, name.clone());
            out.reserved.insert(name.clone());
            out.reserve(module);
        }
        out
    }

    pub fn reserve(&mut self, text: &str) {
        self.reserved
            .extend(super::group::words(text).into_iter().map(str::to_owned));
    }
}

/// Rename what the lifter named. `answers` says what each result is called.
pub(super) fn choose<'a>(
    group: &mut BTreeMap<u32, Typed>,
    symbols: impl Fn(u32) -> &'a BTreeMap<String, u32>,
    answers: &BTreeMap<u32, String>,
    spelling: &Spelling,
    methods: &BTreeMap<(u32, String), Vec<Option<String>>>,
) {
    let inputs: BTreeMap<_, _> = group
        .iter()
        .map(|(&id, f)| (id, f.inputs.clone()))
        .collect();
    let mut found = BTreeMap::new();
    for (&id, f) in group.iter() {
        let mut find = Find {
            symbols: symbols(id),
            answers,
            called: &spelling.called,
            methods,
            copies: BTreeMap::new(),
            from: BTreeMap::new(),
            to: BTreeMap::new(),
            like: BTreeMap::new(),
            compared: BTreeMap::new(),
            index: BTreeMap::new(),
            argument: BTreeMap::new(),
            within: BTreeMap::new(),
            passed: Vec::new(),
            taken: Vec::new(),
            given: BTreeMap::new(),
            result: BTreeMap::new(),
        };
        find.visit_block(&f.block);
        for hints in [
            &mut find.to,
            &mut find.index,
            &mut find.like,
            &mut find.compared,
            &mut find.argument,
        ] {
            for (copy, original) in &find.copies {
                if let Some(name) = hints.get(copy).cloned() {
                    hints.entry(original.clone()).or_insert(name);
                }
            }
        }
        let copied = find
            .passed
            .iter()
            .filter_map(|(name, slot)| Some((find.copies.get(name)?.clone(), *slot)))
            .collect::<Vec<_>>();
        find.passed.extend(copied);
        found.insert(id, find);
    }
    // An input is called after the field it goes to, then after what every
    // caller passes, then after the input of a callee it goes on to.
    let mut names: BTreeMap<(u32, usize), String> = BTreeMap::new();
    for (&id, all) in &inputs {
        for (n, (name, _)) in all.iter().enumerate() {
            if let Some(new) = spelling.given.get(&(id, name.clone())) {
                names.insert((id, n), new.clone());
            } else if n < group[&id].owners || !made_up(name) {
                names.insert((id, n), name.clone());
            } else if let Some(new) = found[&id].usage(name) {
                names.insert((id, n), new.clone());
            }
        }
    }
    let propagate = |names: &mut BTreeMap<(u32, usize), String>| loop {
        let before = names.len();
        let mut heard: BTreeMap<(u32, usize), BTreeSet<String>> = BTreeMap::new();
        for (&id, find) in &found {
            for (slot, new) in &find.given {
                heard.entry(*slot).or_default().extend(new.iter().cloned());
            }
            for (x, slot) in &find.passed {
                let at = inputs[&id].iter().position(|(y, _)| y == x);
                let own = match at {
                    Some(at) => names.get(&(id, at)),
                    None => find.from.get(x),
                };
                heard.entry(*slot).or_default().extend(own.cloned());
            }
        }
        for (slot, new) in heard {
            if let (1, Some(new)) = (new.len(), new.first()) {
                names.entry(slot).or_insert_with(|| new.clone());
            }
        }
        for (&id, find) in &found {
            for (x, slot) in &find.passed {
                if let (Some(at), Some(new)) = (
                    inputs[&id].iter().position(|(y, _)| y == x),
                    names.get(slot).cloned(),
                ) {
                    names.entry((id, at)).or_insert(new);
                }
            }
        }
        if names.len() == before {
            break;
        }
    };
    propagate(&mut names);
    for (&id, all) in &inputs {
        for (n, (_, ty)) in all.iter().enumerate() {
            if let std::collections::btree_map::Entry::Vacant(slot) = names.entry((id, n))
                && let Some(name) = type_name(ty)
            {
                slot.insert(name);
            }
        }
    }
    propagate(&mut names);
    for (&id, all) in &inputs {
        for (n, (name, _)) in all.iter().enumerate() {
            if let Some(hint) = found[&id].compared.get(name) {
                names.entry((id, n)).or_insert_with(|| hint.clone());
            }
        }
    }
    propagate(&mut names);
    // A result is called what its callers do with it.
    let mut heard: BTreeMap<(u32, usize), BTreeSet<String>> = BTreeMap::new();
    for find in found.values() {
        for (x, slot) in &find.taken {
            let passed = find.passed.iter().find(|(y, _)| y == x);
            let new = find.to.get(x).or_else(|| names.get(&passed?.1));
            heard.entry(*slot).or_default().extend(new.cloned());
        }
    }
    heard.retain(|_, all| all.len() == 1);
    for (&id, f) in group.iter_mut() {
        let find = found.get_mut(&id).unwrap();
        for (x, slot) in &find.taken {
            if let Some(new) = heard.get(slot).and_then(BTreeSet::first) {
                find.from.entry(x.clone()).or_insert_with(|| new.clone());
            }
        }
        let parts = f.results.len();
        for n in 0..parts {
            let Some(new) = heard.get(&(id, n)).and_then(BTreeSet::first) else {
                continue;
            };
            super::words::returned(&mut f.block, &mut |e| {
                if let Some(x) = super::words::part(e, n, parts).and_then(|e| path_name(e)) {
                    find.from.entry(x).or_insert_with(|| new.clone());
                }
            });
        }
        let find = &*find;
        let mut bound = Bound(Vec::new());
        bound.visit_block(&f.block);
        let mut taken = reserved(f, &bound);
        taken.extend(f.inputs[..f.owners].iter().map(|(name, _)| name.clone()));
        let mut stems = BTreeMap::new();
        let mut allocate = |new: &str| {
            let stem = stem(new);
            let name = free(&stem, &mut taken, &spelling.reserved);
            stems.insert(name.clone(), stem);
            name
        };
        let mut map = BTreeMap::new();
        // Existing and table names keep first choice of their spelling.
        for (name, _) in &f.inputs[..f.owners] {
            map.insert(name.clone(), name.clone());
        }
        let named = f.inputs.iter().enumerate().skip(f.owners);
        for (n, (name, _)) in named
            .clone()
            .filter(|(_, (name, _))| spelling.given.contains_key(&(id, name.clone())))
        {
            map.insert(name.clone(), allocate(&names[&(id, n)]));
        }
        for (n, (name, _)) in named {
            if !map.contains_key(name)
                && let Some(new) = names.get(&(id, n))
            {
                // Of two that go to fields of one name, tell what has the field.
                let twice = (0..f.inputs.len()).any(|m| m != n && names.get(&(id, m)) == Some(new));
                let new = match find.within.get(name) {
                    Some(object) if twice => allocate(&format!("{object}_{new}")),
                    _ => allocate(new),
                };
                map.insert(name.clone(), new);
            }
        }
        let is_float = |ty: &str| matches!(ty, "f32" | "f64");
        let floats = f.inputs[f.owners..]
            .iter()
            .filter(|(_, ty)| is_float(ty))
            .count();
        let mut float = 0;
        for (n, (name, ty)) in f.inputs.iter().skip(f.owners).enumerate() {
            let pos = if is_float(ty) && (2..=3).contains(&floats) {
                let pos = ["x", "y", "z"][float].to_owned();
                float += 1;
                pos
            } else {
                position(n)
            };
            if !map.contains_key(name) {
                let new = spelling.fallback.get(&(id, name.clone())).unwrap_or(&pos);
                map.insert(name.clone(), allocate(new));
            }
        }
        for (name, _) in &mut f.inputs {
            *name = map[name.as_str()].clone();
        }
        for x in bound.0 {
            if map.contains_key(&x) {
                continue;
            }
            let new = if made_up(&x) {
                let passed = find.passed.iter().find(|(y, _)| *y == x);
                let new = find
                    .from
                    .get(&x)
                    .or_else(|| find.usage(&x))
                    .or_else(|| names.get(&passed?.1))
                    .or_else(|| find.compared.get(&x))
                    .or_else(|| find.result.get(&x));
                new.cloned()
                    .or_else(|| f.types.get(&x).and_then(|ty| type_name(ty)))
                    .unwrap_or_else(|| x.split('_').next().unwrap_or(&x).to_owned())
            } else {
                x.clone()
            };
            let new = allocate(&new);
            map.insert(x, new);
        }
        Rename(&map).visit_block_mut(&mut f.block);
        f.stems = stems;
        f.types = std::mem::take(&mut f.types)
            .into_iter()
            .map(|(k, t)| (rename(&k, &map), t))
            .collect();
    }
}

/// Number names again after some have gone.
pub(super) fn renumber(f: &mut Typed, namespace: &BTreeSet<String>) {
    let mut bound = Bound(Vec::new());
    bound.visit_block(&f.block);
    let mut taken = reserved(f, &bound);
    taken.extend(f.inputs.iter().map(|(n, _)| n.clone()));
    let mut map = BTreeMap::new();
    for x in bound.0 {
        if map.contains_key(&x) {
            continue;
        }
        let stem = f.stems.get(&x).unwrap_or(&x);
        let name = free(stem, &mut taken, namespace);
        map.insert(x, name);
    }
    Rename(&map).visit_block_mut(&mut f.block);
    f.types = std::mem::take(&mut f.types)
        .into_iter()
        .map(|(k, t)| (rename(&k, &map), t))
        .collect();
}

fn reserved(f: &Typed, bound: &Bound) -> BTreeSet<String> {
    let bindings: BTreeSet<_> = bound
        .0
        .iter()
        .chain(f.inputs.iter().map(|(name, _)| name))
        .map(String::as_str)
        .collect();
    namespace(&f.block, &bindings)
}

/// Path names that a new binding must neither hide nor be mistaken for.
fn namespace(block: &Block, bindings: &BTreeSet<&str>) -> BTreeSet<String> {
    struct Names<'a> {
        bindings: &'a BTreeSet<&'a str>,
        taken: BTreeSet<String>,
    }
    impl<'a> Visit<'a> for Names<'_> {
        fn visit_expr_path(&mut self, e: &'a syn::ExprPath) {
            if let Some(name) = e.path.get_ident()
                && self.bindings.contains(name.to_string().as_str())
            {
                return;
            }
            syn::visit::visit_expr_path(self, e);
        }

        fn visit_path(&mut self, p: &'a syn::Path) {
            self.taken.extend(
                p.segments
                    .iter()
                    .map(|s| s.ident.to_string().trim_start_matches("r#").to_owned()),
            );
            syn::visit::visit_path(self, p);
        }
    }
    let mut names = Names {
        bindings,
        taken: ["context", "self"].map(str::to_owned).into(),
    };
    names.visit_block(block);
    names.taken
}

/// The first part of a place is a variable, the rest are fields.
fn rename(key: &str, map: &BTreeMap<String, String>) -> String {
    let end = key.find(['.', '[']).unwrap_or(key.len());
    match map.get(&key[..end]) {
        Some(new) => format!("{new}{}", &key[end..]),
        None => key.to_owned(),
    }
}

struct Bound(Vec<String>);

impl<'a> Visit<'a> for Bound {
    fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
        self.0.push(p.ident.to_string());
    }
}

struct Rename<'a>(&'a BTreeMap<String, String>);

impl VisitMut for Rename<'_> {
    fn visit_field_value_mut(&mut self, field: &mut syn::FieldValue) {
        self.visit_expr_mut(&mut field.expr);
        if field.colon_token.is_none() && path_name(&field.expr) != Some(text(&field.member)) {
            field.colon_token = Some(Default::default());
        }
    }
    fn visit_pat_ident_mut(&mut self, p: &mut syn::PatIdent) {
        if let Some(new) = self.0.get(&p.ident.to_string()) {
            p.ident = ident(new);
        }
    }
    fn visit_expr_path_mut(&mut self, p: &mut syn::ExprPath) {
        if let Some(new) = p.path.get_ident().and_then(|i| self.0.get(&i.to_string())) {
            p.path = ident(new).into();
        }
    }
}

/// Give the bindings introduced by loop recovery their names, then let a
/// numeric cast shadow its source if the old value is dead in that scope.
pub(super) fn finish(
    b: &mut Block,
    inputs: impl IntoIterator<Item = String>,
    reserved: &BTreeSet<String>,
) {
    let inputs: BTreeSet<_> = inputs.into_iter().collect();
    let mut bound = Bound(Vec::new());
    bound.visit_block(b);
    let mut counts = BTreeMap::new();
    for name in bound.0.iter().chain(&inputs) {
        *counts.entry(name.clone()).or_default() += 1;
    }
    let bindings = counts.keys().map(String::as_str).collect();
    let mut taken = namespace(b, &bindings);
    taken.extend(counts.keys().cloned());
    let mut counted = Counted {
        counts: &counts,
        taken,
        reserved,
        names: BTreeMap::new(),
    };
    counted.visit_block(b);
    Rename(&counted.names).visit_block_mut(b);
    Shadow {
        inputs: &inputs,
        counts: &counts,
    }
    .visit_block_mut(b);
}

/// The collection walked by an iterator, or the thing named by a count bound.
fn counted(e: &Expr) -> Option<String> {
    match source(e) {
        Expr::MethodCall(m)
            if matches!(
                m.method.to_string().as_str(),
                "iter" | "iter_mut" | "into_iter" | "filter" | "take"
            ) =>
        {
            counted(&m.receiver)
        }
        Expr::Range(r) => {
            let end = source(r.end.as_ref()?);
            if let Expr::MethodCall(m) = end
                && m.method == "len"
                && m.args.is_empty()
            {
                return counted(&m.receiver);
            }
            Some(field(end)?.strip_suffix("_count")?.to_owned())
        }
        e => Some(element(&field(e)?)),
    }
}

struct Counted<'a> {
    counts: &'a BTreeMap<String, usize>,
    taken: BTreeSet<String>,
    reserved: &'a BTreeSet<String>,
    names: BTreeMap<String, String>,
}

impl Counted<'_> {
    fn name(&mut self, p: &Pat, new: String) {
        let Pat::Ident(p) = p else { return };
        let name = p.ident.to_string();
        if self.counts.get(&name) == Some(&1) && made_up(&name) {
            let new = free(&stem(&new), &mut self.taken, self.reserved);
            self.names.insert(name, new);
        }
    }
}

impl<'a> Visit<'a> for Counted<'_> {
    fn visit_expr_for_loop(&mut self, f: &'a syn::ExprForLoop) {
        let walk = bare(&f.expr);
        match (&*f.pat, walk) {
            (Pat::Tuple(p), Expr::MethodCall(m)) if m.method == "zip" && m.args.len() == 1 => {
                if let Some(thing) = counted(&m.args[0])
                    && p.elems.len() == 2
                {
                    self.name(&p.elems[0], format!("{thing}_index"));
                    self.name(&p.elems[1], thing);
                }
            }
            (p, walk) => {
                if let Some(thing) = counted(walk) {
                    let name = if matches!(walk, Expr::Range(_)) {
                        format!("{thing}_index")
                    } else {
                        thing
                    };
                    self.name(p, name);
                }
            }
        }
        syn::visit::visit_expr_for_loop(self, f);
    }

    fn visit_local(&mut self, l: &'a syn::Local) {
        if let Some(init) = &l.init
            && let Expr::MethodCall(m) = source(&init.expr)
            && m.method == "count"
            && m.args.is_empty()
            && let Some(thing) = counted(&m.receiver)
        {
            self.name(&l.pat, format!("{thing}_count"));
        }
        syn::visit::visit_local(self, l);
    }
}

struct Shadow<'a> {
    inputs: &'a BTreeSet<String>,
    counts: &'a BTreeMap<String, usize>,
}

struct Later<'a> {
    source: &'a str,
    copy: &'a str,
    blocks_shadowing: bool,
}

impl<'a> Visit<'a> for Later<'_> {
    fn visit_expr_path(&mut self, e: &'a syn::ExprPath) {
        self.blocks_shadowing |= e.path.is_ident(self.source);
        syn::visit::visit_expr_path(self, e);
    }

    fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
        self.blocks_shadowing |= p.ident == self.source;
        syn::visit::visit_pat_ident(self, p);
    }

    fn visit_macro(&mut self, m: &'a syn::Macro) {
        self.blocks_shadowing |= [self.source, self.copy]
            .iter()
            .any(|name| super::flow::names(m, name));
    }
}

impl Shadow<'_> {
    fn cast(
        &self,
        l: &syn::Local,
        visible: &BTreeSet<String>,
        later: &[Stmt],
    ) -> Option<(String, String)> {
        let Pat::Ident(p) = &l.pat else { return None };
        let old = p.ident.to_string();
        let init = l.init.as_ref()?;
        if p.subpat.is_some() || init.diverge.is_some() || self.counts.get(&old) != Some(&1) {
            return None;
        }
        let mut e = bare(&init.expr);
        let Expr::Cast(_) = e else { return None };
        while let Expr::Cast(c) = e {
            if !primitive(&text(&c.ty)) {
                return None;
            }
            e = bare(&c.expr);
        }
        let from = path_name(e)?;
        let numbered = old
            .strip_prefix(&from)
            .and_then(|s| {
                if from.ends_with('_') {
                    Some(s)
                } else {
                    s.strip_prefix('_')
                }
            })
            .is_some_and(|s| !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit()));
        if from == old
            || !numbered && !made_up(&old)
            || !(visible.contains(&from) || self.inputs.contains(&from))
        {
            return None;
        }
        let mut uses = Later {
            source: &from,
            copy: &old,
            blocks_shadowing: false,
        };
        for stmt in later {
            uses.visit_stmt(stmt);
            if uses.blocks_shadowing {
                return None;
            }
        }
        Some((old, from))
    }
}

impl VisitMut for Shadow<'_> {
    fn visit_block_mut(&mut self, b: &mut Block) {
        let mut visible = BTreeSet::new();
        for i in 0..b.stmts.len() {
            let (now, later) = b.stmts.split_at_mut(i + 1);
            let Some(Stmt::Local(l)) = now.last_mut() else {
                continue;
            };
            if let Some((old, from)) = self.cast(l, &visible, later) {
                let map = BTreeMap::from([(old, from)]);
                let mut rename = Rename(&map);
                rename.visit_pat_mut(&mut l.pat);
                for stmt in later {
                    rename.visit_stmt_mut(stmt);
                }
            }
            let mut bound = Bound(Vec::new());
            bound.visit_pat(&l.pat);
            visible.extend(bound.0);
        }
        visit_mut::visit_block_mut(self, b);
    }
}

/// What a statement may change: variables it assigns and roots it writes or
/// passes on as mutable.
struct Effects<'a> {
    changed: BTreeSet<String>,
    /// Inputs that are mutable references. Passing one on may change it.
    mutable: &'a BTreeSet<String>,
    leaves: bool,
}

fn root(e: &Expr) -> Option<String> {
    match bare(e) {
        Expr::Path(_) => path_name(e),
        Expr::Field(f) => root(&f.base),
        Expr::Index(i) => root(&i.expr),
        Expr::MethodCall(m) => root(&m.receiver),
        Expr::Reference(r) => root(&r.expr),
        Expr::Unary(u) => root(&u.expr),
        _ => None,
    }
}

impl<'a> Visit<'a> for Effects<'_> {
    fn visit_expr(&mut self, e: &'a Expr) {
        match e {
            Expr::Assign(a) => match &*a.left {
                Expr::Tuple(t) => self.changed.extend(t.elems.iter().filter_map(root)),
                l => self.changed.extend(root(l)),
            },
            Expr::Reference(r) if r.mutability.is_some() => self.changed.extend(root(&r.expr)),
            Expr::MethodCall(m)
                if !m.args.is_empty() && !m.method.to_string().starts_with("wrapping_") =>
            {
                self.changed.extend(root(&m.receiver));
            }
            Expr::Call(c) => {
                let args = c.args.iter().filter_map(path_name);
                self.changed
                    .extend(args.filter(|x| self.mutable.contains(x)));
            }
            Expr::Return(_) | Expr::Continue(_) | Expr::Break(_) => self.leaves = true,
            _ => {}
        }
        syn::visit::visit_expr(self, e);
    }
}

struct Paths(Vec<String>);

impl<'a> Visit<'a> for Paths {
    fn visit_expr_path(&mut self, p: &'a syn::ExprPath) {
        self.0.extend(p.path.get_ident().map(ToString::to_string));
    }
}

pub(super) fn paths(s: &Stmt) -> Vec<String> {
    let mut paths = Paths(Vec::new());
    paths.visit_stmt(s);
    paths.0
}

/// Every variable and other one-word path in an expression.
pub(super) fn words(e: &Expr) -> Vec<String> {
    let mut paths = Paths(Vec::new());
    paths.visit_expr(e);
    paths.0
}

/// Every variable a block binds or reads.
pub(super) fn all(b: &Block) -> BTreeSet<String> {
    struct All(BTreeSet<String>);
    impl<'a> Visit<'a> for All {
        fn visit_ident(&mut self, i: &'a syn::Ident) {
            self.0.insert(i.to_string());
        }
    }
    let mut all = All(BTreeSet::new());
    all.visit_block(b);
    all.0
}

/// Whether a pattern binds a name.
pub(super) fn binds(p: &Pat, name: &str) -> bool {
    super::flow::names(p, name)
}

fn tokens(e: &Expr) -> usize {
    text(e).split(' ').count()
}

/// Whether it only reads fields and does arithmetic.
fn read_only(e: &Expr) -> bool {
    match bare(e) {
        Expr::Path(_) | Expr::Lit(_) => true,
        Expr::Field(f) => read_only(&f.base),
        Expr::Index(i) => read_only(&i.expr) && read_only(&i.index),
        Expr::Cast(c) => read_only(&c.expr),
        Expr::Unary(u) => read_only(&u.expr),
        Expr::Binary(b) => read_only(&b.left) && read_only(&b.right),
        Expr::MethodCall(m) => {
            read_only(&m.receiver)
                && (m.args.is_empty()
                    || m.method.to_string().starts_with("wrapping_")
                        && m.args.iter().all(read_only))
        }
        _ => false,
    }
}

/// Put a value in the place of its only use, if nothing in between can change
/// it. `mutable` are the inputs that are mutable references.
pub(super) fn inline(b: &mut Block, mutable: &BTreeSet<String>) {
    struct Inline<'a>(&'a BTreeSet<String>);
    impl VisitMut for Inline<'_> {
        fn visit_block_mut(&mut self, b: &mut Block) {
            visit_mut::visit_block_mut(self, b);
            let mut at = 0;
            while at < b.stmts.len() {
                if self.one(b, at) {
                    b.stmts.remove(at);
                    at = at.saturating_sub(1);
                } else {
                    at += 1;
                }
            }
        }
    }
    impl Inline<'_> {
        fn one(&self, b: &mut Block, at: usize) -> bool {
            let Stmt::Local(l) = &b.stmts[at] else {
                return false;
            };
            let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init) else {
                return false;
            };
            if p.mutability.is_some() || init.diverge.is_some() || !read_only(&init.expr) {
                return false;
            }
            let name = p.ident.to_string();
            let value = (*init.expr).clone();
            let count = |s: &Stmt| paths(s).iter().filter(|x| **x == name).count();
            let uses: usize = b.stmts[at + 1..].iter().map(count).sum();
            let plain = matches!(bare(&value), Expr::Field(_) | Expr::Index(_));
            if uses != 1 || tokens(&value) > if plain { 24 } else { 9 } {
                return false;
            }
            let Some(to) = (at + 1..b.stmts.len()).find(|&n| count(&b.stmts[n]) == 1) else {
                return false;
            };
            let reads = paths(&Stmt::Expr(value.clone(), None));
            let effects = |s: &Stmt| {
                let mut e = Effects {
                    changed: BTreeSet::new(),
                    mutable: self.0,
                    leaves: false,
                };
                e.visit_stmt(s);
                e
            };
            for s in &b.stmts[at + 1..to] {
                if reads.iter().any(|x| effects(s).changed.contains(x)) {
                    return false;
                }
            }
            // Where in the statement it is read.
            let spot: &mut Expr = match &mut b.stmts[to] {
                Stmt::Local(l) => match &mut l.init {
                    Some(i) => &mut i.expr,
                    None => return false,
                },
                Stmt::Expr(e, _) => e,
                _ => return false,
            };
            let spot = match spot {
                Expr::Assign(a) => {
                    // The place is written after the value is read.
                    let left = paths(&Stmt::Expr((*a.left).clone(), None));
                    if left.contains(&name) {
                        return false;
                    }
                    &mut *a.right
                }
                e => e,
            };
            let spot = match spot {
                Expr::If(i) => {
                    let cond = paths(&Stmt::Expr((*i.cond).clone(), None));
                    if !cond.contains(&name) {
                        return false;
                    }
                    &mut *i.cond
                }
                Expr::Loop(_) | Expr::Block(_) => return false,
                e => e,
            };
            let changed = effects(&Stmt::Expr(spot.clone(), None)).changed;
            if reads.iter().any(|x| changed.contains(x)) {
                return false;
            }
            struct Put<'a>(&'a str, &'a Expr);
            impl VisitMut for Put<'_> {
                fn visit_expr_mut(&mut self, e: &mut Expr) {
                    if path_name(e).as_deref() == Some(self.0) {
                        let value = self.1;
                        *e = syn::parse_quote!((#value));
                    } else {
                        visit_mut::visit_expr_mut(self, e);
                    }
                }
            }
            Put(&name, &value).visit_expr_mut(spot);
            true
        }
    }
    Inline(mutable).visit_block_mut(b);
}

/// `a.b = a.b | c` as `a.b |= c`, and the same for a sum of one.
pub(super) fn updates(b: &mut Block) {
    struct Update;
    impl VisitMut for Update {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            visit_mut::visit_expr_mut(self, e);
            let Expr::Assign(a) = e else { return };
            let Expr::Binary(v) = bare(&a.right) else {
                return;
            };
            if number(&v.right).is_some() && path_name(&a.left).is_some() {
                return;
            }
            let (l, r) = (&a.left, &v.right);
            if text(bare(&v.left)) != text(bare(l)) {
                return;
            }
            let new: Option<Expr> = match v.op {
                syn::BinOp::BitOr(_) => Some(syn::parse_quote!(#l |= #r)),
                syn::BinOp::BitAnd(_) => Some(syn::parse_quote!(#l &= #r)),
                syn::BinOp::BitXor(_) => Some(syn::parse_quote!(#l ^= #r)),
                _ => None,
            };
            if let Some(new) = new {
                *e = new;
            }
        }
    }
    Update.visit_block_mut(b);
}

/// `place = place & mask | u64::from(value)` or the same with the value moved
/// up 32 bits: the value, and whether it is the high half of the place.
pub(super) fn half(a: &syn::ExprAssign) -> Option<(&Expr, bool)> {
    let Expr::Binary(or) = bare(&a.right) else {
        return None;
    };
    let Expr::Binary(and) = bare(&or.left) else {
        return None;
    };
    let kept = matches!(or.op, syn::BinOp::BitOr(_)) && matches!(and.op, syn::BinOp::BitAnd(_));
    if !kept || text(&and.left) != text(&a.left) {
        return None;
    }
    let wide = |e: &Expr| match bare(e) {
        Expr::Call(c) if text(&c.func) == "u64 :: from" && c.args.len() == 1 => true,
        _ => false,
    };
    fn inner(e: &Expr) -> Option<&Expr> {
        let Expr::Call(c) = bare(e) else { return None };
        c.args.first()
    }
    match (number(&and.right)?, bare(&or.right)) {
        (0xFFFF_FFFF_0000_0000, e) if wide(e) => Some((inner(e)?, false)),
        (0xFFFF_FFFF, Expr::Binary(up))
            if matches!(up.op, syn::BinOp::Shl(_))
                && number(&up.right) == Some(32)
                && wide(&up.left) =>
        {
            Some((inner(&up.left)?, true))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn typed(source: &str) -> Typed {
        let f = super::super::own::example(source, &[]);
        Typed {
            block: f.block,
            inputs: f.inputs,
            owners: f.owners,
            types: f.types,
            results: f.results,
            stems: BTreeMap::new(),
        }
    }

    fn name(group: &mut BTreeMap<u32, Typed>, given: BTreeMap<(u32, String), String>) {
        let called = [(2, "floor_log2".to_owned()), (3, "record".to_owned())].into();
        let symbols: BTreeMap<_, _> =
            [("floor_log2".to_owned(), 2), ("record".to_owned(), 3)].into();
        let spelling = Spelling {
            given,
            called,
            reserved: symbols.keys().cloned().collect(),
            ..Spelling::default()
        };
        choose(
            group,
            |_| &symbols,
            &BTreeMap::new(),
            &spelling,
            &BTreeMap::new(),
        );
    }

    fn inputs(f: &Typed) -> Vec<&str> {
        f.inputs.iter().map(|(name, _)| name.as_str()).collect()
    }

    #[test]
    fn stores_comparisons_and_subscripts_name_their_inputs() {
        let mut group = [(
            1,
            typed(
                "fn f(panel: &mut Panel, eax: u32, ecx: u32, arg_1: u32, edx: u32, arg_2: u32) {
            let value_7 = eax as u16;
            panel.volume = value_7;
            if ecx as u16 >= panel.limit && edx == MAX_BANDS {
                read(panel.channels[arg_1 as usize]);
            }
            Meter { gain: arg_2 }
        }",
            ),
        )]
        .into();
        name(&mut group, BTreeMap::new());
        assert_eq!(
            inputs(&group[&1]),
            ["panel", "volume", "c", "channel_index", "e", "gain"]
        );
        let out = text(&group[&1].block);
        assert!(
            out.contains("panel . channels [channel_index as usize]"),
            "{out}"
        );
    }

    #[test]
    fn declared_names_win_and_travel_back_through_calls() {
        let mut group = [
            (
                1,
                typed(
                    "fn f(eax: bool, ecx: bool, arg_1: bool) {
                if eax && ecx == CONFIG.muted { record(ecx); }
                if arg_1 != CONFIG.enabled { record(false); }
            }",
                ),
            ),
            (
                3,
                typed("fn record(arg_1: bool) { CONFIG.enabled = arg_1; }"),
            ),
        ]
        .into();
        name(&mut group, [((3, "arg_1".into()), "is_live".into())].into());
        assert_eq!(inputs(&group[&1]), ["a", "is_live", "enabled"]);
        assert_eq!(inputs(&group[&3]), ["is_live"]);
    }

    #[test]
    fn invented_contract_names_are_fallbacks_and_do_not_spread() {
        let symbols = [("record".into(), 2)].into();
        let spelling = Spelling {
            fallback: [((2, "arg_1".into()), "flag".into())].into(),
            ..Spelling::default()
        };
        for (body, caller, callee) in [
            ("if arg_1 { observe(); }", "a", "flag"),
            ("panel.enabled = arg_1;", "enabled", "enabled"),
        ] {
            let mut group = [
                (1, typed("fn f(ecx: bool) { record(ecx); }")),
                (2, typed(&format!("fn record(arg_1: bool) {{ {body} }}"))),
            ]
            .into();
            choose(
                &mut group,
                |_| &symbols,
                &BTreeMap::new(),
                &spelling,
                &BTreeMap::new(),
            );
            assert_eq!(inputs(&group[&1]), [caller]);
            assert_eq!(inputs(&group[&2]), [callee]);
        }
    }

    #[test]
    fn a_binding_cannot_hide_a_later_function_or_a_qualified_path() {
        let mut group = [(
            1,
            typed(
                "fn f(eax: u32, ecx: u32, arg_1: u32, edx: u32) {
            panel.adjust = eax;
            panel.station = ecx;
            panel.Held = arg_1;
            panel.Log = edx;
            keep(Held::Job::Start);
            station::reset();
            let log: Log = read();
        }",
            ),
        )]
        .into();
        let spelling = Spelling {
            reserved: ["adjust".to_owned()].into(),
            ..Spelling::default()
        };
        let symbols = BTreeMap::new();
        choose(
            &mut group,
            |_| &symbols,
            &BTreeMap::new(),
            &spelling,
            &BTreeMap::new(),
        );
        assert_eq!(
            inputs(&group[&1]),
            ["adjust_2", "station_2", "Held_2", "Log_2"]
        );
    }

    #[test]
    fn singulars_only_drop_a_plain_plural_suffix() {
        assert_eq!(element("houses"), "house");
        assert_eq!(element("channels"), "channel");
        assert_eq!(element("status"), "status");
        assert_eq!(element("cities"), "cities");
        assert_eq!(element("classes"), "classes");
    }

    #[test]
    fn a_virtual_call_uses_its_declared_argument_name() {
        let mut group = [(
            1,
            typed(
                "fn f(panel: &Panel, eax: bool) {
            panel.set::<__oxidise_virtual<Panel, 2>>(eax);
        }",
            ),
        )]
        .into();
        let methods = [((2, "Panel".into()), vec![Some("muted".into())])].into();
        let empty = BTreeMap::new();
        choose(
            &mut group,
            |_| &empty,
            &BTreeMap::new(),
            &Spelling::default(),
            &methods,
        );
        assert_eq!(inputs(&group[&1]), ["panel", "muted"]);
    }

    #[test]
    fn unresolved_inputs_use_positions_and_two_or_three_floats_use_axes() {
        let mut group = [
            (
                1,
                typed(
                    "fn f(eax: &mut AudioBoard, ecx: i32, xmm2_0: f32, arg_1: f32, xmm0_1: f32) {}",
                ),
            ),
            (2, typed("fn f(xmm5_0: f32, arg_1: i16, xmm0_1: f32) {}")),
            (3, typed("fn f(xmm5_0: f32) {}")),
        ]
        .into();
        name(&mut group, BTreeMap::new());
        assert_eq!(inputs(&group[&1]), ["audio_board", "b", "x", "y", "z"]);
        assert_eq!(inputs(&group[&2]), ["x", "b", "y"]);
        assert_eq!(inputs(&group[&3]), ["a"]);
        assert_eq!(position(25), "z");
        assert_eq!(position(26), "aa");
        assert_eq!(position(27), "ab");
    }

    #[test]
    fn fields_and_callees_name_local_values() {
        let mut group = [(
            1,
            typed(
                "fn f(panel: &Panel) {
            let value_7 = panel.channels[0].frequency;
            let result_2 = floor_log2(value_7);
            (value_7, result_2)
        }",
            ),
        )]
        .into();
        name(&mut group, BTreeMap::new());
        assert_eq!(
            text(&group[&1].block),
            text(&syn::parse_str::<Block>("{ let frequency = panel.channels[0].frequency; let log2 = floor_log2(frequency); (frequency, log2) }").unwrap()),
        );
    }

    #[test]
    fn names_avoid_keywords_other_bindings_and_called_functions() {
        let mut group = [(
            1,
            typed(
                "fn f(panel: &mut Panel, eax: u32, arg_1: u32, arg_2: u32) {
            panel.r#type = eax;
            panel.other.r#type = arg_1;
            panel.record = arg_2;
            record(eax);
        }",
            ),
        )]
        .into();
        name(&mut group, [((1, "arg_1".into()), "type".into())].into());
        assert_eq!(inputs(&group[&1]), ["panel", "type_2", "type_", "record_2"]);
        let out = text(&group[&1].block);
        assert!(out.contains("record (type_2)"), "{out}");
        assert_eq!(stem("gen"), "gen_");
    }

    #[test]
    fn a_loop_names_the_item_its_index_and_its_count() {
        let mut b: Block = syn::parse_quote!({
            for (index_3, selected_2) in (0..).zip(panel.channels.iter()) {
                read(index_3, selected_2);
            }
            let value_7 = panel.channels.iter().filter(|item| item.enabled).count() as u32;
            value_7
        });
        finish(&mut b, ["panel".into()], &BTreeSet::new());
        let out = text(&b);
        assert!(out.contains("for (channel_index , channel)"), "{out}");
        assert!(out.contains("let channel_count ="), "{out}");
    }

    #[test]
    fn a_cast_shadows_its_source_only_when_the_old_value_is_dead() {
        let mut b: Block = syn::parse_quote!({
            let value = volume as u16;
            let value_2 = value as u32;
            read(value_2);
            let value_3 = depth as u16;
            read(value_3, depth);
            let value_4 = rate as u16;
            {
                let rate = 0;
                read(value_4);
            }
        });
        finish(
            &mut b,
            ["volume", "depth", "rate"].map(str::to_owned),
            &BTreeSet::new(),
        );
        let out = text(&b);
        assert!(
            out.contains("let volume = volume as u16 ; let volume = volume as u32 ; read (volume)"),
            "{out}"
        );
        assert!(
            out.contains("let value_3 = depth as u16 ; read (value_3 , depth)"),
            "{out}"
        );
        assert!(out.contains("let value_4 = rate as u16"), "{out}");
    }

    #[test]
    fn a_half_store_needs_the_mask_for_its_shift() {
        let cases = [
            (
                "{ x.item = x.item & 0xffff_ffff_0000_0000 | u64::from(low); }",
                Some(("low", false)),
            ),
            (
                "{ x.item = x.item & 0xffff_ffff | u64::from(high) << 32; }",
                Some(("high", true)),
            ),
            ("{ x.item = x.item & 0xffff_ffff | u64::from(low); }", None),
        ];
        for (source, want) in cases {
            let b: Block = syn::parse_str(source).unwrap();
            let [Stmt::Expr(Expr::Assign(a), Some(_))] = &b.stmts[..] else {
                panic!("expected one assignment in {source}");
            };
            let found = half(a).map(|(value, high)| (text(value), high));
            let want = want.map(|(value, high)| (value.to_owned(), high));
            assert_eq!(found, want, "{source}");
        }
    }
}

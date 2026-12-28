//! Recover a u64 at the boundary of a bound function whose lifted ABI uses two words.

use super::flow::{count, text};
use super::own::{Answer, Owned};
use super::surface::{bare, number, path_name, type_of};
use super::words::callee;
use quote::{ToTokens, format_ident};
use std::collections::{BTreeMap, BTreeSet};
use syn::visit::{self, Visit};
use syn::visit_mut::{self, VisitMut};
use syn::{BinOp, Block, Expr, Ident, Stmt, parse_quote};

type Types = BTreeMap<String, String>;
type Inputs = BTreeMap<u32, Vec<Option<String>>>;

/// A call already returning a whole value to its caller's result.
/// Removed when calls are rewritten.
const FORWARDED: &str = "__wide_forwarded";

/// A variable or a field of one, with no computation between reads of it.
fn place(e: &Expr) -> bool {
    match bare(e) {
        Expr::Field(f) => place(&f.base),
        e => path_name(e).is_some(),
    }
}

fn wide_place(e: &Expr, types: &Types) -> bool {
    place(e) && type_of(e, types).as_deref() == Some("u64")
}

fn cast_word(e: &Expr) -> Option<&Expr> {
    let Expr::Cast(c) = bare(e) else { return None };
    (text(&c.ty) == "u32").then(|| bare(&c.expr))
}

fn same_place<'a>(low: &'a Expr, high: &Expr, types: &Types) -> Option<&'a Expr> {
    let low = cast_word(low)?;
    let Expr::Binary(high) = cast_word(high)? else {
        return None;
    };
    (matches!(high.op, BinOp::Shr(_))
        && number(&high.right) == Some(32)
        && text(low) == text(bare(&high.left))
        && wide_place(low, types))
    .then_some(low)
}

struct Ends<'a> {
    types: &'a Types,
    symbols: &'a BTreeMap<String, u32>,
    results: &'a BTreeMap<u32, bool>,
    stops: bool,
    fit: bool,
    /// Constant fallbacks alone give no evidence of a wide result.
    found: bool,
}

impl Ends<'_> {
    fn forwarded(&mut self, e: &mut Expr, wrapped: bool) -> bool {
        match e {
            Expr::Paren(p) => return self.forwarded(&mut p.expr, wrapped),
            Expr::Group(g) => return self.forwarded(&mut g.expr, wrapped),
            Expr::Try(t) if !wrapped => return self.forwarded(&mut t.expr, true),
            _ => {}
        }
        let result = callee(e, self.symbols).and_then(|id| self.results.get(&id));
        if result == Some(&wrapped)
            && let Expr::Call(c) = e
        {
            let mark = format_ident!("{FORWARDED}");
            c.attrs.push(parse_quote!(#[#mark]));
            self.found = true;
            return true;
        }
        false
    }

    fn block(&mut self, b: &mut Block, wrapped: bool) -> bool {
        if super::flow::leaves(b) {
            return true;
        }
        match b.stmts.last_mut() {
            Some(Stmt::Expr(e, None)) => self.value(e, wrapped),
            _ => false,
        }
    }

    fn value(&mut self, e: &mut Expr, wrapped: bool) -> bool {
        match e {
            Expr::Paren(p) => return self.value(&mut p.expr, wrapped),
            Expr::Group(g) => return self.value(&mut g.expr, wrapped),
            Expr::If(i) => {
                return self.block(&mut i.then_branch, wrapped)
                    && i.else_branch
                        .as_mut()
                        .is_some_and(|(_, e)| self.value(e, wrapped));
            }
            Expr::Match(m) => return m.arms.iter_mut().all(|a| self.value(&mut a.body, wrapped)),
            Expr::Block(b) if b.label.is_none() => return self.block(&mut b.block, wrapped),
            Expr::Return(_) => return true,
            _ => {}
        }
        if self.forwarded(e, wrapped) {
            return true;
        }
        if wrapped {
            let Expr::Call(c) = e else { return false };
            if c.args.len() != 1 {
                return false;
            }
            return match path_name(&c.func).as_deref() {
                Some("Ok") => self.value(c.args.first_mut().unwrap(), false),
                Some("Err") => true,
                _ => false,
            };
        }
        let Expr::Tuple(t) = e else { return false };
        if t.elems.len() != 2 {
            return false;
        }
        let (low, high) = (&t.elems[0], &t.elems[1]);
        *e = if let Some(p) = same_place(low, high, self.types) {
            self.found = true;
            p.clone()
        } else {
            match (number(low), number(high)) {
                (Some(0), Some(0)) => parse_quote!(0u64),
                (Some(0xffff_ffff), Some(0xffff_ffff)) => parse_quote!(u64::MAX),
                _ => return false,
            }
        };
        true
    }
}

impl VisitMut for Ends<'_> {
    fn visit_expr_return_mut(&mut self, r: &mut syn::ExprReturn) {
        visit_mut::visit_expr_return_mut(self, r);
        let stops = self.stops;
        let fit = r.expr.as_mut().is_some_and(|e| self.value(e, stops));
        self.fit &= fit;
    }

    fn visit_expr_closure_mut(&mut self, _: &mut syn::ExprClosure) {}
    fn visit_expr_async_mut(&mut self, _: &mut syn::ExprAsync) {}
    fn visit_item_mut(&mut self, _: &mut syn::Item) {}

    fn visit_macro_mut(&mut self, _: &mut syn::Macro) {
        self.fit = false;
    }
}

fn result(
    f: &mut Owned,
    types: &Types,
    symbols: &BTreeMap<String, u32>,
    results: &BTreeMap<u32, bool>,
) -> bool {
    if f.answer != Answer::Word || f.results != ["u32", "u32"] {
        return false;
    }
    let mut block = f.block.clone();
    let mut ends = Ends {
        types,
        symbols,
        results,
        stops: f.stops,
        fit: true,
        found: false,
    };
    ends.visit_block_mut(&mut block);
    if !ends.fit || !ends.block(&mut block, f.stops) || !ends.found {
        return false;
    }
    f.block = block;
    f.results = vec!["u64".into()];
    true
}

fn from_word(e: &Expr) -> Option<String> {
    let Expr::Call(c) = bare(e) else { return None };
    if c.args.len() != 1 || text(&c.func) != "u64 :: from" {
        return None;
    }
    path_name(&c.args[0])
}

fn store(e: &Expr) -> Option<(String, String)> {
    let Expr::Binary(or) = bare(e) else {
        return None;
    };
    let Expr::Binary(shift) = bare(&or.right) else {
        return None;
    };
    if !matches!(or.op, BinOp::BitOr(_))
        || !matches!(shift.op, BinOp::Shl(_))
        || number(&shift.right) != Some(32)
    {
        return None;
    }
    Some((from_word(&or.left)?, from_word(&shift.left)?))
}

#[derive(Default)]
struct Exits(bool);

impl<'a> Visit<'a> for Exits {
    fn visit_expr(&mut self, e: &'a Expr) {
        if matches!(e, Expr::Return(_) | Expr::Try(_)) {
            self.0 = true;
        }
        visit::visit_expr(self, e);
    }

    fn visit_macro(&mut self, _: &'a syn::Macro) {
        self.0 = true;
    }
}

struct Taken<'a>(BTreeSet<String>, &'a BTreeSet<String>);

impl<'a> Visit<'a> for Taken<'_> {
    fn visit_ident(&mut self, i: &'a Ident) {
        self.0.insert(i.to_string().trim_start_matches("r#").into());
    }

    fn visit_member(&mut self, _: &'a syn::Member) {}
}

impl Taken<'_> {
    fn fresh(&mut self, stem: &Ident) -> Ident {
        let name = stem.to_string();
        let key = name.trim_start_matches("r#");
        if !self.1.contains(key) && self.0.insert(key.into()) {
            return stem.clone();
        }
        (2..)
            .map(|n| format_ident!("{stem}_{n}"))
            .find(|name| {
                let name = name.to_string();
                !self.1.contains(&name) && self.0.insert(name)
            })
            .unwrap()
    }
}

fn prefix(f: &Owned) -> usize {
    if f.context { 1 } else { f.owners }
}

type Pairs = BTreeMap<(String, String), usize>;
type Joins = BTreeMap<usize, Join>;

struct Join {
    field: Ident,
    /// The store to rewrite, or nothing if the words are only forwarded.
    store: Option<usize>,
}

/// Adjacent stack words, indexed by their position in an original call.
fn pairs(f: &Owned, raw: &syn::ItemFn) -> Pairs {
    let words: Vec<_> = raw
        .sig
        .inputs
        .iter()
        .filter_map(|input| {
            let syn::FnArg::Typed(t) = input else {
                return None;
            };
            let name = text(&t.pat);
            (name != "memory").then(|| {
                name.strip_prefix("arg_")
                    .and_then(|n| n.parse::<u32>().ok())
            })
        })
        .collect();
    let mut pairs = BTreeMap::new();
    for (at, pair) in words.windows(2).enumerate() {
        let [Some(lo), Some(hi)] = pair else { continue };
        if lo.checked_add(1) != Some(*hi) {
            continue;
        }
        let input = at + f.owners;
        if let Some([(low, lo), (high, hi)]) = f.inputs.get(input..input + 2)
            && lo == "u32"
            && hi == "u32"
        {
            pairs.insert((low.clone(), high.clone()), at + prefix(f));
        }
    }
    pairs
}

/// Adjacent stack words whose only uses are in one unconditional store.
fn stores(f: &Owned, pairs: &Pairs, types: &Types) -> Joins {
    let body = f.block.to_token_stream();
    let mut joined = BTreeMap::new();
    for (n, s) in f.block.stmts.iter().enumerate() {
        let mut exits = Exits::default();
        exits.visit_stmt(s);
        if exits.0 {
            break;
        }
        let Stmt::Expr(Expr::Assign(a), _) = s else {
            continue;
        };
        let Expr::Field(field) = bare(&a.left) else {
            continue;
        };
        let syn::Member::Named(field) = &field.member else {
            continue;
        };
        let Some(pair) = store(&a.right) else {
            continue;
        };
        let Some(&at) = pairs.get(&pair) else {
            continue;
        };
        if !wide_place(&a.left, types)
            || count(body.clone(), &pair.0) != 1
            || count(body.clone(), &pair.1) != 1
        {
            continue;
        }
        joined.insert(
            at,
            Join {
                field: field.clone(),
                store: Some(n),
            },
        );
    }
    joined
}

fn forwarded_call(e: &Expr) -> &Expr {
    match bare(e) {
        Expr::Return(r) if r.expr.is_some() => forwarded_call(r.expr.as_ref().unwrap()),
        Expr::Try(t) => forwarded_call(&t.expr),
        Expr::Call(c) if c.args.len() == 1 && path_name(&c.func).as_deref() == Some("Ok") => {
            forwarded_call(&c.args[0])
        }
        e => e,
    }
}

fn forwards(
    f: &Owned,
    pairs: &Pairs,
    joins: &BTreeMap<u32, Joins>,
    symbols: &BTreeMap<String, u32>,
) -> Joins {
    let e = match &f.block.stmts[..] {
        [Stmt::Expr(e, _)] => e,
        [Stmt::Expr(e @ Expr::Try(_), Some(_)), Stmt::Expr(ok, None)]
            if text(ok).replace(' ', "") == "Ok(())" =>
        {
            e
        }
        _ => return Joins::new(),
    };
    let call = forwarded_call(e);
    let Some(joined) = callee(call, symbols).and_then(|id| joins.get(&id)) else {
        return Joins::new();
    };
    let Expr::Call(c) = call else { unreachable!() };
    let body = f.block.to_token_stream();
    joined
        .iter()
        .filter_map(|(&at, join)| {
            let pair = (
                path_name(c.args.iter().nth(at)?)?,
                path_name(c.args.iter().nth(at + 1)?)?,
            );
            let &input = pairs.get(&pair)?;
            (count(body.clone(), &pair.0) == 1 && count(body.clone(), &pair.1) == 1).then(|| {
                (
                    input,
                    Join {
                        field: join.field.clone(),
                        store: None,
                    },
                )
            })
        })
        .collect()
}

pub(super) fn stem<'a>(low: &'a str, high: &str) -> Option<&'a str> {
    let low = low
        .strip_suffix("_low")
        .or_else(|| low.strip_suffix("_lo"))
        .or_else(|| low.strip_prefix("low_"))
        .unwrap_or(low);
    let high = high
        .strip_suffix("_high")
        .or_else(|| high.strip_suffix("_hi"))
        .or_else(|| high.strip_prefix("high_"))
        .unwrap_or(high);
    (low == high && !low.is_empty()).then_some(low)
}

fn arguments(
    f: &mut Owned,
    joins: &Joins,
    mut declared: Option<&mut Vec<Option<String>>>,
    reserved: &BTreeSet<String>,
) -> BTreeMap<(String, String), Ident> {
    let mut forwarded = BTreeMap::new();
    if joins.is_empty() {
        return forwarded;
    }
    let mut taken = Taken(
        f.inputs.iter().map(|(name, _)| name.clone()).collect(),
        reserved,
    );
    taken.visit_block(&f.block);
    let prefix = prefix(f);
    for (&n, join) in joins.iter().rev() {
        let at = n - prefix + f.owners;
        let (low, _) = &f.inputs[at];
        let (high, _) = &f.inputs[at + 1];
        let (lo, hi) = match declared.as_deref().and_then(|names| names.get(at..at + 2)) {
            Some([lo, hi]) => (lo.as_deref(), hi.as_deref()),
            _ => (None, None),
        };
        let ident = |name: &str| syn::parse_str::<Ident>(name).ok();
        let said = lo.zip(hi).and_then(|(lo, hi)| stem(lo, hi)).and_then(ident);
        let inferred = match (lo, hi) {
            (None, None) => stem(low, high).and_then(ident),
            _ => None,
        };
        let from = said.as_ref().or(inferred.as_ref()).unwrap_or(&join.field);
        taken.0.remove(low);
        taken.0.remove(high);
        let name = taken.fresh(from);
        taken.0.extend([low.clone(), high.clone()]);
        if let Some(n) = join.store {
            let Stmt::Expr(Expr::Assign(a), _) = &mut f.block.stmts[n] else {
                unreachable!()
            };
            a.right = parse_quote!(#name);
        } else {
            forwarded.insert((low.clone(), high.clone()), name.clone());
        }
        let aliases = [low.clone(), high.clone()];
        f.types.remove(&aliases[0]);
        f.types.remove(&aliases[1]);
        f.inputs.remove(at + 1);
        let name = name.to_string();
        f.inputs[at] = (name.clone(), "u64".into());
        f.wide_inputs.insert(name.clone(), aliases);
        f.types.insert(name, "u64".into());
        if let Some(names) = declared.as_mut()
            && at + 1 < names.len()
        {
            names.remove(at + 1);
            names[at] = said.map(|name| name.to_string());
        }
    }
    forwarded
}

struct Change {
    /// Position of the low word in calls before rewriting them.
    args: BTreeSet<usize>,
    /// A wide result, and whether it is inside Result.
    result: Option<bool>,
}

struct Calls<'a> {
    changes: &'a BTreeMap<u32, Change>,
    symbols: &'a BTreeMap<String, u32>,
    types: &'a Types,
    forwarded: &'a BTreeMap<(String, String), Ident>,
    word: Ident,
}

fn extend(e: &Expr, types: &Types) -> Expr {
    if type_of(e, types).as_deref() == Some("u32") {
        parse_quote!(u64::from(#e))
    } else {
        // The old parameter supplied the type for literals and other inferred values.
        parse_quote!(<u64 as From<u32>>::from(#e))
    }
}

impl VisitMut for Calls<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        visit_mut::visit_expr_mut(self, e);
        let Some(change) = callee(e, self.symbols).and_then(|id| self.changes.get(&id)) else {
            return;
        };
        let Expr::Call(c) = e else { unreachable!() };
        let whole = c.attrs.iter().any(|a| a.path().is_ident(FORWARDED));
        c.attrs.retain(|a| !a.path().is_ident(FORWARDED));
        if !change.args.is_empty() {
            let mut args = std::mem::take(&mut c.args).into_iter().enumerate();
            while let Some((at, low)) = args.next() {
                if change.args.contains(&at) {
                    let (_, high) = args.next().unwrap();
                    let forwarded = path_name(&low)
                        .zip(path_name(&high))
                        .and_then(|pair| self.forwarded.get(&pair));
                    let joined = match (forwarded, same_place(&low, &high, self.types)) {
                        (Some(name), _) => parse_quote!(#name),
                        (_, Some(place)) => place.clone(),
                        _ => {
                            let low = extend(&low, self.types);
                            let high = extend(&high, self.types);
                            parse_quote!(#low | (#high << 32))
                        }
                    };
                    c.args.push(joined);
                } else {
                    c.args.push(low);
                }
            }
        }
        if whole {
            return;
        }
        // Keep the tuple shape where the caller still uses either word.
        let word = &self.word;
        match change.result {
            Some(false) => {
                *e = parse_quote!({ let #word = #e; (#word as u32, (#word >> 32) as u32) })
            }
            Some(true) => *e = parse_quote!(#e.map(|#word| (#word as u32, (#word >> 32) as u32))),
            None => {}
        }
    }
}

pub(super) fn settle(
    group: &mut BTreeMap<u32, Owned>,
    symbols: &BTreeMap<String, u32>,
    raw: &BTreeMap<u32, syn::ItemFn>,
    edx_eax: &BTreeSet<u32>,
    declared: &mut Inputs,
    reserved: &BTreeSet<String>,
) {
    // A closure in a field has an interface of its own.
    let held: BTreeSet<_> = group
        .values()
        .flat_map(|f| {
            super::callbacks::kept(&f.block)
                .into_iter()
                .map(|(_, id)| id)
        })
        .collect();
    let pairs: BTreeMap<_, _> = group
        .iter()
        .filter(|(id, _)| !held.contains(*id))
        .map(|(&id, f)| (id, pairs(f, &raw[&id])))
        .collect();
    let mut joins = BTreeMap::new();
    let mut results = BTreeMap::new();
    for (&id, pairs) in &pairs {
        if pairs.is_empty() && !edx_eax.contains(&id) {
            continue;
        }
        let f = group.get_mut(&id).unwrap();
        let types = super::context::locals(f);
        if !pairs.is_empty() {
            let direct = stores(f, pairs, &types);
            if !direct.is_empty() {
                joins.insert(id, direct);
            }
        }
        if edx_eax.contains(&id) && result(f, &types, symbols, &results) {
            results.insert(id, f.stops);
        }
    }
    // Keep the original argument positions until every forwarding chain is known.
    loop {
        let mut changed = false;
        for (&id, pairs) in &pairs {
            let f = group.get_mut(&id).unwrap();
            if !pairs.is_empty() && !joins.contains_key(&id) {
                let forwarded = forwards(f, pairs, &joins, symbols);
                if !forwarded.is_empty() {
                    joins.insert(id, forwarded);
                    changed = true;
                }
            }
            if edx_eax.contains(&id) && !results.contains_key(&id) {
                let types = super::context::locals(f);
                if result(f, &types, symbols, &results) {
                    results.insert(id, f.stops);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    let mut changes = BTreeMap::new();
    let mut forwarded = BTreeMap::new();
    for (&id, f) in group.iter_mut() {
        let args = joins.get(&id).map_or_else(BTreeSet::new, |joins| {
            forwarded.insert(id, arguments(f, joins, declared.get_mut(&id), reserved));
            joins.keys().copied().collect()
        });
        let result = results.get(&id).copied();
        if !args.is_empty() || result.is_some() {
            changes.insert(id, Change { args, result });
        }
    }
    if changes.is_empty() {
        return;
    }
    let empty = BTreeMap::new();
    for (&id, f) in group.iter_mut() {
        let mut taken = Taken(
            f.inputs.iter().map(|(name, _)| name.clone()).collect(),
            reserved,
        );
        taken.visit_block(&f.block);
        Calls {
            changes: &changes,
            symbols,
            types: &super::context::locals(f),
            forwarded: forwarded.get(&id).unwrap_or(&empty),
            word: taken.fresh(&format_ident!("value")),
        }
        .visit_block_mut(&mut f.block);
    }
}

#[cfg(test)]
mod tests {
    use super::super::own::example;
    use super::*;

    fn getter(body: &str) -> Owned {
        let source = format!("fn get(p: &Pocket, ok: bool) {{ {body} }}");
        let mut f = example(&source, &[("p.serial", "u64"), ("p.other", "u64")]);
        f.answer = Answer::Word;
        f.results = vec!["u32".into(), "u32".into()];
        f
    }

    fn written(f: &Owned) -> String {
        text(&f.block).replace(' ', "")
    }

    #[test]
    fn a_wide_result_needs_both_halves_of_one_place_on_each_path() {
        let pair = "(p.serial as u32, (p.serial >> 32) as u32)";
        let mut f = getter(&format!(
            "if ok {{ {pair} }} else {{ (u32::MAX, u32::MAX) }}"
        ));
        let types = super::super::context::locals(&f);
        assert!(result(&mut f, &types, &BTreeMap::new(), &BTreeMap::new()));
        assert_eq!(f.results, ["u64"]);
        assert_eq!(written(&f), "{ifok{p.serial}else{u64::MAX}}");

        for wrong in [
            "(p.serial as u32, (p.other >> 32) as u32)",
            "(p.serial as u32, (p.serial >> 31) as u32)",
            "(p.serial as u32, u32::MAX)",
        ] {
            let mut f = getter(&format!("if !ok {{ return {wrong}; }} {pair}"));
            let types = super::super::context::locals(&f);
            let before = written(&f);
            assert!(!result(&mut f, &types, &BTreeMap::new(), &BTreeMap::new()));
            assert_eq!(f.results, ["u32", "u32"]);
            assert_eq!(written(&f), before);
        }
    }

    #[test]
    fn a_fallible_wide_result_keeps_its_error() {
        let mut f = getter(
            "if !ok { return Err(Outside::Tag); }
                            Ok((p.serial as u32, (p.serial >> 32) as u32))",
        );
        f.stops = true;
        let types = super::super::context::locals(&f);
        assert!(result(&mut f, &types, &BTreeMap::new(), &BTreeMap::new()));
        assert_eq!(written(&f), "{if!ok{returnErr(Outside::Tag);}Ok(p.serial)}");
        let mut call: Expr = parse_quote!(get(p, ok)?);
        Calls {
            changes: &[(
                1,
                Change {
                    args: BTreeSet::new(),
                    result: Some(true),
                },
            )]
            .into(),
            symbols: &[("get".into(), 1)].into(),
            types: &types,
            forwarded: &BTreeMap::new(),
            word: format_ident!("value"),
        }
        .visit_expr_mut(&mut call);
        assert_eq!(
            text(&call).replace(' ', ""),
            "get(p,ok).map(|value|(valueasu32,(value>>32)asu32))?"
        );
    }

    #[test]
    fn a_pair_requires_an_unconditional_store_and_adjacent_stack_words() {
        let store = "p.serial = u64::from(low) | (u64::from(high) << 32);";
        for (stack, body) in [
            ("arg_2", store.to_owned()),
            ("arg_3", store.to_owned()),
            ("edx", store.to_owned()),
            ("arg_2", format!("if low == 0 {{ return; }} {store}")),
            ("arg_2", format!("if low != 0 {{ {store} }}")),
            ("arg_2", format!("{store} p.tag = high;")),
        ] {
            let raw = syn::parse_str(&format!("fn set(ecx: u32, arg_1: u32, {stack}: u32) {{}}"))
                .unwrap();
            let source = format!("fn set(p: &mut Pocket, low: u32, high: u32) {{ {body} }}");
            let mut f = example(&source, &[("p.serial", "u64")]);
            let types = super::super::context::locals(&f);
            let expected = stack == "arg_2" && body == store;
            let joins = stores(&f, &pairs(&f, &raw), &types);
            let args: BTreeSet<_> = joins.keys().copied().collect();
            arguments(&mut f, &joins, None, &BTreeSet::new());
            assert_eq!(
                args,
                if expected {
                    [1].into()
                } else {
                    BTreeSet::new()
                }
            );
            if expected {
                assert_eq!(f.inputs[1], ("serial".into(), "u64".into()));
                assert_eq!(written(&f), "{p.serial=serial;}");
            } else {
                assert_eq!(f.inputs.len(), 3);
            }
        }
    }

    #[test]
    fn callers_keep_their_word_uses_after_the_call_changes() {
        let get = getter("if ok { (p.serial as u32, (p.serial >> 32) as u32) } else { (0, 0) }");
        let other = getter("(p.serial as u32, (p.serial >> 32) as u32)");
        let set = example(
            "fn set(p: &mut Pocket, low: u32, high: u32, tag: u32) {
                p.serial = u64::from(low) | (u64::from(high) << 32);
                p.tag = tag;
            }",
            &[("p.serial", "u64")],
        );
        let copy = example(
            "fn copy(p: &mut Pocket, q: &Pocket) {
                let (low, high) = get(q, true);
                set(p, low, high, 7);
                set(p, 0, 0x8000_0000, 1);
                set(p, q.serial as u32, (q.serial >> 32) as u32, 2);
            }",
            &[("q.serial", "u64")],
        );
        let mut group = BTreeMap::from([(1, get), (2, set), (3, copy), (4, other)]);
        let sources = [
            (1, "fn get(ecx: u32, arg_1: u32) -> (u32, u32) { (0, 0) }"),
            (2, "fn set(ecx: u32, arg_1: u32, arg_2: u32, arg_3: u32) {}"),
            (3, "fn copy(ecx: u32, arg_1: u32) {}"),
            (4, "fn peek(ecx: u32) -> (u32, u32) { (0, 0) }"),
        ];
        let raw: BTreeMap<u32, syn::ItemFn> = sources
            .into_iter()
            .map(|(id, source)| (id, syn::parse_str(source).unwrap()))
            .collect();
        let symbols = raw
            .iter()
            .map(|(&id, f)| (f.sig.ident.to_string(), id))
            .collect();
        settle(
            &mut group,
            &symbols,
            &raw,
            &[1].into(),
            &mut Inputs::new(),
            &BTreeSet::new(),
        );
        assert_eq!(group[&1].results, ["u64"]);
        assert_eq!(group[&4].results, ["u32", "u32"]);
        let caller = written(&group[&3]);
        assert_eq!(caller.matches("get(q,true)").count(), 1, "{caller}");
        assert!(caller.contains("(valueasu32,(value>>32)asu32)"), "{caller}");
        assert!(
            caller.contains(
                "set(p,<u64asFrom<u32>>::from(low)|(<u64asFrom<u32>>::from(high)<<32),7)"
            ),
            "{caller}"
        );
        assert!(
            caller.contains(
                "set(p,<u64asFrom<u32>>::from(0)|(<u64asFrom<u32>>::from(0x8000_0000)<<32),1)"
            ),
            "{caller}"
        );
        assert!(caller.contains("set(p,q.serial,2)"), "{caller}");
    }

    fn run(
        group: &mut BTreeMap<u32, Owned>,
        sources: &[(u32, &str)],
        wide: &[u32],
        names: &mut Inputs,
    ) {
        let raw: BTreeMap<u32, syn::ItemFn> = sources
            .iter()
            .map(|&(id, source)| (id, syn::parse_str(source).unwrap()))
            .collect();
        let symbols = raw
            .iter()
            .map(|(&id, f)| (f.sig.ident.to_string(), id))
            .collect();
        settle(
            group,
            &symbols,
            &raw,
            &wide.iter().copied().collect(),
            names,
            &BTreeSet::new(),
        );
    }

    #[test]
    fn both_declared_halves_give_a_wide_input_its_name() {
        for (lo, hi, name) in [
            ("ticket_low", "ticket_high", "ticket"),
            ("ticket_lo", "ticket_hi", "ticket"),
            ("low_ticket", "high_ticket", "ticket"),
            ("ticket_low", "other_high", "serial"),
        ] {
            let mut f = example(
                "fn put(p: &mut Pocket, low: u32, high: u32) {
                    p.serial = u64::from(low) | (u64::from(high) << 32);
                }",
                &[("p.serial", "u64")],
            );
            let raw = parse_quote!(
                fn put(ecx: u32, arg_1: u32, arg_2: u32) {}
            );
            let joins = stores(&f, &pairs(&f, &raw), &super::super::context::locals(&f));
            let mut names = vec![None, Some(lo.into()), Some(hi.into())];
            arguments(&mut f, &joins, Some(&mut names), &BTreeSet::new());
            assert_eq!(f.inputs[1].0, name);
            assert_eq!(f.wide_inputs[name], ["low", "high"]);
            assert_eq!(names, [None, (name != "serial").then(|| name.to_owned())]);
        }
    }

    #[test]
    fn a_generated_field_hears_the_whole_parameter_name() {
        let f = example(
            "fn put(p: &mut Pocket, low: u32, high: u32) {
                p.oxf0x = u64::from(low) | (u64::from(high) << 32);
            }",
            &[("p.oxf0x", "u64")],
        );
        let mut group = [(1, f)].into();
        let sources = [(1, "fn put(ecx: u32, arg_1: u32, arg_2: u32) {}")];
        let mut names = super::super::unnamed::Declared {
            inputs: [(
                1,
                vec![None, Some("ticket_low".into()), Some("ticket_high".into())],
            )]
            .into(),
            ..Default::default()
        };
        run(&mut group, &sources, &[], &mut names.inputs);
        let uses = super::super::unnamed::uses(&group, &BTreeMap::new(), &names);
        assert_eq!(uses[&0], BTreeSet::from([Some("ticket".to_owned())]));
    }

    #[test]
    fn two_wide_arguments_follow_the_owners_or_the_shared_context() {
        for (context, target, head) in [(false, "p", "log, p"), (true, "context.p", "context")] {
            let setter = format!("fn put(log: &Log, p: &mut Pocket, lo: u32, hi: u32, left: u32, right: u32, tag: u32) {{
                {target}.serial = u64::from(lo) | (u64::from(hi) << 32);
                {target}.other = u64::from(left) | (u64::from(right) << 32);
                check(tag)?;
                Ok(())
            }}");
            let serial = format!("{target}.serial");
            let other = format!("{target}.other");
            let mut set = example(&setter, &[(&serial, "u64"), (&other, "u64")]);
            set.owners = 2;
            set.context = context;
            set.stops = true;
            let caller = format!(
                "fn copy(log: &Log, p: &mut Pocket, a: u32, b: u32, c: u32, d: u32, tag: u32) {{
                put({head}, a, b, c, d, tag)?
            }}"
            );
            let forward = format!(
                "fn relay(log: &Log, p: &mut Pocket, a: u32, b: u32, c: u32, d: u32, tag: u32) {{
                    put({head}, a, b, c, d, tag)?;
                    Ok(())
                }}"
            );
            let mut relay = example(&forward, &[]);
            relay.owners = 2;
            relay.context = context;
            relay.stops = true;
            let mut group = [(1, set), (2, example(&caller, &[])), (3, relay)].into();
            let sources = [
                (
                    1,
                    "fn put(arg_1: u32, arg_2: u32, arg_3: u32, arg_4: u32, arg_5: u32) {}",
                ),
                (2, "fn copy() {}"),
                (
                    3,
                    "fn relay(arg_1: u32, arg_2: u32, arg_3: u32, arg_4: u32, arg_5: u32) {}",
                ),
            ];
            run(&mut group, &sources, &[], &mut Inputs::new());
            let set = &group[&1];
            assert!(set.stops);
            assert_eq!(
                &set.inputs[2..],
                &[
                    ("serial".into(), "u64".into()),
                    ("other".into(), "u64".into()),
                    ("tag".into(), "u32".into()),
                ]
            );
            assert_eq!(
                written(set),
                format!("{{{target}.serial=serial;{target}.other=other;check(tag)?;Ok(())}}")
            );
            let head = head.replace(' ', "");
            assert_eq!(
                written(&group[&2]),
                format!(
                    "{{put({head},u64::from(a)|(u64::from(b)<<32),u64::from(c)|(u64::from(d)<<32),tag)?}}"
                ),
            );
            assert_eq!(group[&3].inputs, set.inputs);
            assert_eq!(
                written(&group[&3]),
                format!("{{put({head},serial,other,tag)?;Ok(())}}")
            );
        }
    }

    #[test]
    fn a_stored_callback_keeps_its_inputs_and_results() {
        let mut f = getter(
            "p.serial = u64::from(low) | (u64::from(high) << 32);
                            (p.serial as u32, (p.serial >> 32) as u32)",
        );
        f.inputs[0].1 = "&mut Pocket".into();
        f.inputs
            .extend([("low".into(), "u32".into()), ("high".into(), "u32".into())]);
        let before = written(&f);
        let keep = example("fn keep() { use_callback(Held::Notify::E00000001); }", &[]);
        let mut group = [(1, f), (2, keep)].into();
        let sources = [
            (1, "fn get(ecx: u32, flag: u32, arg_1: u32, arg_2: u32) {}"),
            (2, "fn keep() {}"),
        ];
        run(&mut group, &sources, &[1], &mut Inputs::new());
        assert_eq!(written(&group[&1]), before);
        assert_eq!(group[&1].results, ["u32", "u32"]);
        assert_eq!(group[&1].inputs.len(), 4);
    }

    #[test]
    fn forwarding_chains_use_the_wide_value_end_to_end() {
        let mut outer = getter("Ok(bridge(p, ok, low, high)?)");
        let mut bridge = getter("exchange(p, ok, low, high)");
        let mut exchange = getter(
            "p.serial = u64::from(low) | (u64::from(high) << 32);
                                   Ok((p.serial as u32, (p.serial >> 32) as u32))",
        );
        for f in [&mut outer, &mut bridge, &mut exchange] {
            f.inputs[0].1 = "&mut Pocket".into();
            f.inputs
                .extend([("low".into(), "u32".into()), ("high".into(), "u32".into())]);
            f.stops = true;
        }
        let mut group = [(1, outer), (2, bridge), (3, exchange)].into();
        let sources = [
            (
                1,
                "fn outer(ecx: u32, flag: u32, arg_1: u32, arg_2: u32) {}",
            ),
            (
                2,
                "fn bridge(ecx: u32, flag: u32, arg_1: u32, arg_2: u32) {}",
            ),
            (
                3,
                "fn exchange(ecx: u32, flag: u32, arg_1: u32, arg_2: u32) {}",
            ),
        ];
        run(&mut group, &sources, &[1, 2, 3], &mut Inputs::new());
        for f in group.values() {
            assert_eq!(f.inputs[2], ("serial".into(), "u64".into()));
            assert_eq!(f.inputs.len(), 3);
            assert_eq!(f.results, ["u64"]);
        }
        assert_eq!(written(&group[&1]), "{Ok(bridge(p,ok,serial)?)}");
        assert_eq!(written(&group[&2]), "{exchange(p,ok,serial)}");
        assert_eq!(written(&group[&3]), "{p.serial=serial;Ok(p.serial)}");
    }
}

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
    stops: bool,
    fit: bool,
    /// Constant fallbacks alone give no evidence of a wide result.
    found: bool,
}

impl Ends<'_> {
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

fn result(f: &mut Owned, types: &Types) -> bool {
    if f.answer != Answer::Word || f.results != ["u32", "u32"] {
        return false;
    }
    let mut block = f.block.clone();
    let mut ends = Ends {
        types,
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

struct Taken(BTreeSet<String>);

impl<'a> Visit<'a> for Taken {
    fn visit_ident(&mut self, i: &'a Ident) {
        self.0.insert(i.to_string().trim_start_matches("r#").into());
    }

    fn visit_member(&mut self, _: &'a syn::Member) {}
}

impl Taken {
    fn fresh(&mut self, stem: &Ident) -> Ident {
        if self
            .0
            .insert(stem.to_string().trim_start_matches("r#").into())
        {
            return stem.clone();
        }
        (2..)
            .map(|n| format_ident!("{stem}_{n}"))
            .find(|name| self.0.insert(name.to_string()))
            .unwrap()
    }
}

/// Adjacent stack words whose only uses are in one unconditional store.
fn arguments(f: &mut Owned, raw: &syn::ItemFn, types: &Types) -> BTreeSet<usize> {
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
        let at = at + f.owners;
        if let Some([(low, lo), (high, hi)]) = f.inputs.get(at..at + 2)
            && lo == "u32"
            && hi == "u32"
        {
            pairs.insert((low.clone(), high.clone()), at);
        }
    }
    if pairs.is_empty() {
        return BTreeSet::new();
    }

    let body = f.block.to_token_stream();
    let mut taken = Taken(f.inputs.iter().map(|(name, _)| name.clone()).collect());
    taken.visit_block(&f.block);
    let mut joined = BTreeMap::new();
    for s in &mut f.block.stmts {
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
        taken.0.remove(&pair.0);
        taken.0.remove(&pair.1);
        let name = taken.fresh(field);
        a.right = parse_quote!(#name);
        joined.insert(at, name.to_string());
    }
    for (&at, name) in joined.iter().rev() {
        f.types.remove(&f.inputs[at].0);
        f.types.remove(&f.inputs.remove(at + 1).0);
        f.inputs[at] = (name.clone(), "u64".into());
        f.types.insert(name.clone(), "u64".into());
    }
    let prefix = if f.context { 1 } else { f.owners };
    joined.keys().map(|at| at - f.owners + prefix).collect()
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
        if !change.args.is_empty() {
            let mut args = std::mem::take(&mut c.args).into_iter().enumerate();
            while let Some((at, low)) = args.next() {
                if change.args.contains(&at) {
                    let (_, high) = args.next().unwrap();
                    let joined = match same_place(&low, &high, self.types) {
                        Some(place) => place.clone(),
                        None => {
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
    let mut changes = BTreeMap::new();
    for (&id, f) in group.iter_mut() {
        if held.contains(&id) {
            continue;
        }
        let types = super::context::locals(f);
        let args = arguments(f, &raw[&id], &types);
        let result = (edx_eax.contains(&id) && result(f, &types)).then_some(f.stops);
        if !args.is_empty() || result.is_some() {
            changes.insert(id, Change { args, result });
        }
    }
    if changes.is_empty() {
        return;
    }
    for f in group.values_mut() {
        let mut taken = Taken(f.inputs.iter().map(|(name, _)| name.clone()).collect());
        taken.visit_block(&f.block);
        Calls {
            changes: &changes,
            symbols,
            types: &super::context::locals(f),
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
        assert!(result(&mut f, &types));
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
            assert!(!result(&mut f, &types));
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
        assert!(result(&mut f, &types));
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
            let args = arguments(&mut f, &raw, &types);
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
        settle(&mut group, &symbols, &raw, &[1].into());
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
}

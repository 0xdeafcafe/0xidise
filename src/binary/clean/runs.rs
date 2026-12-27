//! Loops that copy or fill memory, as `rep movs` and `rep stos` lift to,
//! become one step. A run of words and the bytes left over become one too.
use super::flow::{count, names, text};
use super::surface::{bare, number, path_name};
use quote::ToTokens;
use std::collections::BTreeMap;
use syn::visit_mut::{self, VisitMut};
use syn::{Block, Expr, Pat, Stmt, parse_quote};

/// `memory.name(..)?` and its arguments.
fn access<'a>(e: &'a Expr, name: &str) -> Option<Vec<&'a Expr>> {
    let Expr::Try(t) = bare(e) else { return None };
    let Expr::MethodCall(m) = bare(&t.expr) else {
        return None;
    };
    (m.method == name && path_name(&m.receiver)? == "memory").then(|| m.args.iter().collect())
}

/// Without casts and `u32::from(..)`.
fn inner(e: &Expr) -> &Expr {
    match bare(e) {
        Expr::Cast(c) => inner(&c.expr),
        Expr::Call(c) if c.args.len() == 1 && text(&c.func).ends_with("from") => inner(&c.args[0]),
        e => e,
    }
}

/// `x.wrapping_add(n)` or `x.wrapping_sub(n)`, as the variable and `n`.
fn moved(e: &Expr) -> Option<(String, i64)> {
    let Expr::MethodCall(m) = bare(e) else {
        return None;
    };
    let n = i64::try_from(number(m.args.first()?)?).ok()?;
    let sign = match m.method.to_string().as_str() {
        "wrapping_add" => 1,
        "wrapping_sub" => -1,
        _ => return None,
    };
    Some((path_name(&m.receiver)?, sign * n))
}

struct Run {
    count: String,
    to: String,
    /// The variable it reads through, or the value it stores.
    from: Result<String, Expr>,
    width: u32,
}

/// The whole loop does nothing but copy or fill upwards.
fn run(s: &Stmt) -> Option<Run> {
    let Stmt::Expr(Expr::While(w), _) = s else {
        return None;
    };
    let Expr::Binary(b) = bare(&w.cond) else {
        return None;
    };
    if !matches!(b.op, syn::BinOp::Ne(_)) || number(&b.right) != Some(0) {
        return None;
    }
    let count = path_name(&b.left)?;
    let (read, write, step) = match &w.body.stmts[..] {
        [Stmt::Local(l), write, step] => (Some(l), write, step),
        [write, step] => (None, write, step),
        _ => return None,
    };
    let (Stmt::Expr(write, _), Stmt::Expr(Expr::Assign(step), _)) = (write, step) else {
        return None;
    };
    let write = access(write, "write")?;
    let [to, width, value] = write[..] else {
        return None;
    };
    let to = path_name(to)?;
    let width = u32::try_from(number(width)?).ok()?;
    let from = match read {
        Some(l) => {
            let Pat::Ident(p) = &l.pat else { return None };
            if path_name(inner(value))? != p.ident.to_string() {
                return None;
            }
            let init = match bare(&l.init.as_ref()?.expr) {
                Expr::Cast(c) => &*c.expr,
                e => e,
            };
            let read = access(init, "read")?;
            let [from, n] = read[..] else { return None };
            if number(n)? != u64::from(width) {
                return None;
            }
            Ok(path_name(from)?)
        }
        None => {
            // A value that never changes.
            let own = |x: &str| names(value, x);
            if own(&count) || own(&to) || own("memory") {
                return None;
            }
            Err(inner(value).clone())
        }
    };
    let (Expr::Tuple(l), Expr::Tuple(r)) = (&*step.left, &*step.right) else {
        return None;
    };
    let mut steps = BTreeMap::new();
    for (l, r) in l.elems.iter().zip(&r.elems) {
        let name = path_name(l)?;
        let (of, n) = moved(r)?;
        if of != name {
            return None;
        }
        steps.insert(name, n);
    }
    let mut wanted = BTreeMap::from([(count.clone(), -1), (to.clone(), i64::from(width))]);
    if let Ok(from) = &from {
        wanted.insert(from.clone(), i64::from(width));
    }
    (steps == wanted && wanted.len() == 2 + usize::from(from.is_ok())).then_some(Run {
        count,
        to,
        from,
        width,
    })
}

/// The number of bytes in `count` elements.
fn bytes(count: &Expr, width: u32) -> Expr {
    let shift = width.trailing_zeros();
    if shift == 0 {
        return count.clone();
    }
    if let Some(n) = number(count) {
        let n = (n as u32).wrapping_mul(width);
        return syn::parse_str(&format!("{n}u32")).unwrap();
    }
    if let Expr::Binary(b) = bare(count)
        && matches!(b.op, syn::BinOp::Shr(_))
        && number(&b.right) == Some(u64::from(shift))
    {
        let (all, mask) = (&b.left, u32::MAX << shift);
        let mask: Expr = syn::parse_str(&format!("{mask}u32")).unwrap();
        return parse_quote!((#all & #mask));
    }
    let width: Expr = syn::parse_str(&format!("{width}u32")).unwrap();
    parse_quote!(#count.wrapping_mul(#width))
}

/// `all & mask`.
fn masked(e: &Expr) -> Option<(&Expr, u32)> {
    match bare(e) {
        Expr::Binary(b) if matches!(b.op, syn::BinOp::BitAnd(_)) => {
            Some((&b.left, number(&b.right)? as u32))
        }
        _ => None,
    }
}

fn binding(s: &Stmt) -> Option<(String, &Expr)> {
    let Stmt::Local(l) = s else { return None };
    let Pat::Ident(p) = &l.pat else { return None };
    Some((p.ident.to_string(), &l.init.as_ref()?.expr))
}

/// Replace the loop at `at` and the variables it starts with.
fn collapse(stmts: &mut Vec<Stmt>, at: usize) -> bool {
    let Some(run) = run(&stmts[at]) else {
        return false;
    };
    let wanted = 2 + usize::from(run.from.is_ok());
    let Some(first) = at.checked_sub(wanted) else {
        return false;
    };
    let starts: BTreeMap<_, _> = stmts[first..at].iter().filter_map(binding).collect();
    let mine = |name: &String| starts.get(name).map(|e| (*e).clone());
    let (Some(count), Some(to)) = (mine(&run.count), mine(&run.to)) else {
        return false;
    };
    // None of them may start from another.
    let own = starts.keys().any(|x| starts.values().any(|e| names(*e, x)));
    if own || starts.len() != wanted {
        return false;
    }
    let n = bytes(&count, run.width);
    let end = |name: &str, from: &Expr| -> Stmt {
        let x = syn::Ident::new(name, proc_macro2::Span::call_site());
        parse_quote!(let #x = #from.wrapping_add(#n);)
    };
    let mut out: Vec<Stmt> = Vec::new();
    match &run.from {
        Ok(from) => {
            let Some(source) = mine(from) else {
                return false;
            };
            out.push(parse_quote!(memory.copy(#to, #source, #n)?;));
            out.push(end(from, &source));
        }
        Err(value) => {
            // The same byte over and over is the only wide value that a
            // run of bytes can finish.
            if number(value) != Some(0) && run.width != 1 {
                return false;
            }
            out.push(parse_quote!(memory.fill(#to, #value, #n)?;));
        }
    }
    out.push(end(&run.to, &to));
    let left = syn::Ident::new(&run.count, proc_macro2::Span::call_site());
    out.push(parse_quote!(let #left = 0u32;));
    stmts.splice(first..=at, out);
    true
}

/// A run of `n & !3` bytes and one of `n & 3` right after it.
fn join(stmts: &mut Vec<Stmt>, at: usize) -> bool {
    let parts = |s: &Stmt, name: &str| -> Option<[Expr; 3]> {
        let Stmt::Expr(e, _) = s else { return None };
        let args: Vec<_> = access(e, name)?.into_iter().cloned().collect();
        args.try_into().ok()
    };
    for name in ["copy", "fill"] {
        let Some([to, from, n]) = parts(&stmts[at], name) else {
            continue;
        };
        let Some((all, mask)) = masked(&n) else {
            continue;
        };
        // Only variables lie in between.
        let mut next = at + 1;
        let mut ends = BTreeMap::new();
        while let Some((x, e)) = stmts.get(next).and_then(binding) {
            ends.insert(x, text(e));
            next += 1;
        }
        let Some([to_2, from_2, n_2]) = stmts.get(next).and_then(|s| parts(s, name)) else {
            continue;
        };
        let rest = masked(&n_2).is_some_and(|(e, m)| text(e) == text(all) && m == !mask);
        let follows = |second: &Expr, first: &Expr| {
            let end: Expr = parse_quote!(#first.wrapping_add(#n));
            path_name(second).and_then(|x| ends.get(&x).cloned()) == Some(text(&end))
        };
        let source = match name {
            "copy" => follows(&from_2, &from),
            _ => match (number(&from_2), number(&from)) {
                (Some(a), Some(b)) => a == b,
                _ => text(&from_2) == text(&from),
            },
        };
        if !rest || !follows(&to_2, &to) || !source {
            continue;
        }
        let name = syn::Ident::new(name, proc_macro2::Span::call_site());
        let all = all.clone();
        stmts[at] = parse_quote!(memory.#name(#to, #from, #all)?;);
        stmts.remove(next);
        return true;
    }
    false
}

/// Whether a statement binds a name that nothing reads.
fn unread(f: &Block, name: &str) -> bool {
    count(f.to_token_stream(), name) == 1
}

/// Rewrite every such loop. Returns whether there was one.
pub(super) fn settle(b: &mut Block) -> bool {
    struct Find(Vec<String>);
    impl VisitMut for Find {
        fn visit_block_mut(&mut self, b: &mut Block) {
            visit_mut::visit_block_mut(self, b);
            let mut at = 0;
            while at < b.stmts.len() {
                let first = at.saturating_sub(3);
                let before: Vec<_> = b.stmts[first..at].iter().filter_map(binding).collect();
                let before: Vec<_> = before.into_iter().map(|(x, _)| x).collect();
                if collapse(&mut b.stmts, at) {
                    self.0.extend(before);
                }
                at += 1;
            }
            for at in (0..b.stmts.len()).rev() {
                if at < b.stmts.len() {
                    join(&mut b.stmts, at);
                }
            }
        }
    }
    let mut find = Find(Vec::new());
    find.visit_block_mut(b);
    let found = !find.0.is_empty();
    // Where a run ended matters only to code that goes on from there.
    struct Drop<'a>(&'a str);
    impl VisitMut for Drop<'_> {
        fn visit_block_mut(&mut self, b: &mut Block) {
            visit_mut::visit_block_mut(self, b);
            b.stmts
                .retain(|s| binding(s).is_none_or(|(x, _)| x != self.0));
        }
    }
    loop {
        let before = find.0.len();
        for name in std::mem::take(&mut find.0) {
            if unread(b, &name) {
                Drop(&name).visit_block_mut(b);
            } else {
                find.0.push(name);
            }
        }
        if find.0.len() == before {
            return found;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn settled(source: &str) -> String {
        let mut b: Block = syn::parse_str(source).unwrap();
        settle(&mut b);
        text(&b)
    }

    fn expected(source: &str) -> String {
        text(&syn::parse_str::<Block>(source).unwrap())
    }

    const WORDS: &str = "
        let mut remaining = n >> 2;
        let mut source = from;
        let mut destination = to;
        while remaining != 0u32 {
            let word = memory.read(source, 4)?;
            memory.write(destination, 4, word)?;
            (remaining, source, destination) = (remaining.wrapping_sub(1),
                source.wrapping_add(4), destination.wrapping_add(4));
        }";

    #[test]
    fn words_and_the_bytes_left_over_are_one_copy() {
        let bytes = "
            let mut remaining_2 = n & 3u32;
            let mut source_2 = source;
            let mut destination_2 = destination;
            while remaining_2 != 0u32 {
                let byte = memory.read(source_2, 1)? as u8;
                memory.write(destination_2, 1, u32::from(byte))?;
                (remaining_2, source_2, destination_2) = (remaining_2.wrapping_sub(1),
                    source_2.wrapping_add(1), destination_2.wrapping_add(1));
            }";
        let out = settled(&format!("{{ {WORDS} {bytes} Ok(n) }}"));
        assert_eq!(out, expected("{ memory.copy(to, from, n)?; Ok(n) }"));
    }

    #[test]
    fn a_copy_keeps_the_end_that_something_reads() {
        let out = settled(&format!("{{ {WORDS} Ok(source) }}"));
        let want = "{ memory.copy(to, from, (n & 4294967292u32))?;
            let source = from.wrapping_add((n & 4294967292u32)); Ok(source) }";
        assert_eq!(out, expected(want));
    }

    #[test]
    fn a_loop_with_another_step_stays() {
        let source = format!("{{ {WORDS} Ok(n) }}")
            .replace("source.wrapping_add(4)", "source.wrapping_add(8)");
        assert_eq!(settled(&source), expected(&source));
    }

    #[test]
    fn zeroes_are_a_fill() {
        let source = "{ let mut remaining = 5u32; let mut destination = to;
            while remaining != 0u32 {
                memory.write(destination, 4, 0u32)?;
                (remaining, destination) =
                    (remaining.wrapping_sub(1), destination.wrapping_add(4));
            } Ok(0u32) }";
        assert_eq!(
            settled(source),
            expected("{ memory.fill(to, 0u32, 20u32)?; Ok(0u32) }")
        );
    }
}

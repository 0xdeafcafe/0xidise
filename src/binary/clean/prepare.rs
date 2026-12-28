//! What the lifted code writes in a way of its own, before anything is bound.
use super::flow::{count, text};
use super::surface::{bare, ident, number, path_name};
use quote::ToTokens;
use syn::visit::Visit;
use syn::visit_mut::{self, VisitMut};
use syn::{Block, Expr, Pat, Stmt, parse_quote};

/// A function that only reads takes a closure. Give it the memory instead,
/// as every other function has.
pub(super) fn memory(f: &mut syn::ItemFn) {
    let mut found = false;
    for a in &mut f.sig.inputs {
        let syn::FnArg::Typed(t) = a else { continue };
        let reads = matches!(&*t.pat, Pat::Ident(p) if p.ident == "read");
        if reads && text(&t.ty).contains("FnMut") {
            *a = parse_quote!(memory: &mut dyn Memory<Error = ()>);
            found = true;
        }
    }
    struct Rewrite(bool);
    impl VisitMut for Rewrite {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            if let Expr::Reference(r) = e
                && let Expr::Closure(c) = bare(&r.expr)
                && is_reader(c)
            {
                *e = parse_quote!(memory);
                return;
            }
            visit_mut::visit_expr_mut(self, e);
            match e {
                Expr::Closure(c) if is_reader(c) => *e = parse_quote!(memory),
                Expr::Call(c) if self.0 && path_name(&c.func).as_deref() == Some("read") => {
                    let args = &c.args;
                    *e = parse_quote!(memory.read(#args));
                }
                Expr::Reference(r) if self.0 && path_name(&r.expr).as_deref() == Some("memory") => {
                    *e = parse_quote!(memory);
                }
                Expr::Path(_) if self.0 && path_name(e).as_deref() == Some("read") => {
                    *e = parse_quote!(memory);
                }
                _ => {}
            }
        }
        fn visit_expr_call_mut(&mut self, c: &mut syn::ExprCall) {
            // The name called is not an argument.
            c.args.iter_mut().for_each(|a| self.visit_expr_mut(a));
        }
    }
    Rewrite(found).visit_block_mut(&mut f.block);
    // A read handed on as it is, like every other result.
    if let Some(Stmt::Expr(e, None)) = f.block.stmts.last_mut()
        && let Expr::MethodCall(m) = &*e
        && m.method == "read"
        && path_name(&m.receiver).as_deref() == Some("memory")
    {
        *e = parse_quote!(Ok(#e?));
    }
}

/// `|a, w| memory.read(a, w)`.
fn is_reader(c: &syn::ExprClosure) -> bool {
    let Expr::MethodCall(m) = bare(&c.body) else {
        return false;
    };
    let inputs: Vec<_> = c.inputs.iter().map(text).collect();
    let args: Vec<_> = m.args.iter().map(text).collect();
    m.method == "read" && path_name(&m.receiver).as_deref() == Some("memory") && inputs == args
}

/// One arm of a `match` on a word, as a test of that word.
fn arm(x: &Expr, p: &Pat) -> Option<Expr> {
    match p {
        Pat::Lit(l) => Some(parse_quote!(#x == #l)),
        Pat::Path(c) => Some(parse_quote!(#x == #c)),
        Pat::Range(r) if matches!(r.limits, syn::RangeLimits::Closed(_)) => {
            let (low, high) = (r.start.as_ref()?, r.end.as_ref()?);
            Some(parse_quote!(#x >= #low && #x <= #high))
        }
        Pat::Or(o) => {
            let mut tests = Vec::new();
            for p in &o.cases {
                tests.push(arm(x, p)?);
            }
            Some(parse_quote!(#(#tests)||*))
        }
        _ => None,
    }
}

/// A `match` on a word is a chain of tests, which is what gets bound. The
/// lifted code writes one for a jump table and for a run of compares.
pub(super) fn matches(b: &mut Block) {
    struct Chain;
    impl VisitMut for Chain {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            visit_mut::visit_expr_mut(self, e);
            let Expr::Match(m) = &*e else { return };
            let x = &*m.expr;
            let Some((last, tests)) = m.arms.split_last() else {
                return;
            };
            if path_name(x).is_none() || !matches!(last.pat, Pat::Wild(_)) {
                return;
            }
            let body = |a: &syn::Arm| -> Block {
                match &*a.body {
                    Expr::Block(b) if b.label.is_none() => b.block.clone(),
                    e => parse_quote!({ #e }),
                }
            };
            let other = body(last);
            let mut rest: Option<Expr> = (!other.stmts.is_empty()).then(|| parse_quote!(#other));
            for a in tests.iter().rev() {
                let Some(test) = arm(x, &a.pat) else { return };
                let then = body(a);
                rest = Some(match rest {
                    Some(other) => parse_quote!(if #test #then else #other),
                    None => parse_quote!(if #test #then),
                });
            }
            if let Some(chain) = rest {
                *e = chain;
            }
        }
    }
    Chain.visit_block_mut(b);
}

/// The high part of a register, kept while its low byte is set, is written
/// where it is used. What reads only the low byte then sees that at once.
pub(super) fn masks(b: &mut Block) {
    struct Changed(std::collections::BTreeSet<String>);
    impl<'a> Visit<'a> for Changed {
        fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
            if p.mutability.is_some() {
                self.0.insert(p.ident.to_string());
            }
        }
        fn visit_expr_assign(&mut self, a: &'a syn::ExprAssign) {
            match bare(&a.left) {
                Expr::Tuple(t) => self.0.extend(t.elems.iter().filter_map(path_name)),
                e => self.0.extend(path_name(e)),
            }
            syn::visit::visit_expr_assign(self, a);
        }
    }
    struct Put<'a>(&'a str, &'a Expr);
    impl VisitMut for Put<'_> {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            if path_name(e).as_deref() == Some(self.0) {
                let value = self.1;
                *e = parse_quote!((#value));
                return;
            }
            visit_mut::visit_expr_mut(self, e);
        }
    }
    struct Masks<'a>(&'a std::collections::BTreeSet<String>);
    impl VisitMut for Masks<'_> {
        fn visit_block_mut(&mut self, b: &mut Block) {
            let mut at = 0;
            while at < b.stmts.len() {
                let high = match &b.stmts[at] {
                    Stmt::Local(l) => match (&l.pat, &l.init) {
                        (Pat::Ident(p), Some(init)) if p.mutability.is_none() => {
                            Some((p.ident.to_string(), (*init.expr).clone()))
                        }
                        _ => None,
                    },
                    _ => None,
                };
                let high = high.filter(|(_, e)| match bare(e) {
                    Expr::Binary(m) if matches!(m.op, syn::BinOp::BitAnd(_)) => {
                        path_name(&m.left).is_some_and(|x| !self.0.contains(&x))
                            && number(&m.right).is_some_and(|n| n & 0xff == 0)
                    }
                    _ => false,
                });
                match high {
                    Some((name, value)) => {
                        b.stmts.remove(at);
                        for s in &mut b.stmts[at..] {
                            Put(&name, &value).visit_stmt_mut(s);
                        }
                    }
                    None => at += 1,
                }
            }
            visit_mut::visit_block_mut(self, b);
        }
    }
    let mut changed = Changed(std::collections::BTreeSet::new());
    changed.visit_block(b);
    Masks(&changed.0).visit_block_mut(b);
}

/// The dividend and the divisor, if the division cannot fail.
fn division(e: &Expr) -> Option<(Expr, u32, bool)> {
    let Expr::Try(t) = bare(e) else { return None };
    let Expr::Call(c) = bare(&t.expr) else {
        return None;
    };
    let name = text(&c.func).replace(' ', "");
    let (_, name) = name.rsplit_once("DivideError::")?;
    let args: Vec<_> = c.args.iter().collect();
    let [high, low, by] = args[..] else {
        return None;
    };
    let by = number(by)? as u32;
    let wide = match name {
        "unsigned" => by != 0 && number(high) == Some(0),
        // The high word is only the sign of the low one.
        "signed" => {
            let sign: Expr = parse_quote!((((#low) as i32) >> 31) as u32);
            let same = |e: &Expr| text(e).replace(['(', ')', ' '], "");
            by != 0 && by != u32::MAX && same(high) == same(&sign)
        }
        _ => return None,
    };
    wide.then(|| (low.clone(), by, name == "signed"))
}

/// Divisions by a constant, which come as one word with the remainder above
/// the quotient.
pub(super) fn divisions(b: &mut Block) {
    struct Find(Vec<String>);
    impl<'a> Visit<'a> for Find {
        fn visit_local(&mut self, l: &'a syn::Local) {
            if let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init)
                && division(&init.expr).is_some()
            {
                self.0.push(p.ident.to_string());
            }
            syn::visit::visit_local(self, l);
        }
    }
    struct Parts<'a> {
        name: &'a str,
        quotient: usize,
        remainder: usize,
    }
    impl VisitMut for Parts<'_> {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            if let Expr::Cast(c) = &*e
                && text(&c.ty) == "u32"
            {
                let shifted = match bare(&c.expr) {
                    Expr::Binary(b) if matches!(b.op, syn::BinOp::Shr(_)) => (number(&b.right)
                        == Some(32))
                    .then(|| path_name(&b.left))
                    .flatten(),
                    _ => None,
                };
                let part = if path_name(&c.expr).as_deref() == Some(self.name) {
                    self.quotient += 1;
                    "quotient"
                } else if shifted.as_deref() == Some(self.name) {
                    self.remainder += 1;
                    "remainder"
                } else {
                    return visit_mut::visit_expr_mut(self, e);
                };
                let x = ident(&format!("{}_{part}", self.name));
                *e = parse_quote!(#x);
                return;
            }
            visit_mut::visit_expr_mut(self, e);
        }
    }
    struct Split<'a>(&'a Parts<'a>);
    impl VisitMut for Split<'_> {
        fn visit_block_mut(&mut self, b: &mut Block) {
            visit_mut::visit_block_mut(self, b);
            let own = |s: &Stmt| matches!(s, Stmt::Local(l) if matches!(&l.pat, Pat::Ident(p) if p.ident == self.0.name));
            let Some(at) = b.stmts.iter().position(own) else {
                return;
            };
            let Stmt::Local(l) = &b.stmts[at] else { return };
            let init = l.init.as_ref().and_then(|i| division(&i.expr));
            let Some((low, by, signed)) = init else {
                return;
            };
            let mut out: Vec<Stmt> = Vec::new();
            let parts = [
                (self.0.quotient, "quotient", "/"),
                (self.0.remainder, "remainder", "%"),
            ];
            for (uses, part, op) in parts {
                if uses == 0 {
                    continue;
                }
                let x = ident(&format!("{}_{part}", self.0.name));
                let op: syn::BinOp = syn::parse_str(op).unwrap();
                out.push(if signed {
                    let by: Expr = syn::parse_str(&format!("({}i32)", by as i32)).unwrap();
                    parse_quote!(let #x = (((#low) as i32) #op #by) as u32;)
                } else {
                    let by: Expr = syn::parse_str(&format!("{by}u32")).unwrap();
                    parse_quote!(let #x = (#low) #op #by;)
                });
            }
            b.stmts.splice(at..=at, out);
        }
    }
    let mut find = Find(Vec::new());
    find.visit_block(b);
    for name in find.0 {
        let mut parts = Parts {
            name: &name,
            quotient: 0,
            remainder: 0,
        };
        let mut new = b.clone();
        parts.visit_block_mut(&mut new);
        // Anything else done with the word needs the word.
        if count(new.to_token_stream(), &name) == 1 {
            Split(&parts).visit_block_mut(&mut new);
            *b = new;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn same(b: &Block, want: &str) {
        assert_eq!(text(b), text(&syn::parse_str::<Block>(want).unwrap()));
    }

    #[test]
    fn a_division_by_a_constant_is_plain() {
        let mut b = parse_quote!({
            let q = DivideError::unsigned(0u32, x, 0xfff1_u32)?;
            let rest = (q >> 32) as u32;
            Ok(rest)
        });
        divisions(&mut b);
        same(
            &b,
            "{ let q_remainder = (x) % 65521u32; let rest = q_remainder; Ok(rest) }",
        );
        let mut b = parse_quote!({
            let q = DivideError::signed(((x as i32) >> 31) as u32, x, 5u32)?;
            Ok(q as u32)
        });
        divisions(&mut b);
        same(
            &b,
            "{ let q_quotient = (((x) as i32) / (5i32)) as u32; Ok(q_quotient) }",
        );
    }

    #[test]
    fn a_division_that_can_fail_stays() {
        let source = "{ let q = DivideError::unsigned(high, x, 3u32)?;
            let p = DivideError::unsigned(0u32, x, y)?;
            let r = DivideError::signed(((x as i32) >> 31) as u32, x, 4294967295u32)?;
            Ok((q as u32, p as u32, r as u32)) }";
        let mut b: Block = syn::parse_str(source).unwrap();
        divisions(&mut b);
        same(&b, source);
    }

    #[test]
    fn a_match_on_a_word_becomes_tests() {
        let mut b: Block = parse_quote!({
            match word {
                5u32..=8u32 => {
                    memory.write(a, 4, 1u32)?;
                    Ok(1u32)
                }
                2u32 | u32::MAX => Ok(2u32),
                _ => Ok(0u32),
            }
        });
        matches(&mut b);
        same(
            &b,
            "{ if word >= 5u32 && word <= 8u32 { memory.write(a, 4, 1u32)?; Ok(1u32) }
               else if word == 2u32 || word == u32::MAX { Ok(2u32) } else { Ok(0u32) } }",
        );
        // Nothing to do in the last arm: no `else`.
        let mut b: Block = parse_quote!({
            match word {
                1u32 => {
                    f();
                }
                _ => {}
            }
        });
        matches(&mut b);
        same(
            &b,
            "{ if word == 1u32 { f(); } }",
        );
    }

    #[test]
    fn a_reader_takes_the_memory() {
        let mut f: syn::ItemFn = parse_quote!(
            fn f<E>(a: u32, mut read: impl FnMut(u32, u8) -> Result<u32, E>) -> Result<u32, E> {
                let word = read(a, 4)?;
                g(word, |a, w| memory.read(a, w))?;
                h(word, &mut read)
            }
        );
        memory(&mut f);
        same(
            &f.block,
            "{ let word = memory.read(a, 4)?; g(word, memory)?; h(word, memory) }",
        );
        assert!(text(&f.sig).contains("memory : & mut dyn Memory"));
        let mut f: syn::ItemFn = parse_quote!(
            fn f<E>(mut read: impl FnMut(u32, u8) -> Result<u32, E>) -> Result<u32, E> {
                read(16u32, 4)
            }
        );
        memory(&mut f);
        same(&f.block, "{ Ok(memory.read(16u32, 4)?) }");
    }
}

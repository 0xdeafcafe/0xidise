//! Fields that hold a function, and the tables of functions in memory. The
//! rewrite of the calls ([crate::binary::methods::held]) left marked accesses.
use super::{Place, Sum, Walk, ident, number, parse_quote, path_name, text};
use crate::binary::clean::callbacks;
use crate::binary::methods::held::{ARGUMENT, split};
use syn::{BinOp, Expr, Stmt};

impl Walk<'_> {
    /// Whether this is a word in a table of functions that the program can
    /// write. Only a call may use it, and that has the index.
    pub(super) fn in_table(&self, sum: &Sum, width: u32) -> bool {
        let here = |t: &crate::binary::methods::held::Table| t.holds(sum.constant);
        width == 4 && self.tables.dispatch.iter().any(here) && !self.address(sum)
    }

    /// The part of a call through a field that an access stands for, and the
    /// address of the field.
    pub(super) fn marked(&self, sum: &Sum) -> Option<(u32, Sum)> {
        if self.tables.callbacks.is_empty() {
            return None;
        }
        let (mark, constant) = split(sum.constant)?;
        let terms = sum.terms.clone();
        Some((mark, Sum { constant, terms }))
    }

    /// An argument of such a call, or the call itself.
    pub(super) fn through(&mut self, mark: u32, field: Sum, value: &Expr) -> Vec<Stmt> {
        if mark == ARGUMENT {
            let value = self.expr(value.clone());
            self.pushed.push(value);
            return Vec::new();
        }
        let args = std::mem::take(&mut self.pushed);
        let place = match self.place(field, Some(4)) {
            Ok(place) => place,
            Err(why) => {
                self.fail(why);
                return Vec::new();
            }
        };
        let all = self.tables.callbacks;
        let path = &place.path;
        let Some(c) = place.function.as_ref().and_then(|name| all.named(name)) else {
            self.fail(format!("calls through a pointer: {}", text(path)));
            return Vec::new();
        };
        if args.len() != c.signature.words() as usize {
            let (n, owner, field) = (args.len(), &c.owner, &c.field);
            self.fail(format!(
                "passes {n} words to the function in {owner}.{field}"
            ));
            return Vec::new();
        }
        self.touch(&place.root, true);
        let name = ident(&c.name);
        let call: Expr = parse_quote!(#path.as_mut().ok_or(Outside::Tag)?.#name(#(#args),*));
        self.returned = None;
        if !c.signature.result {
            return vec![parse_quote!(#call;)];
        }
        self.calls += 1;
        let result = ident(&format!("{}_{}", c.name, self.calls));
        self.returned = Some(result.clone());
        vec![parse_quote!(let #result = #call;)]
    }

    /// Store a function in a field: none, or one of the group.
    pub(super) fn keep(&mut self, place: &Place, interface: &str, value: &Expr) -> Vec<Stmt> {
        let Some(c) = self.tables.callbacks.named(interface) else {
            return Vec::new();
        };
        let (path, field) = (&place.path, format!("{}.{}", c.owner, c.field));
        self.touch(&place.root, true);
        let sum = self.linear(value);
        if !sum.terms.is_empty() {
            self.fail(format!("sets the function in {field} to something unknown"));
            return Vec::new();
        }
        let id = sum.constant;
        if id == 0 {
            return vec![parse_quote!(#path = None;)];
        }
        if !self.signatures.contains_key(&id) {
            self.fail(format!(
                "sets the function in {field} to {id:08x}, which is not in the group"
            ));
            return Vec::new();
        }
        // Whoever calls it later can read all that it returns.
        self.next.called.insert(id);
        self.next.kept.insert(id);
        self.next.wide.insert(id);
        let function = callbacks::store(c, id);
        vec![parse_quote!(#path = Some(#function);)]
    }

    /// `f == 0` or `f != 0` for the function in a field.
    pub(super) fn held(&mut self, e: &Expr) -> Option<Expr> {
        let Expr::Binary(b) = e else { return None };
        let none = match b.op {
            BinOp::Eq(_) => true,
            BinOp::Ne(_) => false,
            _ => return None,
        };
        if self.tables.callbacks.is_empty() || number(&b.right) != Some(0) {
            return None;
        }
        if let Some(name) = path_name(&b.left) {
            // The variable already says whether there is one.
            let known = self.vars.get(&name)?.function == Some(true);
            return known.then(|| e.clone());
        }
        let (address, width) = Self::read(&b.left)?;
        let sum = self.linear(address);
        let place = self.place(sum, Some(width)).ok()?;
        place.function.as_ref()?;
        self.touch(&place.root, false);
        let path = &place.path;
        Some(match none {
            true => parse_quote!(#path.is_none()),
            false => parse_quote!(#path.is_some()),
        })
    }
}

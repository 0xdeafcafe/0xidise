//! A pointer that steps through a row becomes the row and a count of steps.
//! What was computed from a variable is lost once the variable changes.
use super::{Outcome, Sum, Var, Walk, ident, number, parse_quote, path_name};
use crate::binary::clean::flow::names;
use std::collections::BTreeSet;
use syn::visit::Visit;
use syn::{BinOp, Block, Expr, Stmt};

fn gcd(a: u32, b: u32) -> u32 {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// The variables that a block assigns.
pub(super) fn assigned(b: &Block) -> BTreeSet<String> {
    struct Find(BTreeSet<String>);
    impl<'a> Visit<'a> for Find {
        fn visit_expr_assign(&mut self, a: &'a syn::ExprAssign) {
            match &*a.left {
                Expr::Tuple(t) => self.0.extend(t.elems.iter().filter_map(path_name)),
                e => self.0.extend(path_name(e)),
            }
        }
    }
    let mut find = Find(BTreeSet::new());
    find.visit_block(b);
    find.0
}

impl Sum {
    /// All of it as a word.
    pub(super) fn word(&self) -> Expr {
        let literal = |n: u32| -> Expr { syn::parse_str(&format!("{n}u32")).unwrap() };
        let mut out: Option<Expr> = None;
        for (n, _, e) in &self.terms {
            let (n, less) = match *n as i32 {
                n if n < 0 && out.is_some() => (n.unsigned_abs(), true),
                n => (n as u32, false),
            };
            let by = literal(n);
            let part: Expr = if n == 1 {
                e.clone()
            } else {
                parse_quote!(#e.wrapping_mul(#by))
            };
            out = Some(match out {
                None => part,
                Some(sum) if less => parse_quote!(#sum.wrapping_sub(#part)),
                Some(sum) => parse_quote!(#sum.wrapping_add(#part)),
            });
        }
        let constant = self.constant as i32;
        let by = literal(constant.unsigned_abs());
        match out {
            None => literal(self.constant),
            Some(sum) if constant == 0 => sum,
            Some(sum) if constant < 0 => parse_quote!(#sum.wrapping_sub(#by)),
            Some(sum) => parse_quote!(#sum.wrapping_add(#by)),
        }
    }

    /// The largest number that divides every part.
    fn stride(&self) -> u32 {
        let parts = self.terms.iter().map(|t| t.0);
        parts.fold((self.constant as i32).unsigned_abs(), |n, part| {
            gcd(n, (part as i32).unsigned_abs())
        })
    }

    /// Only for a number that divides every part.
    pub(super) fn divided(mut self, by: u32) -> Self {
        let part = |n: u32| (n as i32 / by as i32) as u32;
        self.constant = part(self.constant);
        self.terms.iter_mut().for_each(|t| t.0 = part(t.0));
        self
    }
}

impl Walk<'_> {
    /// Forget what was computed from variables that change.
    pub(super) fn changed(&mut self, changed: &BTreeSet<String>) {
        let uses = |own: &str, var: &Var| {
            changed.iter().filter(|c| *c != own).any(|c| {
                let sum = var.sum.iter().flat_map(|s| &s.terms);
                sum.map(|t| &t.2).any(|e| names(e, c))
                    || var.pointer.iter().any(|p| names(&p.path, c))
            })
        };
        let lost = self.vars.iter().filter(|(name, var)| uses(name, var));
        let lost: Vec<_> = lost.map(|(name, _)| name.clone()).collect();
        self.stale.extend(lost);
    }

    /// Walk a loop's body, which can start with what it changed itself.
    pub(super) fn round(&mut self, b: &Block) -> Vec<Stmt> {
        self.changed(&assigned(b));
        self.loops += 1;
        let out = self.block(b, false);
        self.loops -= 1;
        self.left();
        out
    }

    /// A variable that holds an address and may change.
    pub(super) fn walker(&mut self, name: &str, start: Sum) -> Vec<Stmt> {
        let unit = self.known.strides.get(&(self.id, name.to_owned())).copied();
        let x = ident(name);
        let var = self.vars.entry(name.into()).or_default();
        let Some(unit) = unit else {
            var.sum = Some(start);
            return Vec::new();
        };
        let steps = Sum::term(parse_quote!(#x));
        var.sum = Some(start.clone().plus(steps, unit));
        var.start = Some((start, unit));
        vec![parse_quote!(let mut #x = 0u32;)]
    }

    /// The new count of steps for a variable that moves within its row.
    pub(super) fn step(&mut self, name: &str, var: &Var, new: &Sum) -> Option<Expr> {
        let (start, unit) = match &var.start {
            Some((start, unit)) => (start.clone(), *unit),
            None => (var.sum.clone()?, 0),
        };
        let based = |s: &Sum| s.terms.iter().any(|t| self.leads(&t.1));
        if !based(&start) {
            // Both have to lie in one global.
            let global = |s: &Sum| self.tables.globals.iter().position(|g| g.holds(s.constant));
            if global(&start)? != global(new)? {
                return None;
            }
        }
        let moved = new.clone().plus(start, u32::MAX);
        if based(&moved) {
            return None;
        }
        let stride = moved.stride();
        if stride != 0 {
            let key = (self.id, name.to_owned());
            let known = self.next.strides.entry(key).or_default();
            *known = gcd(*known, stride);
        }
        if unit == 0 || stride % unit != 0 {
            self.fail(format!("`{name}` steps through a row"));
            return Some(parse_quote!(0u32));
        }
        Some(moved.divided(unit).word())
    }

    /// Whether a term of a sum is a pointer.
    fn leads(&self, term: &str) -> bool {
        self.vars.get(term).is_some_and(|v| v.pointer.is_some())
    }

    /// Two addresses in one row, each without what it starts from.
    fn within(&self, a: &Sum, b: &Sum) -> Option<(Sum, Sum)> {
        let base = |s: &Sum| {
            let mut found = s.terms.iter().filter(|t| self.leads(&t.1));
            let one = found.next().filter(|t| t.0 == 1)?;
            found.next().is_none().then(|| Sum::term(one.2.clone()))
        };
        let from = match (base(a), base(b)) {
            (Some(x), Some(y)) if x.terms[0].1 == y.terms[0].1 => x,
            (None, None) if self.address(a) || self.address(b) => {
                // A row ends where the next global can start.
                let globals = self.tables.globals.iter();
                let g = globals.clone().find(|g| g.holds(a.constant));
                let g = g.or_else(|| globals.clone().find(|g| g.holds(b.constant)))?;
                let inside = |s: &Sum| s.constant.wrapping_sub(g.address) <= g.bytes;
                if !inside(a) || !inside(b) || a.terms.is_empty() && b.terms.is_empty() {
                    return None;
                }
                Sum {
                    constant: g.address,
                    terms: Vec::new(),
                }
            }
            _ => return None,
        };
        let less = |s: &Sum| s.clone().plus(from.clone(), u32::MAX);
        Some((less(a), less(b)))
    }

    /// Whether an expression names a variable that holds an address.
    fn holds(&self, e: &Expr) -> bool {
        struct Find<'w, 'a>(&'w Walk<'a>, bool);
        impl<'b> Visit<'b> for Find<'_, '_> {
            fn visit_expr_path(&mut self, p: &'b syn::ExprPath) {
                let name = p.path.get_ident().map(ToString::to_string);
                let var = name.and_then(|n| self.0.vars.get(&n));
                self.1 |= var.is_some_and(|v| {
                    v.pointer.is_some() || v.sum.as_ref().is_some_and(|s| self.0.address(s))
                });
            }
        }
        let mut find = Find(self, false);
        find.visit_expr(e);
        find.1
    }

    /// A comparison or a distance of two addresses in one row.
    pub(super) fn compared(&mut self, e: &Expr) -> Option<Expr> {
        match e {
            Expr::Binary(b)
                if matches!(
                    b.op,
                    BinOp::Eq(_)
                        | BinOp::Ne(_)
                        | BinOp::Lt(_)
                        | BinOp::Le(_)
                        | BinOp::Gt(_)
                        | BinOp::Ge(_)
                ) =>
            {
                if number(&b.right) == Some(0) || !self.holds(&b.left) && !self.holds(&b.right) {
                    return None;
                }
                let (left, right) = (self.linear(&b.left), self.linear(&b.right));
                let (left, right) = self.within(&left, &right)?;
                // Whole elements compare like bytes do.
                let unit = gcd(left.stride(), right.stride()).max(1);
                let (left, right) = (left.divided(unit).word(), right.divided(unit).word());
                let op = b.op;
                Some(parse_quote!(#left #op #right))
            }
            Expr::MethodCall(m) if m.method == "wrapping_sub" && self.holds(e) => {
                let left = self.linear(&m.receiver);
                let right = self.linear(m.args.first()?);
                let (left, right) = self.within(&left, &right)?;
                Some(left.plus(right, u32::MAX).word())
            }
            _ => None,
        }
    }

    /// `row[start..][..count]` for the bytes at an address: the row, the start
    /// if it is not the first element, the count and the type of an element.
    fn span(
        &mut self,
        address: Sum,
        bytes: &Sum,
    ) -> Outcome<(super::Place, Expr, Option<Expr>, Expr)> {
        let mut why = "copies part of a number".to_owned();
        for size in [1, 2, 4] {
            let place = match self.place(address.clone(), Some(size)) {
                Ok(place) if place.part.is_none() => place,
                Ok(_) => continue,
                Err(e) => {
                    why = e;
                    continue;
                }
            };
            let Expr::Index(i) = &place.path else {
                return Err("copies more than one field".into());
            };
            if place.pointee.is_some() {
                return Err("copies pointers".into());
            }
            if bytes.stride() % size != 0 {
                return Err("copies part of an element".into());
            }
            let count = bytes.clone().divided(size);
            let terms: Vec<_> = count.terms.into_iter().map(|t| (t.0, t.2)).collect();
            let count = super::index(count.constant as i32, &terms);
            let row = (*i.expr).clone();
            let start = (number(&i.index) != Some(0)).then(|| (*i.index).clone());
            return Ok((place, row, start, count));
        }
        Err(why)
    }

    /// `memory.copy(to, from, bytes)?` and `memory.fill(to, value, bytes)?`,
    /// as [runs](crate::binary::clean::runs) marks them.
    pub(super) fn run_of(&mut self, m: &syn::ExprMethodCall) -> Outcome<Stmt> {
        let args: Vec<_> = m.args.iter().collect();
        let [to, from, bytes] = args[..] else {
            return Err("copies something else".into());
        };
        let bytes = self.linear(bytes);
        let to = self.linear(to);
        let (place, row, start, count) = self.span(to, &bytes)?;
        self.touch(&place.root, true);
        if let (Some(_), Some(held)) = (&place.link, &place.held) {
            self.relink(&place.root, held);
        }
        let target: Expr = match &start {
            Some(at) => parse_quote!(#row[#at..][..#count]),
            None => parse_quote!(#row[..#count]),
        };
        if m.method == "fill" {
            let zero = number(from) == Some(0);
            if place.rust == "bool" || !zero && !matches!(place.rust.as_str(), "u8" | "i8") {
                return Err(format!("fills {} with something else", place.rust));
            }
            let value = super::typed(self.expr(from.clone()), &place.rust);
            return Ok(parse_quote!(#target.fill(#value);));
        }
        let from = self.linear(from);
        let (source, other, first, _) = self.span(from, &bytes)?;
        if source.rust != place.rust {
            return Err(format!("copies {} to {}", source.rust, place.rust));
        }
        self.touch(&source.root, false);
        if super::text(&other) == super::text(&row) {
            // The original copies upwards, so it repeats what it wrote if it
            // starts below the target.
            if start.is_some() {
                return Err("may copy over what it reads".into());
            }
            let first = first.unwrap_or_else(|| parse_quote!(0));
            return Ok(parse_quote!(#row.copy_within(#first..#first + #count, 0);));
        }
        let source: Expr = match first {
            Some(at) => parse_quote!(#other[#at..][..#count]),
            None => parse_quote!(#other[..#count]),
        };
        Ok(parse_quote!(#target.copy_from_slice(&#source);))
    }
}

/// The variable that stands for the row a field owns.
fn row_name(path: &Expr) -> String {
    let name = super::text(path);
    let part = |c: char| if c.is_ascii_alphanumeric() { c } else { '_' };
    format!("{}_row", name.chars().map(part).collect::<String>())
}

/// Fields that own a buffer, and fields that lead into one.
impl Walk<'_> {
    /// The row behind a field that owns it.
    pub(super) fn row(&mut self, place: &super::Place, element: &str) -> Sum {
        let name = row_name(&place.path);
        self.next.followed.extend(place.held.clone());
        let pointer = super::Pointer {
            to: super::To::Many(element.into()),
            path: place.path.clone(),
            reference: false,
            root: place.root.clone(),
            held: place.held.clone(),
        };
        self.vars.entry(name.clone()).or_default().pointer = Some(pointer);
        Sum::term(super::ident_expr(&name))
    }

    /// The row a position field leads into, and the size of its elements.
    pub(super) fn position(&mut self, place: &super::Place) -> Option<(Sum, u32)> {
        let held = place.held.clone()?;
        let buffer = self.tables.positions.get(&held)?.clone();
        let of = (held.0, buffer);
        let element = self.tables.buffers.get(&of)?.element.clone();
        let size = super::size_of(self.tables.owners, &super::named(&element))?;
        let Expr::Field(f) = &place.path else {
            return None;
        };
        let (object, field) = (&f.base, ident(&of.1));
        let owner = super::Place {
            path: parse_quote!(#object.#field),
            root: place.root.clone(),
            rust: String::new(),
            pointee: None,
            link: None,
            held: Some(of),
            part: None,
            function: None,
        };
        Some((self.row(&owner, &element), size))
    }

    /// Read a position. The field holds the number of an element.
    pub(super) fn read_position(
        &mut self,
        name: &str,
        mutable: bool,
        place: &super::Place,
    ) -> Option<Vec<Stmt>> {
        let (row, size) = self.position(place)?;
        let (path, from) = (&place.path, format!("{name}_from"));
        let first = ident(if mutable { &from } else { name });
        let sum = row.plus(Sum::term(parse_quote!(#first)), size);
        let mut out: Vec<Stmt> = vec![parse_quote!(let #first = #path;)];
        if mutable {
            out.extend(self.walker(name, sum));
        } else {
            self.vars.entry(name.into()).or_default().sum = Some(sum);
        }
        Some(out)
    }

    /// The number to store in a position field for an address.
    pub(super) fn new_position(&mut self, place: &super::Place, value: &Expr) -> Option<Expr> {
        let (row, size) = self.position(place)?;
        let at = self.linear(value).plus(row, u32::MAX);
        if self.address(&at) || at.stride() % size != 0 {
            self.fail(format!("{} leaves its buffer", super::text(&place.path)));
            return Some(parse_quote!(0u32));
        }
        Some(at.divided(size).word())
    }
}

/// Fields that lead back to what owns the object. A reference cannot, so a
/// function that follows one takes the owner instead.
impl Walk<'_> {
    /// The owner of the object at a path, if the path comes from there.
    fn above(
        &mut self,
        object: &Expr,
        root: &str,
        link: &super::Parent,
    ) -> Outcome<super::Pointer> {
        if let Expr::Field(f) = object
            && matches!(&f.member, syn::Member::Named(n) if *n == link.through)
        {
            let path = (*f.base).clone();
            return Ok(super::Pointer {
                to: self.lead(link.owner.clone()),
                reference: path_name(&path).is_some(),
                path,
                root: root.into(),
                held: None,
            });
        }
        if let Some(name) = path_name(object)
            && self.signatures[&self.id].contains(&name)
        {
            self.next.raised.insert((self.id, name));
        }
        Err(format!("`{}` leads back to its owner", super::text(object)))
    }

    /// Follow a field that leads back to the owner.
    pub(super) fn owner(&mut self, place: &super::Place) -> Option<Outcome<super::Pointer>> {
        let link = self.tables.parents.get(place.held.as_ref()?)?;
        let Expr::Field(f) = &place.path else {
            return None;
        };
        Some(self.above(&f.base, &place.root, link))
    }

    /// The owner of an argument, for a function that takes that instead.
    pub(super) fn raise(&mut self, p: &super::Pointer) -> Outcome<super::Pointer> {
        let super::To::One(ty) = &p.to else {
            return Err("passes a row".into());
        };
        let parents = self.tables.parents;
        let link = parents.iter().find(|((child, _), _)| child == ty);
        let (_, link) = link.ok_or_else(|| format!("nothing owns {ty}"))?;
        self.above(&p.path, &p.root, link)
    }

    /// An input of this type that the function needs the owner of.
    pub(super) fn raised(&mut self, name: &str, ty: &str) -> Option<(String, super::Pointer)> {
        let key = (self.id, name.to_owned());
        if !self.known.raised.contains(&key) {
            return None;
        }
        let parents = self.tables.parents;
        let ((child, _), link) = parents
            .iter()
            .find(|((child, _), link)| child == ty || link.owner == ty)?;
        let held = (link.owner.clone(), link.through.clone());
        self.next.followed.insert(held);
        let (x, through) = (ident(name), ident(&link.through));
        let pointer = super::Pointer {
            to: self.lead(child.clone()),
            path: parse_quote!(#x.#through),
            reference: false,
            root: name.into(),
            held: None,
        };
        Some((link.owner.clone(), pointer))
    }
}

impl Walk<'_> {
    /// One store of a constant that covers several smaller numbers.
    pub(super) fn spread(&mut self, at: &Sum, width: u32, value: u32) -> Option<Vec<Stmt>> {
        for size in [2, 1] {
            let starts = (0..width).step_by(size as usize);
            let part = |n: u32| {
                let mut at = at.clone();
                at.constant = at.constant.wrapping_add(n);
                at
            };
            if size >= width {
                continue;
            }
            let places: Outcome<Vec<_>> = starts
                .map(|n| Ok((n, self.place(part(n), Some(size))?)))
                .collect();
            let Ok(places) = places else { continue };
            // A field behind a pointer or part of a number is something else.
            let mut plain = |p: &super::Place| {
                p.part.is_none() && p.pointee.is_none() && self.position(p).is_none()
            };
            if !places.iter().all(|(_, p)| plain(p)) {
                return None;
            }
            let mut out = Vec::new();
            for (n, place) in places {
                self.touch(&place.root, true);
                let bits = value.to_le_bytes();
                let bits = &bits[n as usize..(n + size) as usize];
                let bits = bits
                    .iter()
                    .rev()
                    .fold(0u32, |all, b| all << 8 | u32::from(*b));
                let bits: Expr = syn::parse_str(&format!("{bits}u32")).unwrap();
                let (path, value) = (&place.path, super::typed(bits, &place.rust));
                out.push(parse_quote!(#path = #value;));
            }
            return Some(out);
        }
        None
    }
}

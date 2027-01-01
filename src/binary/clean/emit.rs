//! Text for a bound group: the owner types, each function, and a program that
//! compares them with the lifted code. It fills the owners with made-up
//! values, writes those to memory where the original keeps them, runs both
//! and compares every byte, result and virtual call.
use super::closed::LENT;
use super::flow::text;
use super::own::{Answer, INTERFACE, Known, METHODS, Owned, Tables, interface, snake, variant};
use super::surface::{ident, number};
use super::tree::Declarations;
use crate::binary::methods::Method;
use crate::binary::methods::held::{TABLES, TABLES_OWNER};
use crate::owners::Kind;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use syn::visit::Visit;
use syn::visit_mut::{self, VisitMut};
use syn::{Expr, Stmt, parse_quote};

struct Field {
    name: String,
    offset: u32,
    width: u32,
    rust: String,
    pad: bool,
}

pub(super) struct Emit<'a> {
    pub tables: &'a Tables<'a>,
    pub known: &'a Known,
    pub shared: Option<&'a super::context::Context>,
    pub handles: Option<&'a super::handles::Handles>,
    /// Byte fields that are a `bool`.
    pub flags: Option<&'a BTreeSet<String>>,
    pub placed: Option<&'a super::tree::Placement<'a>>,
    pub options: Option<&'a super::options::Options>,
    pub states: Option<&'a super::states::States>,
    /// Which fields are written, and what those without a name are called.
    /// Before that is settled, every field counts.
    pub names: Option<&'a super::unnamed::Names>,
}

/// The arguments of a call through a table of functions.
fn indexed(m: &Method) -> Vec<String> {
    let rest = (1..m.arguments).map(|n| format!("argument_{n}"));
    std::iter::once("index".to_owned()).chain(rest).collect()
}

/// They follow `self`, and all are words.
fn parameters(names: &[String]) -> String {
    names.iter().map(|name| format!(", {name}: u32")).collect()
}

fn sized(width: u32) -> String {
    match width {
        1 => "u8".into(),
        2 => "u16".into(),
        8 => "u64".into(),
        _ => "u32".into(),
    }
}

impl Emit<'_> {
    fn is_trait(&self, ty: &str) -> bool {
        self.interface(ty).is_some()
    }

    /// The owner whose virtual methods a type declares, if it is a trait.
    fn interface<'b>(&self, ty: &'b str) -> Option<&'b str> {
        if self.tables.traits.contains(ty) {
            return Some(ty);
        }
        let owner = ty.strip_suffix(INTERFACE)?;
        self.tables.boxes.contains(owner).then_some(owner)
    }

    /// The methods of an owner that only its trait has, by place in the table.
    fn open(&self, owner: &str) -> Vec<(u32, &Method)> {
        let all = self.tables.methods.iter();
        all.filter(|(key, m)| m.owner == owner && !self.tables.direct.contains_key(*key))
            .map(|(key, m)| (key.0, m))
            .collect()
    }

    /// Name and type of each argument of such a method.
    fn arguments(&self, slot: u32, m: &Method) -> &[(String, String)] {
        let all = self.tables.arguments.get(&(slot, m.owner.clone()));
        all.map_or(&[], Vec::as_slice)
    }

    /// Whether a field of any type is written.
    fn lists(&self, field: &str) -> bool {
        self.names.is_none_or(|names| names.lists(field))
    }

    /// The trait in `Box<dyn T>` and the owner that its methods are listed for.
    fn boxed<'b>(&self, rust: &'b str) -> Option<(&'b str, &'b str)> {
        let of = rust.strip_prefix("Box<dyn ")?.strip_suffix('>')?;
        Some((of, self.interface(of)?))
    }

    fn at(&self, ty: &str, field: &str) -> u32 {
        let fields = self.fields(ty);
        fields.iter().find(|f| f.name == field).map_or(0, |f| f.offset)
    }

    fn kind(&self, kind: &Kind, width: u32) -> String {
        match kind {
            Kind::Unknown => format!("[u8; {width}]"),
            Kind::Scalar(s) => match (s.as_str(), width) {
                ("bool" | "u8" | "i8", 1) | ("u16" | "i16", 2) => s.clone(),
                ("u64" | "i64" | "f64", 8) | ("u32" | "i32" | "f32", 4) => s.clone(),
                _ => sized(width),
            },
            Kind::Array(e, n) => format!("[{}; {n}]", self.kind(e, width / (*n).max(1))),
            Kind::Owner(o) => o.clone(),
        }
    }

    fn link(&self, owner: &str, field: &str, ty: &str) -> Option<String> {
        let held = (owner.to_owned(), field.to_owned());
        if !self.known.followed.contains(&held) {
            return None;
        }
        Some(
            if self.known.many.contains(&held) || self.tables.buffers.contains_key(&held) {
                format!("Vec<{ty}>")
            } else {
                ty.to_owned()
            },
        )
    }

    /// The fields of a type in order. The struct has no `pad`, which are the
    /// gaps and what nothing uses.
    fn fields(&self, ty: &str) -> Vec<Field> {
        let mut out = self.plain_fields(ty);
        for f in out.iter_mut().filter(|f| f.rust == "u8") {
            if self.flags.is_some_and(|flags| flags.contains(&f.name)) {
                "bool".clone_into(&mut f.rust);
            }
        }
        if let Some(states) = self.states {
            for f in &mut out {
                if let Some(e) = states.fields.get(&(ty.to_owned(), f.name.clone())) {
                    f.rust.clone_from(&e.name);
                }
            }
        }
        for f in out.iter_mut().filter(|f| f.rust == "u32") {
            if let Some(handle) = self.handles.and_then(|h| h.fields.get(&f.name)) {
                f.rust.clone_from(handle);
            }
        }
        if let Some(names) = self.names {
            for f in out.iter_mut().filter(|f| !f.name.is_empty()) {
                f.pad = !names.lists(&f.name);
            }
        }
        out
    }

    /// Fields that hold a float or an array of them in every type that has them.
    pub fn floats(&self) -> BTreeSet<String> {
        let types = self.types();
        let types = types
            .iter()
            .filter(|ty| !self.tables.variants.contains_key(*ty));
        let all: Vec<_> = types.flat_map(|ty| self.fields(ty)).collect();
        let float = |f: &Field| f.rust.trim_start_matches('[').starts_with("f32");
        let (floats, others): (Vec<_>, Vec<_>) = all.into_iter().partition(float);
        let others: BTreeSet<_> = others.into_iter().map(|f| f.name).collect();
        let floats = floats.into_iter().map(|f| f.name);
        floats.filter(|name| !others.contains(name)).collect()
    }

    /// The code of each kind of tag, and the name of its constant.
    pub fn groups(&self) -> BTreeMap<u32, String> {
        let variants: BTreeSet<_> = self.tables.variants.values().flatten().collect();
        let all = self.tables.owners.originals.iter();
        all.filter(|(_, ty)| variants.contains(ty))
            .filter_map(|(original, ty)| {
                let code = <[u8; 4]>::try_from(original.strip_prefix("tag_")?.as_bytes()).ok()?;
                let name = format!("{}_GROUP", variant(ty).to_uppercase());
                Some((u32::from_be_bytes(code), name))
            })
            .collect()
    }

    /// Fields that have this type in every type that has them.
    pub fn words(&self, rust: &str) -> BTreeSet<String> {
        let types = self.types();
        let types = types
            .iter()
            .filter(|ty| !self.tables.variants.contains_key(*ty));
        let all: Vec<_> = types.flat_map(|ty| self.fields(ty)).collect();
        let (words, others): (Vec<_>, Vec<_>) = all.into_iter().partition(|f| f.rust == rust);
        let others: BTreeSet<_> = others.into_iter().map(|f| f.name).collect();
        let words = words.into_iter().map(|f| f.name);
        words.filter(|name| !others.contains(name)).collect()
    }

    /// Fields that hold a handle to one type of object wherever they occur,
    /// with the type for such a handle and that of the object.
    pub fn objects(&self) -> BTreeMap<String, (String, String)> {
        let mut all = BTreeMap::<String, BTreeSet<Option<String>>>::new();
        for ty in self.types() {
            let owner = self.tables.owners.types.get(&ty);
            for f in self.fields(&ty).into_iter().filter(|f| f.rust == "u32") {
                let own = owner.and_then(|o| o.fields.iter().find(|x| x.name == f.name));
                let to = own.and_then(|own| self.handle(&ty, own));
                all.entry(f.name).or_default().insert(to.map(str::to_owned));
            }
        }
        let one = all.into_iter().filter_map(|(field, mut to)| {
            let to = to.pop_first().flatten().filter(|_| to.is_empty())?;
            let handle = format!("{to}Handle");
            let taken = self.tables.owners.types.contains_key(&handle);
            (!taken).then_some((field, (handle, to)))
        });
        one.collect()
    }

    /// What a field has a handle to. One that leads to a row owns that.
    fn handle<'f>(&self, ty: &str, f: &'f crate::owners::Field) -> Option<&'f str> {
        let row = self.known.many.contains(&(ty.to_owned(), f.name.clone()));
        self.tables.handle(ty, f).filter(|_| !row)
    }

    /// Every field on the way to a handle that one of these functions follows.
    /// The code itself may not mention them, but whoever calls it needs them.
    pub fn ways<'b>(&'b self, group: &'b BTreeMap<u32, Owned>) -> impl Iterator<Item = &'b str> {
        let links = self.known.links.iter();
        let links = links.filter(move |(id, _)| group.contains_key(*id));
        let tails = links.flat_map(|(_, all)| all.values().map(|link| link.tail.as_str()));
        // An input that is a handle itself has none.
        tails.filter(|tail| !tail.is_empty())
    }

    /// Every place of a type inside an object of another, the object itself
    /// among them: the way there and the offset.
    fn within(&self, ty: &str, of: &str) -> Vec<(String, u32)> {
        let mut out = Vec::new();
        let mut work = vec![(String::new(), 0, of.to_owned())];
        while let Some((way, at, one)) = work.pop() {
            if one == ty {
                out.push((way, at));
                continue;
            }
            for f in self.fields(&one).into_iter().filter(|f| !f.pad) {
                let types = &self.tables.owners.types;
                // A field that owns what it leads to has the object elsewhere.
                let own = types.get(&one).and_then(|o| o.fields.iter().find(|x| x.name == f.name));
                let here = own.is_some_and(|own| own.pointee.is_none());
                if here && types.contains_key(&f.rust) && !self.tables.variants.contains_key(&f.rust)
                {
                    let way = format!("{way}.{}", text(&ident(&f.name)));
                    work.push((way, at + f.offset, f.rust));
                }
            }
        }
        out
    }

    fn is_handle(&self, ty: &str) -> bool {
        self.handles.is_some_and(|h| h.is(ty))
    }

    fn plain_fields(&self, ty: &str) -> Vec<Field> {
        let mut out = Vec::new();
        let own: Vec<_> = self
            .tables
            .globals
            .iter()
            .filter(|g| g.owner == ty)
            .collect();
        for g in &own {
            let function = self.tables.callbacks.field(ty, &g.field);
            let rust = match (&g.array, g.kind.as_str()) {
                _ if function.is_some() => function.unwrap().rust(),
                (Some((_, n)), _) => format!("[{}; {n}]", g.rust_type),
                (None, "pointer") => self
                    .link(ty, &g.field, &g.rust_type)
                    .unwrap_or_else(|| "u32".into()),
                _ if self.is_trait(&g.rust_type) => format!("Box<dyn {}>", g.rust_type),
                _ => g.rust_type.clone(),
            };
            out.push(Field {
                name: g.field.clone(),
                offset: g.address,
                width: g.bytes,
                rust,
                pad: false,
            });
        }
        if !own.is_empty() {
            return out;
        }
        let Some(owner) = self.tables.owners.types.get(ty) else {
            return out;
        };
        let mut at = 0;
        if self.tables.split.contains(ty) {
            // The original has the address of its table here. Only a call
            // through the table needs a field here in the written type.
            let held = self.tables.boxes.contains(ty);
            out.push(Field {
                name: if held { METHODS } else { "" }.into(),
                offset: 0,
                width: 4,
                rust: match held {
                    true => format!("Box<dyn {}>", interface(ty)),
                    false => "[u8; 4]".into(),
                },
                pad: !held,
            });
            at = 4;
        }
        let mut fields: Vec<_> = owner.fields.iter().collect();
        fields.sort_by_key(|f| f.offset);
        let gap = |out: &mut Vec<Field>, from: u32, to: u32| {
            if from < to {
                out.push(Field {
                    name: String::new(),
                    offset: from,
                    width: to - from,
                    rust: format!("[u8; {}]", to - from),
                    pad: true,
                });
            }
        };
        for f in fields {
            if f.offset < at {
                continue;
            }
            gap(&mut out, at, f.offset);
            // A reference back to its owner is not kept.
            let back = (ty.to_owned(), f.name.clone());
            if self.tables.parents.contains_key(&back) {
                at = f.offset + f.width;
                continue;
            }
            let buffer = self.tables.buffers.get(&(ty.to_owned(), f.name.clone()));
            let key = (ty.to_owned(), f.name.clone());
            // An object that belongs to something else is never in here.
            let handle = self.handle(ty, f).is_some();
            let row = f.pointee.as_ref().filter(|_| self.known.many.contains(&key));
            let own = self.tables.owned(ty, f).or(row).filter(|_| !handle);
            let to = own.or(buffer.map(|b| &b.element));
            let lent = to.filter(|_| self.tables.closed.loans.contains_key(&key));
            let lent = lent.map(|to| format!("Option<&{LENT} {to}>"));
            let kind = self.tables.closed.kind_of(ty, &f.name);
            let function = self.tables.callbacks.field(ty, &f.name);
            let link = lent
                .or_else(|| function.map(|c| c.rust()))
                .or_else(|| kind.map(str::to_owned))
                .or_else(|| to.and_then(|to| self.link(ty, &f.name, to)));
            let words = Tables::word(f).filter(|_| handle);
            let plain = || match &words {
                Some(words) => self.kind(words, f.width),
                None => self.kind(&f.kind, f.width),
            };
            out.push(Field {
                name: f.name.clone(),
                offset: f.offset,
                width: f.width,
                rust: link.unwrap_or_else(plain),
                pad: f.name.starts_with("pad_"),
            });
            at = f.offset + f.width;
        }
        let end = owner.size.unwrap_or(at);
        gap(&mut out, at, end);
        // Buffers that the original only has positions in.
        for ((_, name), buffer) in self.tables.buffers.iter().filter(|((o, _), _)| o == ty) {
            if owner.fields.iter().all(|f| f.name != *name) {
                out.push(Field {
                    name: name.clone(),
                    offset: end,
                    width: 0,
                    rust: format!("Vec<{}>", buffer.element),
                    pad: false,
                });
            }
        }
        out
    }

    fn size(&self, ty: &str) -> u32 {
        let owner = self.tables.owners.types.get(ty);
        owner.and_then(|o| o.size).unwrap_or_else(|| {
            let fields = self.fields(ty);
            fields.iter().map(|f| f.offset + f.width).max().unwrap_or(4)
        })
    }

    fn size_of(&self, rust: &str) -> u32 {
        match rust {
            "bool" | "u8" | "i8" => 1,
            "u16" | "i16" => 2,
            "u32" | "i32" | "f32" => 4,
            ty => self.size(ty),
        }
    }

    /// Every program type inside another.
    fn inside(&self, rust: &str) -> Vec<String> {
        rust.split(|c: char| !c.is_ascii_alphanumeric())
            .filter(|w| w.starts_with(|c: char| c.is_ascii_uppercase()))
            .filter(|w| !["Vec", "Box", "Option"].contains(w) && !self.is_handle(w))
            .filter(|w| !self.tables.closed.is_kind(w))
            .filter(|w| self.tables.callbacks.named(w).is_none())
            .filter(|w| !self.states.is_some_and(|s| s.is(w)))
            .map(str::to_owned)
            .collect()
    }

    pub fn roots(&self) -> BTreeSet<String> {
        let globals = &self.tables.globals;
        let used: BTreeSet<_> = self.known.roots.values().flat_map(|r| r.keys()).collect();
        let owners = globals.iter().map(|g| g.owner.clone());
        owners.filter(|o| used.contains(&snake(o))).collect()
    }

    fn types(&self) -> BTreeSet<String> {
        let mut seen = BTreeSet::new();
        let mut work: Vec<String> = self.roots().into_iter().collect();
        let inputs = self.known.inputs.values();
        let inputs = inputs.map(|ty| super::own::element(ty).unwrap_or(ty).to_owned());
        // A number needs no type of its own.
        work.extend(inputs.filter(|ty| ty.starts_with(|c: char| c.is_ascii_uppercase())));
        // A provider can lend an object that no input in this group names.
        for id in &self.tables.forced {
            if let Some(Answer::Object { ty, root, .. }) = self.known.answers.get(id)
                && root == LENT && self.tables.owners.types.contains_key(ty)
            {
                work.push(ty.clone());
            }
        }
        while let Some(ty) = work.pop() {
            if !seen.insert(ty.clone()) {
                continue;
            }
            if let Some(all) = self.tables.variants.get(&ty) {
                work.extend(all.iter().cloned());
            }
            if let Some(owner) = self.interface(&ty) {
                for (slot, m) in self.open(owner) {
                    work.extend(m.result.clone().filter(|r| r != "u32"));
                    let args = self.arguments(slot, m);
                    let references = args.iter().filter_map(|(_, ty)| {
                        super::virtuals::reference(ty).map(|(owner, _)| owner.to_owned())
                    });
                    work.extend(references);
                }
            }
            for f in self.fields(&ty).into_iter().filter(|f| !f.pad) {
                work.extend(self.inside(&f.rust));
            }
        }
        seen
    }

    pub fn reference_arguments(&self) -> BTreeSet<&str> {
        self.references_in(&self.types())
    }

    fn references_in(&self, types: &BTreeSet<String>) -> BTreeSet<&str> {
        types
            .iter()
            .filter_map(|ty| self.interface(ty))
            .flat_map(|owner| self.open(owner))
            .flat_map(|(slot, m)| self.arguments(slot, m))
            .filter_map(|(_, ty)| super::virtuals::reference(ty).map(|(owner, _)| owner))
            .collect()
    }

    pub fn replay_locals(
        &self,
        id: u32,
        b: &mut syn::Block,
        references: &BTreeSet<&str>,
    ) -> BTreeMap<u32, (u32, String)> {
        let all = self.tables.locals.get(&id).map_or(&[][..], Vec::as_slice);
        let mut observe = Vec::new();
        let mut initializers = BTreeMap::new();
        let end = super::locals::addresses(b, |name, init, at| {
            let ty = super::locals::cleared(init);
            if let Some(l) = all.iter().find(|l| l.address == at) {
                let bytes = l.bytes;
                initializers.insert(at, (bytes, text(init)));
                *init = parse_quote!(crate::random_local(#at, || #init));
                observe.push(parse_quote!(crate::observe_local(#at, #bytes, &#name);));
            }
            let Some(ty) = ty.filter(|_| !references.is_empty()) else {
                return Vec::new();
            };
            let guards = quote::format_ident!("__oxidise_local_{at}");
            let base = quote::format_ident!("__oxidise_base_{at}");
            let kind = Kind::Owner(ty.into());
            let records = self.local_addresses(
                &kind,
                &parse_quote!(#name),
                &parse_quote!(#base),
                &guards,
                references,
            );
            if records.is_empty() {
                return records;
            }
            let start: [Stmt; 2] = [
                parse_quote!(let #base = crate::virtual_arguments::frame_address(#at);),
                parse_quote!(let mut #guards = Vec::new();),
            ];
            start.into_iter().chain(records).collect()
        });
        super::locals::on_return(b, end, observe);
        initializers
    }

    fn local_addresses(
        &self,
        kind: &Kind,
        object: &Expr,
        at: &Expr,
        guards: &syn::Ident,
        references: &BTreeSet<&str>,
    ) -> Vec<Stmt> {
        match kind {
            Kind::Owner(ty) => {
                let mut out = Vec::new();
                if references.contains(ty.as_str()) {
                    out.push(parse_quote! {
                        #guards.push(crate::virtual_arguments::local(&#object, #at));
                    });
                }
                let fields = self
                    .tables
                    .owners
                    .types
                    .get(ty)
                    .into_iter()
                    .flat_map(|o| &o.fields);
                for f in fields.filter(|f| !f.name.starts_with("pad_") && self.lists(&f.name)) {
                    let name = ident(&f.name);
                    let offset = f.offset;
                    let field = parse_quote!((#object).#name);
                    let address = parse_quote!(#at + #offset);
                    out.extend(self.local_addresses(
                        &f.kind, &field, &address, guards, references,
                    ));
                }
                out
            }
            Kind::Array(element, _) => {
                let records = self.local_addresses(
                    element,
                    &parse_quote!(*__oxidise_element),
                    &parse_quote!(__oxidise_at),
                    guards,
                    references,
                );
                if records.is_empty() {
                    return records;
                }
                let size = super::own::size_of(self.tables.owners, element)
                    .expect("an element of a cleared local has a size");
                vec![parse_quote! {
                    for (__oxidise_index, __oxidise_element) in (#object).iter().enumerate() {
                        let __oxidise_at = #at + __oxidise_index as u32 * #size;
                        #(#records)*
                    }
                }]
            }
            Kind::Scalar(_) | Kind::Unknown => Vec::new(),
        }
    }

    /// What a list holds.
    /// The type of a field of an owner, as written.
    pub fn field_type(&self, ty: &str, field: &str) -> Option<String> {
        let fields = self.fields(ty);
        fields.into_iter().find(|f| f.name == field).map(|f| f.rust)
    }

    pub fn element(&self, ty: &str, field: &str) -> String {
        let fields = self.fields(ty);
        let list = fields.iter().find(|f| f.name == field);
        let rust = list.map_or("", |f| &f.rust);
        let rust = rust.strip_prefix("Vec<").unwrap_or(rust);
        let rust = rust.trim_start_matches('[').trim_end_matches('>');
        rust.split("; ").next().unwrap().to_owned()
    }

    /// How to read a field of one kind of tag from the others too. None if no
    /// other kind has a word there.
    pub fn reader(&self, kind: &str, field: &str) -> Option<super::kinds::Reader> {
        let word = |ty: &str| matches!(ty, "u8" | "i8" | "u16" | "i16" | "u32" | "i32");
        let mut unions = self.tables.variants.iter();
        let (union, own) = unions.find_map(|(union, all)| {
            let own = all.iter().find(|v| variant(v) == kind)?;
            Some(((union, all), own))
        })?;
        let fields = self.fields(own);
        let field = fields.iter().find(|f| f.name == field && word(&f.rust))?;
        let cases: Vec<_> = union
            .1
            .iter()
            .filter_map(|v| {
                let fields = self.fields(v);
                let same = |f: &&Field| f.offset == field.offset && f.width == field.width;
                let one = fields.iter().filter(same).find(|f| word(&f.rust))?;
                Some((camel(&variant(v)), one.name.clone(), one.rust.clone()))
            })
            .collect();
        (cases.len() > 1).then(|| super::kinds::Reader {
            union: union.0.clone(),
            ty: field.rust.clone(),
            cases,
        })
    }

    /// Fields that are arrays of one fixed length, whatever type has them.
    pub fn lengths(&self) -> BTreeMap<String, u64> {
        let mut all = BTreeMap::<String, Option<u64>>::new();
        for f in self.types().iter().flat_map(|ty| self.fields(ty)) {
            let length = f.rust.strip_suffix(']').and_then(|r| r.rsplit_once("; "));
            let length = length.and_then(|(_, n)| n.parse().ok());
            let known = all.entry(f.name).or_insert(length);
            *known = (*known).zip(length).map(|(a, b)| a.min(b));
        }
        all.into_iter().filter_map(|(f, n)| Some((f, n?))).collect()
    }

    /// Methods that take a tag for one of its kinds.
    pub fn kinds(&self) -> BTreeSet<String> {
        let all = self.tables.variants.values().flatten();
        all.map(|v| variant(v)).collect()
    }

    /// The fields of these types that hold a function.
    fn held(&self, types: &BTreeSet<String>) -> Vec<&super::callbacks::Callback> {
        let fields = types.iter().flat_map(|ty| self.fields(ty));
        let used: BTreeSet<String> = fields.filter(|f| !f.pad).map(|f| f.rust).collect();
        let all = self.tables.callbacks.iter();
        all.filter(|c| used.contains(&c.rust())).collect()
    }

    /// Traits, and every type with one somewhere inside. None of them can be
    /// copied or printed.
    fn opaque(&self, types: &BTreeSet<String>) -> BTreeSet<String> {
        let variants = &self.tables.variants;
        // The interface of a function in a field is no type of the tables.
        let holds = |ty: &String| {
            let object = |f: &Field| !f.pad && f.rust.contains("dyn ");
            !variants.contains_key(ty) && self.fields(ty).iter().any(object)
        };
        let parts = |ty: &String| match variants.get(ty) {
            Some(all) => all.clone(),
            None => {
                let fields = self.fields(ty);
                let fields = fields.iter().filter(|f| !f.pad);
                fields.flat_map(|f| self.inside(&f.rust)).collect()
            }
        };
        let all: Vec<_> = types.iter().map(|ty| (parts(ty), ty)).collect();
        let first = types.iter().filter(|ty| self.is_trait(ty) || holds(ty));
        let mut out: BTreeSet<String> = first.cloned().collect();
        loop {
            let before = out.len();
            for (parts, ty) in &all {
                if parts.iter().any(|p| out.contains(p)) {
                    out.insert((*ty).clone());
                }
            }
            if out.len() == before {
                return out;
            }
        }
    }

    /// For each type that a function has as a local, how one starts.
    pub fn cleared(&self, group: &BTreeMap<u32, Owned>) -> Declarations {
        struct Find(Vec<String>);
        impl<'a> Visit<'a> for Find {
            fn visit_expr(&mut self, e: &'a Expr) {
                self.0.extend(super::locals::cleared(e));
                syn::visit::visit_expr(self, e);
            }
        }
        let mut find = Find(Vec::new());
        group.values().for_each(|f| find.visit_block(&f.block));
        let mut work = find.0;
        let (mut seen, mut declarations) = (BTreeSet::new(), Declarations::default());
        while let Some(ty) = work.pop() {
            if !seen.insert(ty.clone()) {
                continue;
            }
            let mut out = String::new();
            _ = writeln!(
                out,
                "impl {ty} {{\n/// One with zero in every field.\npub fn cleared() -> Self {{ Self {{"
            );
            for f in self.fields(&ty).into_iter().filter(|f| !f.pad) {
                let zero = self.zero(&f.rust, &mut work);
                _ = writeln!(out, "{}: {zero},", ident(&f.name));
            }
            out.push_str("} }\n}\n\n");
            declarations.push(&ty, out);
        }
        declarations
    }

    /// The value of a type that has zero in every byte. Notes the program's
    /// own types that it takes, which [Self::cleared] writes too.
    fn zero(&self, rust: &str, more: &mut Vec<String>) -> String {
        let row = rust.strip_prefix('[').and_then(|r| r.strip_suffix(']'));
        if let Some((element, count)) = row.and_then(|r| r.rsplit_once("; ")) {
            let one = self.zero(element, more);
            return match one.contains("::cleared()") {
                true => format!("std::array::from_fn(|_| {one})"),
                false => format!("[{one}; {count}]"),
            };
        }
        match rust {
            "bool" => return "false".into(),
            "f32" | "f64" => return "0.0".into(),
            _ if self.is_handle(rust) => return format!("{rust}(0)"),
            _ if !rust.starts_with(|c: char| c.is_ascii_uppercase()) => return "0".into(),
            _ => {}
        }
        let mut states = self.states.iter().flat_map(|s| s.fields.values());
        if let Some(e) = states.find(|e| e.name == rust) {
            let zero = e.variants.iter().find(|(_, value)| *value == 0);
            let (name, _) = zero.expect("a local has only types that can be zero");
            return format!("{rust}::{name}");
        }
        more.push(rust.to_owned());
        format!("{rust}::cleared()")
    }

    pub fn owners(&self, stops: bool) -> Declarations {
        let mut declarations = Declarations::default();
        declarations.push("", "//! What the functions here work on.\n\n");
        let types = self.types();
        let opaque = self.opaque(&types);
        for c in self.held(&types) {
            declarations.push(&c.interface, c.declare());
        }
        for ty in types {
            let mut out = String::new();
            if let Some(owner) = self.interface(&ty) {
                if ty == TABLES_OWNER {
                    out.push_str("/// Tables of functions that the program can write.\n");
                } else if owner != ty {
                    _ = writeln!(out, "/// The virtual methods of [{owner}].");
                }
                _ = writeln!(out, "pub trait {ty} {{");
                for (slot, m) in self.open(owner) {
                    if ty == TABLES_OWNER {
                        let arrow = if m.result.is_some() { " -> u32" } else { "" };
                        let args = parameters(&indexed(m));
                        _ = writeln!(out, "fn {}(&mut self{args}){arrow};", m.name);
                        continue;
                    }
                    let args = self.arguments(slot, m).iter();
                    let args: String = args.map(|(name, ty)| format!(", {name}: {ty}")).collect();
                    _ = match &m.result {
                        Some(r) if r == "u32" => {
                            writeln!(out, "fn {}(&mut self{args}) -> u32;", m.name)
                        }
                        Some(r) => writeln!(out, "fn {}(&self{args}) -> &{r};", m.name),
                        None => writeln!(out, "fn {}(&mut self{args});", m.name),
                    };
                }
                out.push_str("}\n\n");
                declarations.push(&ty, out);
                continue;
            }
            if let Some(all) = self.tables.variants.get(&ty) {
                _ = writeln!(out, "/// What a tag holds. Its index decides which.");
                if !opaque.contains(&ty) {
                    out.push_str("#[derive(Clone, Debug)]\n");
                }
                _ = writeln!(out, "pub enum {ty} {{");
                for v in all {
                    _ = writeln!(out, "{}({v}),", camel(&variant(v)));
                }
                _ = writeln!(out, "}}\n\nimpl {ty} {{");
                for v in all {
                    let (name, case) = (variant(v), camel(&variant(v)));
                    _ = writeln!(
                        out,
                        "pub fn {name}(&self) -> Result<&{v}, Outside> {{ match self {{ Self::{case}(it) => Ok(it), _ => Err(Outside::Tag) }} }}"
                    );
                }
                out.push_str("}\n\n");
                declarations.push(&ty, out);
                continue;
            }
            let fields = self.fields(&ty);
            if !opaque.contains(&ty) {
                out.push_str("#[derive(Clone, Debug)]\n");
            }
            let closed = self.tables.closed;
            _ = writeln!(out, "pub struct {} {{", closed.with_life(&ty, LENT));
            for f in fields.iter().filter(|f| !f.pad) {
                let rust = closed.with_life(&f.rust, LENT);
                // What nobody can name is not for other crates.
                let open = match self.names.is_some_and(|names| names.is_unknown(&f.name)) {
                    true => {
                        out.push_str("/// Not named yet.\n");
                        "pub(crate)"
                    }
                    false => "pub",
                };
                _ = writeln!(out, "{open} {}: {rust},", ident(&f.name));
            }
            out.push_str("}\n\n");
            declarations.push(&ty, out);
        }
        if let Some(context) = self.shared {
            declarations.push(&context.name, context.declare());
        }
        if stops || declarations.contains("Outside") {
            declarations.push("Outside", super::total::OUTSIDE);
        }
        declarations
    }

    /// `types-layout.tsv`: where the original keeps each written field, one row for each. A row
    /// without a field has the size of the whole type. Those of a type with
    /// globals have their addresses.
    pub fn layout(&self, refused: &BTreeMap<String, String>) -> String {
        let mut out = String::from("type\tfield\toffset\tsize\n");
        for ty in self.types() {
            if refused.contains_key(&ty)
                || self.interface(&ty).is_some()
                || self.tables.variants.contains_key(&ty)
            {
                continue;
            }
            if self.tables.globals.iter().all(|g| g.owner != ty) {
                _ = writeln!(out, "{ty}\t\t0\t{}", self.size(&ty));
            }
            for f in self.fields(&ty).iter().filter(|f| !f.pad && f.width != 0) {
                _ = writeln!(out, "{ty}\t{}\t{}\t{}", f.name, f.offset, f.width);
            }
        }
        out
    }

    pub fn signature(&self, name: &str, f: &Owned) -> String {
        let mut life = "";
        let answer = match &f.answer {
            Answer::Unit => None,
            Answer::Bool => Some("bool".into()),
            Answer::Word => Some(f.results[0].clone()),
            Answer::Index { nullable, .. } => Some(match nullable {
                true => "Option<usize>".into(),
                false => "usize".to_owned(),
            }),
            Answer::Object { ty, nullable, root } => {
                let lent = root == LENT;
                life = if lent { "" } else { "'a" };
                let one = match self.is_trait(ty) {
                    _ if lent => format!("&{LENT} {ty}"),
                    true => format!("&'a mut dyn {ty}"),
                    false => format!("&'a {ty}"),
                };
                Some(if *nullable {
                    format!("Option<{one}>")
                } else {
                    one
                })
            }
        };
        let own = if f.context { f.owners } else { 0 };
        let shared = self.shared.filter(|_| f.context);
        let shared = shared.map(|c| format!("{}: &mut {}", super::context::NAME, c.name));
        let args = f.inputs.iter().skip(own);
        let args = args.map(|(name, ty)| match &f.answer {
            Answer::Object { root, .. } if root == name => {
                format!("{name}: {}", ty.replacen('&', "&'a ", 1))
            }
            _ => super::own::parameter(name, ty),
        });
        let args: Vec<_> = shared.into_iter().chain(args).collect();
        let skip = usize::from(answer.is_some());
        let outs = f.results.iter().skip(skip).cloned();
        let all: Vec<String> = answer.into_iter().chain(outs).collect();
        let whole = match &all[..] {
            [one] => one.clone(),
            all => format!("({})", all.join(", ")),
        };
        let arrow = match (f.stops, all.is_empty()) {
            (true, _) => format!(" -> Result<{whole}, Outside>"),
            (false, true) => String::new(),
            (false, false) => format!(" -> {whole}"),
        };
        let life = if life.is_empty() { "" } else { "<'a>" };
        format!("pub fn {name}{life}({}){arrow}", args.join(", "))
    }

    /// A program that compares the group with its lifted form.
    pub fn replay(
        &self,
        names: &BTreeMap<u32, String>,
        raw: &BTreeMap<u32, syn::ItemFn>,
        group: &BTreeMap<u32, Owned>,
        refused: &BTreeMap<String, String>,
        stubs: &BTreeSet<u32>,
    ) -> String {
        let kept = |ty: &str| !refused.contains_key(ty);
        let mut out = String::from(HARNESS);
        out.push_str(&super::unfinished::replay());
        for ty in ["u8", "i8", "u16", "i16", "u32", "i32"] {
            _ = writeln!(
                out,
                "impl Layout for {ty} {{
    const SIZE: u32 = size_of::<{ty}>() as u32;
    fn random(r: &mut Rng) -> Self {{ r.leaf(); r.word() as {ty} }}
    fn store(&self, m: &mut Mem, at: u32) {{ m.leaves.push((at, Self::SIZE)); m.put(at, Self::SIZE, *self as u32) }}
}}"
            );
        }
        out.push_str("\nmod virtual_arguments {\n");
        out.push_str(include_str!("replay/virtual_arguments.rs"));
        out.push_str("}\n");
        // The program's memory has to hold every global of the group.
        let (mut low, mut end) = (LOW, LOW + LOW_SIZE);
        for g in self.tables.globals.iter() {
            // The imports object and that of the tables of functions are no
            // memory: they stand above the mark.
            if [crate::binary::methods::IMPORTS, TABLES].contains(&g.address) {
                continue;
            }
            if g.address < low {
                // One more page, as the first one stands for something else.
                low = (g.address & !0xffff).saturating_sub(0x1_0000);
            }
            end = end.max(g.address + g.bytes);
        }
        for t in self.tables.dispatch {
            low = low.min((t.address & !0xffff).saturating_sub(0x1_0000));
            end = end.max(t.address + t.bytes());
        }
        for (name, old, new) in [("LOW", LOW, low), ("LOW_SIZE", LOW_SIZE, end - low)] {
            let line = |n: u32| format!("const {name}: u32 = {n:#x};");
            out = out.replace(&line(old), &line(new));
        }
        let split = |(_, owner): &&(u32, String)| self.tables.split.contains(owner);
        let reach = self.tables.methods.keys().filter(split);
        if let Some(reach) = reach.map(|(slot, _)| slot * 16 + 16).max() {
            // These objects can be in the heap. Their marks have to stay below
            // those of the imports, and each needs room for its own.
            for (name, old, new) in [
                ("HEAP", "0x1000_0000", "0x0400_0000".to_owned()),
                ("HEAP_SIZE", "0x0080_0000", "0x0200_0000".to_owned()),
                ("REACH", "0", reach.to_string()),
            ] {
                let line = |n: &str| format!("const {name}: u32 = {n};");
                assert!(out.contains(&line(old)), "the harness has {name}");
                out = out.replace(&line(old), &line(&new));
            }
            out.push_str("const _: () = assert!(LOW + LOW_SIZE <= HEAP, \"a global lies in the heap\");\n");
        }
        let mut literals = BTreeSet::from([0]);
        for f in group.values() {
            struct Numbers<'a>(&'a mut BTreeSet<u32>);
            impl<'a> Visit<'a> for Numbers<'_> {
                fn visit_expr(&mut self, e: &'a Expr) {
                    self.0.extend(number(e).map(|n| n as u32));
                    syn::visit::visit_expr(self, e);
                }
            }
            Numbers(&mut literals).visit_block(&f.block);
        }
        literals.extend(self.groups().into_keys());
        let literals: Vec<_> = literals.into_iter().collect();
        let ascii = |n: &u32| n.to_be_bytes().iter().all(u8::is_ascii_alphanumeric);
        let groups: Vec<_> = literals.iter().filter(|n| ascii(n)).collect();
        _ = writeln!(out, "const LITERALS: &[u32] = &{literals:?};");
        let typed: Vec<_> = names.values().map(|n| format!("src/{n}.rs")).collect();
        _ = writeln!(out, "const TYPED: &[&str] = &{typed:?};");
        _ = writeln!(out, "const GROUPS: &[u32] = &{groups:?};");
        let entries: Vec<_> = names.keys().collect();
        _ = writeln!(out, "const ENTRIES: &[u32] = &{entries:?};");
        let out = &mut out;
        let handles = self.handles.map(super::handles::Handles::types);
        for ty in handles.into_iter().flatten().filter(|ty| kept(ty)) {
            _ = writeln!(
                out,
                "impl Layout for {ty} {{ const SIZE: u32 = 4; fn random(r: &mut Rng) -> Self {{ Self(Layout::random(r)) }} fn store(&self, m: &mut Mem, at: u32) {{ self.0.store(m, at); }} }}"
            );
        }
        if let Some(states) = self.states {
            out.push_str(&states.harness(kept));
        }
        let closed = self.tables.closed;
        out.push_str(&closed.harness(
            |ty| {
                let fields = self.fields(ty).into_iter().filter(|f| !f.pad);
                fields.map(|f| (f.name, f.rust)).collect()
            },
            kept,
        ));
        let types = self.types();
        let mut references = self.references_in(&types);
        // A placeholder hands the address of each object to the lifted code.
        let objects = stubs.iter().filter_map(|id| group.get(id));
        let objects = objects.flat_map(|f| &f.inputs[f.owners..]).filter_map(|(_, ty)| {
            let ty = ty.strip_prefix("Option<").and_then(|t| t.strip_suffix('>')).unwrap_or(ty);
            let ty = ty.strip_prefix('&')?;
            let ty = ty.strip_prefix("mut ").unwrap_or(ty);
            ty.starts_with(|c: char| c.is_ascii_uppercase()).then_some(ty)
        });
        references.extend(objects);
        for c in self.held(&types).into_iter().filter(|c| kept(&c.interface)) {
            out.push_str(&c.harness());
        }
        for ty in types.into_iter().filter(|ty| kept(ty)) {
            if let Some(owner) = self.interface(&ty) {
                if ty == TABLES_OWNER {
                    // As the imports, above them in memory.
                    let mut calls = String::new();
                    for ((slot, _), m) in self.tables.methods.iter().filter(|(_, m)| m.owner == ty) {
                        let names = indexed(m);
                        let (arrow, end) = match m.result {
                            Some(_) => (" -> u32", ""),
                            None => ("", ";"),
                        };
                        let id = ((TABLES - crate::binary::methods::IMPORTS) >> 4) + slot;
                        _ = writeln!(
                            calls,
                            "fn {}(&mut self{}){arrow} {{ import({id:#x}, &[{}]){end} }}",
                            m.name,
                            parameters(&names),
                            names.join(", ")
                        );
                    }
                    _ = writeln!(out, "struct Tables;\nimpl {ty} for Tables {{ {calls} }}");
                    continue;
                }
                if ty == crate::binary::methods::IMPORTS_OWNER {
                    // Both sides get the same answers and must make the same calls.
                    let mut calls = String::new();
                    for ((slot, _), m) in self.tables.methods.iter().filter(|(_, m)| m.owner == ty) {
                        let names: Vec<_> =
                            (1..=m.arguments).map(|n| format!("argument_{n}")).collect();
                        let args: String = names.iter().map(|n| format!(", {n}: u32")).collect();
                        _ = writeln!(
                            calls,
                            "fn {}(&mut self{args}) -> u32 {{ import({slot}, &[{}]) }}",
                            m.name,
                            names.join(", ")
                        );
                    }
                    _ = writeln!(out, "struct Imports;\nimpl {ty} for Imports {{ {calls} }}");
                    continue;
                }
                // One stand-in for each interface. A pointer result comes
                // from answers drawn with the case; a number is worked out
                // from the calls so far, the same on both sides.
                let mut reads = String::new();
                let mut members = String::new();
                for (slot, m) in self.open(owner) {
                    let mut args = String::new();
                    let mut pushes = String::new();
                    for (n, (name, ty)) in self.arguments(slot, m).iter().enumerate() {
                        _ = write!(args, ", {name}: {ty}");
                        let value = match ty.as_str() {
                            "u32" => name.clone(),
                            "i32" => format!("{name} as u32"),
                            ty if super::virtuals::reference(ty).is_some() => {
                                format!("virtual_arguments::word({name})")
                            }
                            _ => format!("{name}.0"),
                        };
                        _ = write!(pushes, "self.pass({}, {value}); ", slot * 16 + n as u32);
                    }
                    match &m.result {
                        Some(r) if r == "u32" => _ = writeln!(
                            reads,
                            "fn {}(&mut self{args}) -> u32 {{ {pushes}made(self.id.get() + {}) }}",
                            m.name,
                            slot * 16
                        ),
                        Some(r) => {
                            _ = writeln!(members, "a{slot}: Vec<{r}>,");
                            _ = writeln!(
                                reads,
                                "fn {}(&self{args}) -> &{r} {{ {pushes}one(&self.a{slot}, self.now.get()) }}",
                                m.name
                            );
                        }
                        None => {
                            if m.arguments == 0 {
                                _ = write!(pushes, "self.pass({}, MADE); ", slot * 16 + 15);
                            }
                            _ = writeln!(reads, "fn {}(&mut self{args}) {{ {pushes} }}", m.name);
                        }
                    }
                }
                _ = writeln!(
                    out,
                    "struct Mock{ty} {{ id: std::cell::Cell<u32>, now: std::cell::Cell<usize>, {members} }}
                    impl Mock{ty} {{ fn pass(&self, place: u32, a: u32) {{
                        if place & 15 == 0 {{ self.now.set(a as usize & 3); }}
                        CALLS.with(|c| c.borrow_mut().push((self.id.get() + place, a))); }} }}
                    impl {ty} for Mock{ty} {{ {reads} }}"
                );
                continue;
            }
            if let Some(all) = self.tables.variants.get(&ty) {
                let n = all.len();
                let mut kinds = String::new();
                _ = writeln!(out, "impl Layout for {ty} {{ const SIZE: u32 = 4;");
                _ = writeln!(
                    out,
                    "fn random(r: &mut Rng) -> Self {{
                    static TAKES: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
                    let takes = *TAKES.get_or_init(|| (0..{n}).map(|kind| Rng::takes(|r| _ = Self::of(kind, r))).max().unwrap());
                    let kind = r.kind({n}, &[{}]);
                    let to = r.at + takes;
                    let it = Self::of(kind, r);
                    if !r.quiet {{ r.pass(to); }}
                    it }}",
                    all.iter()
                        .enumerate()
                        .filter_map(|(n, v)| {
                            let mut names = self.tables.owners.originals.iter();
                            let (group, _) = names.find(|(_, ty)| *ty == v)?;
                            let group = group.strip_prefix("tag_")?;
                            let group = <[u8; 4]>::try_from(group.as_bytes()).ok()?;
                            Some(format!("({:#x}, {n})", u32::from_be_bytes(group)))
                        })
                        .collect::<Vec<_>>()
                        .join(", ")
                );
                kinds +=
                    &format!("impl {ty} {{ fn of(kind: u32, r: &mut Rng) -> Self {{ match kind {{");
                for (n, v) in all.iter().enumerate() {
                    let n = if n + 1 == all.len() {
                        "_".into()
                    } else {
                        n.to_string()
                    };
                    let case = camel(&variant(v));
                    kinds += &format!("{n} => Self::{case}({v}::random(r)),\n");
                }
                let record = if references.contains(ty.as_str()) { RECORD_ARGUMENT } else { "" };
                _ = writeln!(out, "fn store(&self, m: &mut Mem, at: u32) {{ {record}match self {{");
                for v in all {
                    let case = camel(&variant(v));
                    _ = writeln!(out, "Self::{case}(it) => it.store(m, at),");
                }
                let most = all.iter().map(|v| self.size(v)).max().unwrap_or(4);
                _ = writeln!(out, "}} }} }}\nconst _: u32 = {most};\n{kinds} }} }} }}");
                continue;
            }
            let fields = self.fields(&ty);
            let root = self.tables.globals.iter().any(|g| g.owner == ty);
            _ = writeln!(
                out,
                "impl Layout for {} {{ const SIZE: u32 = {};",
                closed.with_life(&ty, "'static"),
                self.size(&ty)
            );
            _ = writeln!(
                out,
                "fn random(r: &mut Rng) -> Self {{ let mut it = Self {{"
            );
            for f in fields.iter().filter(|f| !f.pad) {
                let name = ident(&f.name);
                if f.rust == format!("Box<dyn {}>", crate::binary::methods::IMPORTS_OWNER) {
                    _ = writeln!(out, "{name}: Box::new(Imports),");
                } else if f.rust == format!("Box<dyn {TABLES_OWNER}>") {
                    _ = writeln!(out, "{name}: Box::new(Tables),");
                } else if let Some((of, owner)) = self.boxed(&f.rust) {
                    let mut answers = String::new();
                    for (slot, m) in self.open(owner) {
                        if m.result.as_deref().is_some_and(|r| r != "u32") {
                            _ = write!(answers, "a{slot}: r.few(), ");
                        }
                    }
                    // It gets its address when it is stored.
                    _ = writeln!(
                        out,
                        "{name}: Box::new(Mock{of} {{ id: std::cell::Cell::new(0), now: std::cell::Cell::new(0), {answers} }}),"
                    );
                } else if closed.kind_of(&ty, &f.name).is_some() {
                    _ = writeln!(out, "{name}: any_table(r),");
                } else if f.rust.starts_with("Option<") && !f.rust.contains("dyn ") {
                    _ = writeln!(out, "{name}: None,");
                } else if f.name == "group" {
                    _ = writeln!(out, "{name}: r.group(),");
                } else {
                    _ = writeln!(out, "{name}: Layout::random(r),");
                }
            }
            _ = writeln!(out, "}};");
            for f in fields.iter().filter(|f| !f.pad) {
                if let Some(n) = self.tables.constants.get(&(ty.clone(), f.name.clone())) {
                    _ = writeln!(out, "it.{} = {n};", ident(&f.name));
                }
            }
            for f in fields.iter().filter(|f| !f.pad) {
                if let Some(set) = closed.object(f.offset).filter(|_| root) {
                    _ = writeln!(out, "it.{}.{set};", ident(&f.name));
                }
                let Some(buffer) = self.tables.positions.get(&(ty.clone(), f.name.clone())) else {
                    continue;
                };
                if !self.lists(buffer) {
                    continue;
                }
                let name = ident(&f.name);
                _ = writeln!(out, "it.{name} = within(it.{name}, it.{buffer}.len());");
            }
            _ = writeln!(out, "it }}\nfn store(&self, m: &mut Mem, at: u32) {{");
            if references.contains(ty.as_str()) {
                out.push_str(RECORD_ARGUMENT);
            }
            if let Some([table, index, to]) = closed.watched(&ty, |f| self.at(&ty, f)) {
                _ = writeln!(out, "m.watched.push([at + {table}, at + {index}, at + {to}]);");
            }
            if self.tables.split.contains(&ty) {
                if !self.tables.boxes.contains(&ty)
                    && self.tables.direct.keys().any(|(_, owner)| *owner == ty)
                {
                    _ = writeln!(out, "m.object(at);");
                }
                out.push_str(&self.direct(&ty, raw, group));
            }
            let led = |f: &Field| self.tables.positions.get(&(ty.clone(), f.name.clone()));
            for f in fields.iter().filter(|f| !f.pad && led(f).is_none()) {
                let name = ident(&f.name);
                if f.width == 0 {
                    let kept =
                        format!("let at_{name} = m.take(4); self.{name}.store(m, at_{name});");
                    _ = writeln!(out, "{kept}");
                    continue;
                }
                let at = if root {
                    format!("{:#x}", f.offset)
                } else {
                    format!("at + {}", f.offset)
                };
                if f.rust == format!("Box<dyn {}>", crate::binary::methods::IMPORTS_OWNER)
                    || f.rust == format!("Box<dyn {TABLES_OWNER}>")
                {
                    continue;
                }
                if let Some((of, owner)) = self.boxed(&f.rust) {
                    _ = writeln!(
                        out,
                        "let id = {at}; let mock = unsafe {{ &*(&raw const *self.{name} as *const Mock{of}) }}; mock.id.set(id); m.object(id);"
                    );
                    for (slot, m) in self.open(owner) {
                        let (place, count) = (slot * 16, m.arguments);
                        match m.result.as_deref() {
                            Some("u32") => _ = writeln!(out, "m.method(id, {place}, 2, 0, 0, {count});"),
                            Some(_) => _ = writeln!(out, "m.answers(id, {place}, &mock.a{slot}, {count});"),
                            None => _ = writeln!(out, "m.method(id, {place}, 0, 0, 0, {count});"),
                        }
                    }
                    continue;
                }
                if closed.kind_of(&ty, &f.name).is_some() {
                    _ = writeln!(out, "m.link({at}, table(self.{name}));");
                    continue;
                }
                if f.rust.starts_with("Option<") && !f.rust.contains("dyn ") {
                    _ = writeln!(
                        out,
                        "let to = self.{name}.map_or(0, |x| m.placed[&place(x)]); m.link({at}, to);"
                    );
                    continue;
                }
                let linked = f.rust.starts_with(|c: char| c.is_ascii_uppercase())
                    && {
                        let inner = self.inside(&f.rust);
                        !f.rust.starts_with("Vec<")
                            && !matches!(self.tables.owners.types.get(&ty).and_then(|o| o
                            .fields
                            .iter()
                            .find(|x| x.name == f.name)), Some(x) if matches!(x.kind, Kind::Owner(_)))
                            && !(root
                                && self.tables.globals.iter().any(|g| {
                                    g.owner == ty && g.field == f.name && g.kind != "pointer"
                                }))
                            && !inner.is_empty()
                    };
                if linked {
                    // The original keeps only its address here.
                    let to = &f.rust;
                    let most = match self.tables.variants.get(to) {
                        Some(all) => all.iter().map(|v| self.size(v)).max().unwrap_or(4),
                        None => self.size(to),
                    };
                    _ = writeln!(
                        out,
                        "let to = m.take({most}); m.link({at}, to); m.placed.insert(place(&self.{name}), to); self.{name}.store(m, to);"
                    );
                } else {
                    _ = writeln!(out, "self.{name}.store(m, {at});");
                }
            }
            // The original keeps the address of the element.
            for f in fields.iter().filter(|f| !f.pad) {
                let Some(buffer) = led(f) else { continue };
                let row = fields.iter().find(|x| x.name == *buffer);
                if row.is_none_or(|x| x.pad && x.width == 0) {
                    // Nothing uses the buffer, so the position is a number.
                    let (name, at) = (ident(&f.name), f.offset);
                    _ = writeln!(out, "self.{name}.store(m, at + {at});");
                    continue;
                }
                let from = match row {
                    Some(x) if x.width != 0 => format!("at + {}", x.offset),
                    _ => format!("at_{buffer}"),
                };
                let size = self.size_of(&self.element(&ty, buffer));
                let (name, at) = (ident(&f.name), f.offset);
                _ = writeln!(
                    out,
                    "let to = m.peek({from}).wrapping_add(self.{name}.wrapping_mul({size})); m.link(at + {at}, to);"
                );
            }
            for ((child, back), link) in self.tables.parents {
                let row = fields.iter().find(|f| f.name == link.through);
                let own = self.tables.owners.types.get(child);
                let own = own.and_then(|o| o.fields.iter().find(|f| f.name == *back));
                if let (true, Some(row), Some(own)) = (link.owner == ty, row, own) {
                    let (from, to) = (row.offset, own.offset);
                    // Only if the owner leads there at all.
                    _ = writeln!(
                        out,
                        "let to = m.peek(at + {from}); if to >= HEAP {{ m.link(to + {to}, at); }}"
                    );
                }
            }
            _ = writeln!(out, "_ = at; }} }}");
        }
        _ = writeln!(out, "struct World {{");
        let roots: BTreeSet<_> = self.roots().into_iter().filter(|ty| kept(ty)).collect();
        let available = |ty: &str| roots.contains(ty);
        for o in &roots {
            _ = writeln!(out, "{}: {},", snake(&o), closed.with_life(&o, "'static"));
        }
        _ = writeln!(
            out,
            "}}\nimpl World {{ fn random(r: &mut Rng) -> Self {{ let mut w = Self {{"
        );
        for o in &roots {
            _ = writeln!(out, "{}: Layout::random(r),", snake(&o));
        }
        _ = writeln!(out, "}};");
        for o in &roots {
            out.push_str(&closed.lend(o, &format!("w.{}", snake(o)), available));
        }
        _ = writeln!(out, " w }}\nfn store(&self, m: &mut Mem) {{");
        // What is borrowed has its address before what borrows it.
        let (last, first): (Vec<_>, Vec<_>) =
            roots.iter().partition(|o| closed.holders.contains(*o));
        for o in first.into_iter().chain(last) {
            _ = writeln!(out, "self.{}.store(m, 0);", snake(&o));
        }
        _ = writeln!(out, "}} }}");
        // A placeholder is no clean function: only its callers are compared.
        let cases = || group.iter().filter(|(id, _)| !stubs.contains(id));
        for (id, f) in cases() {
            self.case(
                out,
                &names[id],
                *id,
                &raw[id],
                f,
                !references.is_empty(),
                !stubs.is_empty(),
                available,
            );
        }
        _ = writeln!(
            out,
            "fn main() {{ guest_memory::Unfinished::install(&ReplayUnfinished); on_replay_stack(replay_main); }}\nfn replay_main() {{ let only: Vec<String> = std::env::args().skip(1).collect();"
        );
        for (id, f) in cases() {
            let blocks = blocks(&f.block);
            _ = writeln!(
                out,
                "run(&only, \"{id:08x}\", {id}, {blocks}, case_{id:08x});"
            );
        }
        _ = writeln!(out, "}}");
        out.clone()
    }

    /// A word as the input of a function that is no reference.
    pub fn given(&self, id: u32, name: &str, ty: &str, word: &str) -> String {
        match ty {
            "u32" => word.to_owned(),
            "f32" => format!("f32::from_bits({word})"),
            "bool" => format!("{word} as u8 != 0"),
            super::options::TYPE => {
                let was = &self.options.unwrap().inputs[&(id, name.to_owned())];
                super::options::Options::read(was, word)
            }
            ty if self.is_handle(ty) => format!("{ty}({word})"),
            ty => format!("{word} as {ty}"),
        }
    }

    /// The original calls these methods through its table, so its memory leads
    /// each one to the lifted form of the only function there.
    fn direct(
        &self,
        ty: &str,
        raw: &BTreeMap<u32, syn::ItemFn>,
        group: &BTreeMap<u32, Owned>,
    ) -> String {
        let mut out = String::new();
        for ((slot, owner), id) in &self.tables.direct {
            // What calls one that was refused is refused itself.
            let (true, true, Some(f)) = (owner == ty, group.contains_key(id), raw.get(id)) else {
                continue;
            };
            let m = &self.tables.methods[&(*slot, owner.clone())];
            let mut args = Vec::new();
            for i in &f.sig.inputs {
                let syn::FnArg::Typed(t) = i else { continue };
                let name = text(&t.pat);
                let word = name.strip_prefix("arg_").and_then(|n| n.parse::<u32>().ok());
                match word {
                    _ if name == "memory" => {}
                    _ if name == "ecx" => args.push("id".to_owned()),
                    // As in the typed call.
                    _ if name == "eax" || name == "edx" => args.push("0".to_owned()),
                    Some(n) if (1..=m.arguments).contains(&n) => args.push(format!("a[{}]", n - 1)),
                    _ => args.push(String::new()),
                }
            }
            if super::own::several(&f.sig.output) || args.contains(&String::new()) {
                // Nor can such a function be called as a method.
                continue;
            }
            let output = text(&f.sig.output);
            let fallible = output.contains("Result");
            if fallible {
                args.push("m".into());
            }
            let call = format!("lifted::{}({})", f.sig.ident, args.join(", "));
            let call = match (fallible, output.contains("u32")) {
                (true, true) => call,
                (true, false) => format!("{call}.map(|_| 0)"),
                (false, true) => format!("Ok({call})"),
                (false, false) => format!("{{ {call}; Ok(0) }}"),
            };
            let (place, count, result) = (slot * 16, m.arguments, m.result.is_some());
            _ = writeln!(
                out,
                "m.direct(at, {place}, {count}, {result}, |m, id, a| {call});"
            );
        }
        out
    }

    fn case(
        &self,
        out: &mut String,
        name: &str,
        id: u32,
        raw: &syn::ItemFn,
        f: &Owned,
        reference_arguments: bool,
        unfinished: bool,
        available: impl Fn(&str) -> bool,
    ) {
        // The objects behind handles are the last inputs, in this order. All
        // objects have their addresses first, then the handles are set, and
        // then everything is stored.
        let links = self.known.links.get(&id).into_iter().flatten();
        let own = f.inputs.len() - links.clone().count();
        let links: Vec<Behind> = links
            .enumerate()
            .map(|(n, (key, link))| Behind {
                key,
                link,
                name: format!("behind_{n}"),
                written: self.known.written.contains(&(id, key.clone())),
            })
            .collect();
        // Every object that a handle could lead to: what it is, its type and
        // its address, and what the function calls it.
        let mut objects: Vec<Object> = Vec::new();
        let roots = self.known.roots.get(&id).into_iter().flatten();
        for (root, written) in roots {
            let written = *written || self.placed.is_some_and(|p| p.changes(root));
            for g in self.tables.globals.iter().filter(|g| snake(&g.owner) == *root) {
                if g.kind != "pointer" && g.array.is_none() {
                    objects.push(Object {
                        path: format!("w.{root}.{}", text(&ident(&g.field))),
                        ty: g.rust_type.clone(),
                        at: format!("{:#x}", g.address),
                        root: None,
                        written,
                    });
                }
            }
        }
        // Statements that run once the handles are set.
        let mut stores = String::from("w.store(a);\n");
        // The same for the other side.
        let mut again = String::new();
        let mut stores_again = String::from("w.store(b);");
        for Behind { link, name, .. } in &links {
            let ty = &link.ty;
            _ = write!(again, "let link_at_{name} = b.take({ty}::SIZE); ");
        }
        _ = writeln!(
            out,
            "fn case_{id:08x}(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {{\nlet strict = r.below(2) == 0;\nlet mut w = World::random(r);"
        );
        for Behind { link, name, .. } in &links {
            _ = writeln!(out, "let link_at_{name} = a.take({}::SIZE);", link.ty);
        }
        let mut raw_args = Vec::new();
        let mut takes_memory = false;
        for i in &raw.sig.inputs {
            let syn::FnArg::Typed(t) = i else { continue };
            let name = text(&t.pat);
            if name == "memory" {
                takes_memory = true;
            } else {
                raw_args.push(format!("raw_{name}"));
            }
        }
        let mut args = Vec::new();
        let mut high = Vec::new();
        if let Some(c) = self.shared.filter(|_| f.context) {
            let fields = c.fields.iter().map(|(name, (field, ty))| {
                let by = if ty.starts_with("&mut") { "&mut " } else { "&" };
                format!("{field}: {by}w.{name}")
            });
            let fields = fields.collect::<Vec<_>>().join(", ");
            args.push(format!("&mut {} {{ {fields} }}", c.name));
        }
        let mut lifted = raw_args.clone().into_iter();
        for (n, (name, ty)) in f.inputs[..own].iter().enumerate() {
            if n < f.owners && f.context {
                continue;
            }
            if n < f.owners {
                let by = if ty.starts_with("&mut") { "&mut " } else { "&" };
                args.push(match self.tables.closed.lends(name) {
                    true => format!("lend(&w.{name})"),
                    false => format!("{by}w.{name}"),
                });
                continue;
            }
            // Both list the inputs in the same order. A u64 consumes two words.
            let raw_name = lifted.next().unwrap();
            if ty == "u64" {
                let high = lifted.next().unwrap();
                _ = writeln!(
                    out,
                    "let {raw_name}: u32 = r.word(); let {high}: u32 = r.word();"
                );
                args.push(format!("u64::from({raw_name}) | (u64::from({high}) << 32)"));
                continue;
            }
            if let Some(inner) = ty.strip_prefix('&') {
                let name = format!("object_{n}");
                let inner = inner.trim_start_matches("mut ");
                let by = if ty.starts_with("&mut") { "&mut " } else { "&" };
                if let Some(element) = super::own::element(inner) {
                    _ = writeln!(
                        out,
                        "let mut {name}: Vec<{element}> = Layout::random(r);"
                    );
                    _ = writeln!(stores, "let {raw_name} = store_row(&{name}, a);");
                    _ = write!(stores_again, "store_row(&{name}, b);");
                    args.push(format!("{by}{name}"));
                    continue;
                }
                let given = raw_name.trim_start_matches("raw_").to_owned();
                _ = writeln!(
                    out,
                    "let mut {name} = {inner}::random(r); {} let at_{raw_name} = a.take({inner}::SIZE);",
                    self.tables.closed.lend(inner, &name, &available),
                );
                _ = write!(again, "let at_{raw_name} = b.take({inner}::SIZE); ");
                _ = writeln!(
                    stores,
                    "let {raw_name} = at_{raw_name}; {name}.store(a, {raw_name});"
                );
                _ = write!(stores_again, "{name}.store(b, at_{raw_name});");
                objects.push(Object {
                    path: name.clone(),
                    ty: inner.to_owned(),
                    at: format!("at_{raw_name}"),
                    root: Some(given.clone()),
                    written: ty.starts_with("&mut"),
                });
                // The original takes the object that this one owns.
                let links = self.tables.parents.values();
                let link = links.clone().find(|link| link.owner == inner);
                if let (true, Some(link)) = (self.known.raised.contains(&(id, given)), link) {
                    let fields = self.fields(inner);
                    let held = fields.iter().find(|f| f.name == link.through);
                    let at = held.map_or(0, |f| f.offset);
                    _ = writeln!(stores, "let {raw_name} = a.peek({raw_name} + {at});");
                }
                args.push(format!("{by}{name}"));
                continue;
            }
            // An input that is a handle has the address of its object.
            let handle = |l: &&Behind| {
                l.link.tail.is_empty() && raw_name.strip_prefix("raw_") == Some(l.link.root.as_str())
            };
            if let Some(l) = links.iter().find(handle) {
                _ = writeln!(stores, "let {raw_name}: u32 = link_to_{};", l.name);
                args.push(self.given(id, name, ty, &raw_name));
                continue;
            }
            let from = if ty == "f32" {
                "r.float().to_bits()"
            } else {
                "r.word()"
            };
            _ = writeln!(out, "let {raw_name}: u32 = {from};");
            if self.is_handle(ty) && self.handles.unwrap().lists.values().any(|t| t == ty) {
                high.push(raw_name.clone());
            }
            args.push(self.given(id, name, ty, &raw_name));
        }
        for l in &links {
            let (name, ty) = (&l.name, &l.link.ty);
            _ = writeln!(
                out,
                "let mut {name} = {ty}::random(r); {}",
                self.tables.closed.lend(ty, name, &available),
            );
            _ = writeln!(stores, "{name}.store(a, link_at_{name});");
            _ = write!(stores_again, "{name}.store(b, link_at_{name});");
            args.push(match l.written {
                true => format!("(link_to_{name} != 0).then_some(&mut {name})"),
                false => format!("(link_to_{name} != 0).then_some(link_{name})"),
            });
        }
        // The roots that the world has, by the name that a handle gives.
        let world: BTreeSet<String> = match links.is_empty() {
            true => BTreeSet::new(),
            false => (self.roots().into_iter())
                .filter(|ty| available(ty))
                .map(|ty| snake(&ty))
                .collect(),
        };
        let shared = self.lead(out, &links, &objects, &world);
        out.push_str(&stores);
        out.push_str(&self.check(&links, &objects, &world));
        // An index with the top bit of its half set is before the list.
        let high = high.iter().map(|raw| {
            format!(
                "if {raw} as u16 > 0x7fff && {raw} != u32::MAX {{ note(\"index above 0x7fff\"); }}"
            )
        });
        let high: String = high.collect();
        // None if the original left the memory made up for it.
        let fallible = text(&raw.sig.output).contains("Result");
        let (open, close) = match fallible {
            true => ("", ".ok()"),
            false => ("Some(", ")"),
        };
        // A function may fail without memory, as a division does.
        if fallible && takes_memory {
            raw_args.push("a".into());
        }
        _ = writeln!(out, "r.value(); a.local_seed = u64::from(r.next()); LOCAL_SEED.with(|seed| seed.set(a.local_seed)); a.arm(strict);");
        // Each side has its own list of the calls of unfinished functions.
        if unfinished {
            _ = writeln!(out, "lifted::unfinished_start(a.local_seed);");
        }
        _ = writeln!(
            out,
            "let raw = match lifted::replay_limit::run(|| {open}lifted::{}({}){close}) {{
                Ok(raw) => raw,
                Err(why) => match why.downcast::<lifted::replay_limit::Limit>() {{
                    Ok(limit) => return Verdict::Limit(*limit),
                    Err(other) => std::panic::resume_unwind(other),
                }},
            }};
            if let Some(limit) = a.limit {{ return Verdict::Limit(limit); }}",
            raw.sig.ident,
            raw_args.join(", ")
        );
        if unfinished {
            _ = writeln!(out, "let unfinished = lifted::unfinished_start(a.local_seed);");
        }
        if let Answer::Object { root, .. } = &f.answer {
            let held = self
                .tables
                .globals
                .iter()
                .filter(|g| snake(&g.owner) == *root && self.lists(&g.field));
            for g in held {
                _ = writeln!(
                    out,
                    "let at_{} = &raw const {}w.{root}.{} as *const ();",
                    g.field,
                    if self.is_trait(&g.rust_type) { "*" } else { "" },
                    g.field
                );
            }
        }
        _ = writeln!(
            out,
            "CALLS.with(|c| c.borrow_mut().clear()); SELECTS.with(|s| s.borrow_mut().clear()); HITS.with(|h| h.borrow_mut().clear()); KINDS.with(|k| k.borrow_mut().clear()); LOCAL_RESULTS.with(|r| r.borrow_mut().clear()); STEPS.with(|s| s.set(0)); BEYOND.with(|b| b.set(false)); {high}{shared}"
        );
        if reference_arguments {
            out.push_str("virtual_arguments::start(&a.placed);\n");
        }
        let wrap = |body: &str| format!("lifted::replay_limit::run(|| {body})");
        let call = match self.placed {
            Some(placed) => placed.world_call(id, f, &args[f.owners..]),
            None => format!("{name}::{name}({})", args.join(", ")),
        };
        let parts = f.results.len();
        let outs = parts - usize::from(f.answer != Answer::Unit);
        let raw_first = if outs == 0 { "raw" } else { "raw.0" };
        let first = if parts > 1 { "own.0" } else { "own" };
        let mut base = String::new();
        let same = match &f.answer {
            Answer::Unit => "true".into(),
            Answer::Bool => format!("({raw_first} as u8) == u8::from({first})"),
            Answer::Word if f.results[0] == super::options::TYPE => {
                let was = &self.options.unwrap().results[&id];
                format!(
                    "{} == {first}",
                    super::options::Options::read(was, raw_first)
                )
            }
            Answer::Word if f.results[0] == "f32" => format!("{raw_first} == {first}.to_bits()"),
            Answer::Word if f.results[0] == "u64" => {
                format!("raw.0 == {first} as u32 && raw.1 == ({first} >> 32) as u32")
            }
            // Callers read no more than this type of it.
            Answer::Word => format!("{raw_first} as {} == {first}", f.results[0]),
            Answer::Index {
                owner,
                field,
                ty,
                nullable,
            } => {
                let g = self
                    .tables
                    .globals
                    .iter()
                    .find(|g| g.owner == *owner && g.field == *field);
                // A list that no global holds has no base to compare with yet:
                // such a result counts as different, never as equal.
                let size = self.size(ty);
                let i = if *nullable { "i" } else { "own" };
                let one = match g {
                    Some(g) => {
                        base = format!("let base = a.peek({:#x});", g.address);
                        format!("{raw_first} == base + {i} as u32 * {size}")
                    }
                    None => format!(
                        "{{ _ = ({raw_first}, {i}); note(\"result in a list that no global holds\"); false }}"
                    ),
                };
                if *nullable {
                    format!("match {first} {{ None => {raw_first} == 0, Some(i) => {one} }}")
                } else {
                    one
                }
            }
            Answer::Object { root, nullable, .. } if root == LENT => {
                let one = |own: &str| format!("a.placed.get(&{own}) == Some(&{raw_first})");
                match nullable {
                    true => format!(
                        "match {first} {{ None => {raw_first} == 0, Some(x) => {} }}",
                        one("x")
                    ),
                    false => one(first),
                }
            }
            Answer::Object { root, nullable, .. } => {
                let held = self
                    .tables
                    .globals
                    .iter()
                    .filter(|g| snake(&g.owner) == *root && self.lists(&g.field));
                let arms: Vec<_> = held
                    .map(|g| {
                        format!(
                            "({raw_first} == {:#x} && {first} == {})",
                            g.address,
                            match nullable {
                                true => format!("Some(at_{})", g.field),
                                false => format!("at_{}", g.field),
                            }
                        )
                    })
                    .collect();
                let arms = arms.join(" || ");
                match nullable {
                    true => format!("({raw_first} == 0 && {first}.is_none()) || {arms}"),
                    false => arms,
                }
            }
        };
        let call = match &f.answer {
            Answer::Object { root, nullable, .. } => {
                let at = match root == LENT {
                    true => "place(x)",
                    false => "&raw const *x as *const ()",
                };
                wrap(&match (f.stops, nullable) {
                    (true, true) => format!("{call}.map(|x| x.map(|x| {at}))"),
                    (true, false) | (false, true) => format!("{call}.map(|x| {at})"),
                    (false, false) => format!("{{ let x = {call}; {at} }}"),
                })
            }
            _ => wrap(&call),
        };
        // No input may end in a panic, whether or not there is a result to
        // compare with.
        let stores = format!("{again}{stores_again}");
        // The original may only reckon the address, and never look there.
        let reckoned = match &f.answer {
            Answer::Object { ty, root, .. } if root == LENT => format!(
                "if let (Verdict::Error, Some(raw)) = (&verdict, &raw) && !a.has::<{ty}>({}) {{ return Verdict::Stopped(\"divergent tag, the original went on\"); }}",
                if outs == 0 { "*raw" } else { "raw.0" }
            ),
            _ => String::new(),
        };
        let stop = match f.stops {
            true => format!(
                "let own = match own {{ Ok(own) => own, Err(why) => {{ {stores} let verdict = stopped(why, raw.is_none(), a, b); {reckoned} return verdict; }} }};"
            ),
            false => String::new(),
        };
        _ = writeln!(
            out,
            "let own = match {call} {{ Ok(own) => own, Err(why) => return ended(why, raw.is_some()) }};\n{stop}\nlet Some(raw) = raw else {{ return Verdict::Skip }};\n{base}"
        );
        _ = writeln!(out, "let mut same = {same}; _ = (&raw, &own);");
        for n in 0..outs {
            let own = if parts > 1 {
                format!("own.{}", n + parts - outs)
            } else {
                "own".into()
            };
            _ = writeln!(out, "same &= raw.{} == {own} as u32;", n + 1);
        }
        let calls = match unfinished {
            true => "if lifted::unfinished_start(0) != unfinished { return Verdict::Calls }\n",
            false => "",
        };
        _ = writeln!(
            out,
            "{stores}\nif !same {{ return Verdict::Result }}\n{calls}a.compare(b) }}"
        );
    }

    /// Set every handle that a function follows. Now and then one leads to an
    /// object that the function has already, if it writes neither. Returns the
    /// statement that notes such a case.
    fn lead(
        &self,
        out: &mut String,
        links: &[Behind],
        objects: &[Object],
        world: &BTreeSet<String>,
    ) -> String {
        if links.is_empty() {
            return String::new();
        }
        // Which handle leads to what else: the object and its address.
        let mut shared: Vec<(usize, String, String)> = Vec::new();
        for (n, l) in links.iter().enumerate().filter(|(_, l)| !l.written) {
            let others = objects.iter().filter(|o| !o.written);
            let others = others.map(|o| (o.path.clone(), &o.ty, o.at.clone()));
            let before = links[..n].iter().filter(|l| !l.written);
            let before =
                before.map(|l| (l.name.clone(), &l.link.ty, format!("link_at_{}", l.name)));
            for (path, ty, at) in others.chain(before) {
                for (way, offset) in self.within(&l.link.ty, ty) {
                    shared.push((n, format!("{path}{way}"), format!("{at} + {offset}")));
                }
            }
        }
        let count = shared.len();
        let names = |head: &str| -> String {
            links.iter().map(|l| format!("{head}{}, ", l.name)).collect()
        };
        _ = writeln!(out, "let twice_at = r.below({}) as usize;", 4 * count.max(1));
        let mut sets = String::new();
        let mut objects_of = String::new();
        for n in (0..count).map(Some).chain([None]) {
            let case = n.map_or("_".to_owned(), |n| n.to_string());
            _ = write!(sets, "{case} => {{ ");
            // The object that each handle leads to here, and the place of the
            // handle, if it is in an object.
            let mut paths: Vec<String> = Vec::new();
            let mut places: Vec<Option<String>> = Vec::new();
            for (i, l) in links.iter().enumerate() {
                let root = links[..i].iter().position(|to| *to.key == l.link.root);
                let root = match root {
                    Some(to) => Some(paths[to].clone()),
                    None => objects_path(objects, &l.link.root, world),
                };
                let selected = l.link.selection.as_ref().and_then(|s| Some(s.replay(root.as_ref()?)));
                let place = match l.link.tail.is_empty() {
                    true => None,
                    false if selected.is_some() => selected.as_ref().map(|(p, _)| p.clone()),
                    false => root.map(|root| format!("{root}{}", l.link.tail)),
                };
                let twin = place
                    .as_ref()
                    .and_then(|p| places.iter().position(|other| other.as_ref() == Some(p)));
                let other = n.map(|n| &shared[n]).filter(|other| other.0 == i);
                let (path, to) = match (twin, other) {
                    // It is one handle, found on two ways.
                    (Some(m), _) => (paths[m].clone(), format!("link_to_{}", links[m].name)),
                    (None, Some((_, path, at))) => (path.clone(), at.clone()),
                    (None, None) => (
                        l.name.clone(),
                        format!("if r.below(4) == 0 {{ 0 }} else {{ link_at_{} }}", l.name),
                    ),
                };
                if let Some((place, valid)) = selected {
                    // A missing row has no handle to initialize. Let both
                    // implementations execute, including exits before lookup.
                    _ = write!(sets, "let link_to_{}: u32 = if {valid} {{ let to = {to}; lead_to(&mut {place}, to); to }} else {{ 0 }}; ", l.name);
                } else {
                    _ = write!(sets, "let link_to_{}: u32 = {to}; ", l.name);
                }
                if l.link.selection.is_none() && let Some(place) = &place {
                    _ = write!(sets, "lead_to(&mut {place}, link_to_{}); ", l.name);
                }
                paths.push(path);
                places.push(place);
            }
            _ = writeln!(sets, "({}) }}", names("link_to_"));
            let refs = links.iter().zip(&paths).filter(|(l, _)| !l.written);
            let refs: String = refs.map(|(_, path)| format!("&{path}, ")).collect();
            _ = writeln!(objects_of, "{case} => ({refs}),");
        }
        _ = writeln!(
            out,
            "let ({}) = match twice_at {{\n{sets}}};",
            names("link_to_")
        );
        let read = links.iter().filter(|l| !l.written);
        let read: String = read.map(|l| format!("link_{}, ", l.name)).collect();
        if !read.is_empty() {
            _ = writeln!(out, "let ({read}) = match twice_at {{\n{objects_of}}};");
        }
        match count {
            0 => String::new(),
            _ => format!("if twice_at < {count} {{ note(\"{SHARED}\"); }}"),
        }
    }

    /// Check that each handle comes with the object that it leads to, by where
    /// the objects are stored.
    fn check(&self, links: &[Behind], objects: &[Object], world: &BTreeSet<String>) -> String {
        if links.is_empty() {
            return String::new();
        }
        let mut places = String::new();
        let behind = links
            .iter()
            .map(|l| (l.name.clone(), &l.link.ty, format!("link_at_{}", l.name)));
        let all = objects.iter().map(|o| (o.path.clone(), &o.ty, o.at.clone()));
        let all: Vec<_> = all.chain(behind).collect();
        let wanted: BTreeSet<&String> = links.iter().map(|l| &l.link.ty).collect();
        for (path, ty, at) in &all {
            for wanted in &wanted {
                for (way, offset) in self.within(wanted, ty) {
                    _ = write!(places, "((&raw const {path}{way}).cast(), {at} + {offset}), ");
                }
            }
        }
        let mut out = format!("let stored_places: Vec<(*const (), u32)> = vec![{places}];\n");
        for l in links {
            let name = &l.name;
            let object = match l.written {
                true => format!("&{name}"),
                false => format!("link_{name}"),
            };
            let root = links.iter().find(|to| *to.key == l.link.root);
            let root = match root {
                Some(to) if to.written => Some(to.name.clone()),
                Some(to) => Some(format!("link_{}", to.name)),
                None => objects_path(objects, &l.link.root, world),
            };
            let word = match (root.filter(|_| !l.link.tail.is_empty()), &l.link.selection) {
                (Some(root), Some(selection)) => {
                    let (place, valid) = selection.replay(&root);
                    format!("if {valid} {{ led_to(&{place}) }} else {{ 0 }}")
                }
                (Some(root), None) => format!("led_to(&{root}{})", l.link.tail),
                (None, _) => format!("link_to_{name}"),
            };
            _ = writeln!(
                out,
                "goes_with({word}, (link_to_{name} != 0).then_some({object}), &stored_places);"
            );
        }
        out
    }
}

/// What the replay notes when a handle leads to an object that the function
/// has already.
const SHARED: &str = "one object twice";

/// An object behind a handle of a function that is replayed.
struct Behind<'a> {
    key: &'a String,
    link: &'a super::own::Link,
    /// What the replay calls the object. No input is called that.
    name: String,
    written: bool,
}

/// Another object of the function, or a part of a global.
struct Object {
    path: String,
    ty: String,
    at: String,
    /// The input that it is.
    root: Option<String>,
    written: bool,
}

/// Where an input or owner is in a replay: an input, or a root that the
/// world keeps. A handle under any other root is set by its number alone.
fn objects_path(objects: &[Object], root: &str, world: &BTreeSet<String>) -> Option<String> {
    let input = objects.iter().find(|o| o.root.as_deref() == Some(root));
    match input {
        Some(o) => Some(o.path.clone()),
        None => world.contains(root).then(|| format!("w.{root}")),
    }
}

pub(super) fn camel_or_empty(name: &str) -> String {
    if name.is_empty() {
        return String::new();
    }
    camel(name)
}

pub(super) fn camel(name: &str) -> String {
    name.split('_')
        .map(|w| w[..1].to_uppercase() + &w[1..])
        .collect()
}

/// Count each side of every branch, and mark it when it runs. The parts of a
/// joined test are marked too, so that the replay can see it come closer.
pub(super) fn instrument(id: u32, b: &mut syn::Block) {
    struct Mark(u32, usize, usize);
    impl VisitMut for Mark {
        fn visit_block_mut(&mut self, b: &mut syn::Block) {
            let (id, n) = (self.0, self.1);
            self.1 += 1;
            for s in &mut b.stmts {
                if let Stmt::Expr(Expr::If(i), _) = s
                    && i.else_branch.is_none()
                {
                    i.else_branch = Some((Default::default(), Box::new(parse_quote!({}))));
                }
            }
            visit_mut::visit_block_mut(self, b);
            b.stmts.insert(0, parse_quote!(crate::hit(#id, #n);));
        }

        fn visit_expr_binary_mut(&mut self, b: &mut syn::ExprBinary) {
            visit_mut::visit_expr_binary_mut(self, b);
            if !matches!(b.op, syn::BinOp::And(_) | syn::BinOp::Or(_)) {
                return;
            }
            for e in [&mut b.left, &mut b.right] {
                let joined = matches!(&**e, Expr::Binary(b)
                    if matches!(b.op, syn::BinOp::And(_) | syn::BinOp::Or(_)));
                if !joined {
                    let (id, n) = (self.0, self.2);
                    self.2 += 1;
                    **e = parse_quote!(crate::part(#id, #n, #e));
                }
            }
        }
    }
    Mark(id, 0, 0).visit_block_mut(b);
}

fn blocks(b: &syn::Block) -> usize {
    let mut b = b.clone();
    instrument(0, &mut b);
    text(&b).matches("crate :: hit").count()
}

/// Mark the entry and each branch arm of the lifted body, before it is bound.
pub(super) fn instrument_original(entry: u32, body: &mut syn::Block) -> usize {
    struct Marks {
        entry: u32,
        next: usize,
    }

    impl VisitMut for Marks {
        fn visit_expr_mut(&mut self, expr: &mut Expr) {
            visit_mut::visit_expr_mut(self, expr);
            if matches!(expr, Expr::While(_)) {
                let (entry, n) = (self.entry, self.next);
                self.next += 1;
                *expr = parse_quote!({ #expr; crate::replay_limit::mark(#entry, #n); });
            }
        }

        fn visit_block_mut(&mut self, block: &mut syn::Block) {
            let (entry, n) = (self.entry, self.next);
            self.next += 1;
            visit_mut::visit_block_mut(self, block);
            block
                .stmts
                .insert(0, parse_quote!(crate::replay_limit::mark(#entry, #n);));
        }

        fn visit_expr_if_mut(&mut self, branch: &mut syn::ExprIf) {
            match &mut branch.else_branch {
                None => {
                    branch.else_branch = Some((Default::default(), Box::new(parse_quote!({}))));
                }
                Some((_, arm)) if !matches!(**arm, Expr::Block(_)) => {
                    **arm = parse_quote!({ #arm });
                }
                Some(_) => {}
            }
            visit_mut::visit_expr_if_mut(self, branch);
        }

        fn visit_arm_mut(&mut self, arm: &mut syn::Arm) {
            if !matches!(*arm.body, Expr::Block(_)) {
                let body = &arm.body;
                *arm.body = parse_quote!({ #body });
            }
            visit_mut::visit_arm_mut(self, arm);
        }
    }

    let mut marks = Marks { entry, next: 0 };
    marks.visit_block_mut(body);
    marks.next
}

const HARNESS: &str = include_str!("replay.rs.txt");

const RECORD_ARGUMENT: &str = "m.placed.insert(place(self), at);\n";

/// The memory that the harness has for globals unless some lie outside it.
const LOW: u32 = 0x45_0000;
const LOW_SIZE: u32 = 0xc_0000;

/// What the lifted code of a group needs. It is a crate of its own, because it
/// is large and stays the same while the typed code changes.
const LIFTED: &str = concat!(
    r#"//! The lifted form of each function, to compare the typed one with.
#![allow(warnings)]

pub trait Memory {
    type Error;
    fn read(&mut self, at: u32, width: u32) -> Result<u32, Self::Error>;
    fn write(&mut self, at: u32, width: u32, value: u32) -> Result<(), Self::Error>;
    /// Replay applies stores immediately.
    fn store_fence(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    /// A function that is not linked here is called. `results` gets its answer.
    fn call(
        &mut self,
        kind: Transfer,
        target: u32,
        arguments: &[u32],
        results: &mut [u32],
    ) -> Result<(), Self::Error>;
    /// A function starts, and these are its locals.
    fn clear(&mut self, at: u32, bytes: u32);
    /// Record a local after its callees have run.
    fn observe_local(&mut self, _at: u32, _bytes: u32) {}
}

"#,
    include_str!("../../ir/memory_errors.rs"),
    "\n",
    include_str!("replay/limits.rs"),
    "\n",
    include_str!("../../ir/float32.rs"),
    "\n",
    include_str!("../../ir/extended.rs"),
    "\n",
    include_str!("../../ir/division.rs"),
    "\n"
);

const PROCESSOR: &str = include_str!("replay/processor.rs");

/// Keep the replay model and the independently decoded reference in step.
/// A packet judge using an older replay prelude can add this same fragment.
pub(super) fn processor() -> String {
    let (functions, _) = include_str!("../../ir/machine.rs")
        .split_once("/// Processor operations")
        .expect("machine.rs must declare the x87 functions first");
    let model = include_str!("../processor.rs");
    format!("{functions}\nmod model {{\n{model}}}\n{PROCESSOR}")
}

pub(super) fn models(name: &str) -> bool {
    PROCESSOR.contains(&format!("pub fn {name}("))
}

/// [LIFTED] with what a body that stands alone asks its memory for.
pub(super) fn lifted() -> String {
    // The trait here has a store fence of its own: a second one on `dyn
    // Memory` makes each call ambiguous.
    const FENCE: &str = "    pub fn store_fence(&mut self) -> Result<(), ()> {
        std::sync::atomic::fence(std::sync::atomic::Ordering::SeqCst);
        Ok(())
    }
";
    let calls = include_str!("guest_calls.rs.txt");
    assert!(calls.contains(FENCE), "guest_calls.rs.txt has no store fence to drop");
    let calls = calls
        .replace(FENCE, "")
        .replace("dyn Memory + '_", "dyn Memory<Error = ()> + '_")
        .replace("width: u8", "width: u32");
    format!("{LIFTED}{calls}\n{}\n", processor())
}

/// A lifted function for one type of memory, so that its crate compiles it
/// and not each program that calls it.
pub(super) fn concrete(mut f: syn::ItemFn) -> syn::ItemFn {
    struct Error;
    impl VisitMut for Error {
        fn visit_type_mut(&mut self, t: &mut syn::Type) {
            visit_mut::visit_type_mut(self, t);
            if let syn::Type::ImplTrait(_) = t {
                *t = parse_quote!(dyn Memory<Error = ()>);
            } else if text(t) == "E" {
                *t = parse_quote!(());
            }
        }
    }
    f.sig.generics = Default::default();
    Error.visit_signature_mut(&mut f.sig);
    f
}

struct Callees<'a> {
    symbols: &'a BTreeMap<String, u32>,
    found: BTreeSet<u32>,
}

impl<'a> Visit<'a> for Callees<'_> {
    fn visit_expr(&mut self, e: &'a Expr) {
        self.found.extend(super::words::callee(e, self.symbols));
        syn::visit::visit_expr(self, e);
    }
}

pub(super) fn callees(b: &syn::Block, symbols: &BTreeMap<String, u32>) -> BTreeSet<u32> {
    let mut callees = Callees {
        symbols,
        found: BTreeSet::new(),
    };
    callees.visit_block(b);
    callees.found
}

/// Call each function by its final name. Returns the ones called.
pub(super) fn call_by_name(
    b: &mut syn::Block,
    symbols: &BTreeMap<String, u32>,
    homes: &BTreeMap<u32, (String, String)>,
) -> BTreeSet<u32> {
    struct Names<'a>(
        &'a BTreeMap<String, u32>,
        &'a BTreeMap<u32, (String, String)>,
    );
    impl VisitMut for Names<'_> {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            visit_mut::visit_expr_mut(self, e);
            if let Some(id) = super::words::callee(e, self.0)
                && let Expr::Call(c) = e
            {
                let name = ident(&self.1[&id].1);
                *c.func = parse_quote!(#name);
            }
        }
    }
    let found = callees(b, symbols);
    Names(symbols, homes).visit_block_mut(b);
    found
}

#[cfg(test)]
mod tests {
    use super::super::{Binding, closed::Closed, group};
    use super::*;

    #[test]
    fn standalone_replay_only_accepts_modelled_processor_calls() {
        syn::parse_file(&lifted()).unwrap();
        let body = |method: &str| {
            let source = format!(
                "pub fn example(host: &mut dyn Memory<Error=()>) -> Result<u32, ()> {{
                    let _ = host.{method}()?;
                    host.mxcsr()
                }}"
            );
            group::alone(syn::parse_str(&source).unwrap())
        };
        assert!(body("timestamp").is_ok());
        assert!(body("descriptor_table").unwrap_err().contains("descriptor_table"));
    }

    #[test]
    fn replay_harness_instruments_original_branch_arms() {
        let mut original: syn::ItemFn = parse_quote! {
            fn choose(x: u32) -> u32 {
                if x == 0 { return 7; }
                while x == 3 { break; }
                match x {
                    1 => 8,
                    _ => if x == 2 { 9 } else { 10 },
                }
            }
        };
        assert_eq!(instrument_original(1, &mut original.block), 9);
        let source = text(&original);
        syn::parse_str::<syn::ItemFn>(&source).unwrap();
        for n in 0..9 {
            assert_eq!(
                source
                    .matches(&format!("replay_limit :: mark (1u32 , {n}usize)"))
                    .count(),
                1
            );
        }
        assert!(source.contains("else { crate :: replay_limit :: mark (1u32 , 2usize) ; }"));
    }

    const OWNERS: &str = "type\toriginal\tsize\tcrate\tside\tsource
Bell\tbell\t4\ta\tb\tt
Door\tdoor\t16\ta\tb\tt
Hall\thall\t20\ta\tb\tt
Lamp\tlamp\t4\ta\tb\tt
";
    const FIELDS: &str = "type\tfield\toffset\twidth\trust_type\tpointee\tsource
Door\ttable\t0\t4\tu32\t\tt
Door\tstate\t8\t4\tu32\t\tt
Door\to12\t12\t4\tu32\t\tt
Hall\tsize\t0\t4\tu32\t\tt
Hall\tfront\t4\t16\tDoor\t\tt
Lamp\tlevel\t0\t4\tu32\t\tt
";
    const METHODS: &str = "owner\tslot\tname\targuments\tresult
Bell\t4\tring\t1\t
Door\t8\tcheck\t1\tu32
Door\t12\tclose\t0\t
Door\t16\tlamp\t0\tLamp
";

    fn with(run: impl FnOnce(&Emit<'_>)) {
        placed("", run);
    }

    /// The same with these rows of `places.tsv`.
    fn placed(places: &str, run: impl FnOnce(&Emit<'_>)) {
        let places = format!("entry\tfile\towner\tname\n{places}");
        let mut binding = Binding {
            owners: crate::owners::Table::from_tsv(OWNERS, FIELDS).unwrap(),
            methods: crate::binary::methods::from_tsv(METHODS).unwrap(),
            tree: super::super::tree::Tree::from_tsv(&places, "", "", "").unwrap(),
            ..Binding::default()
        };
        binding.mark();
        let closed = Closed::default();
        let tables = group::tables(&binding, &closed, None).unwrap();
        let mut known = Known::default();
        for (name, ty) in [("a", "Hall"), ("b", "Bell")] {
            known.inputs.insert((1, name.into()), ty.into());
        }
        run(&Emit {
            tables: &tables,
            known: &known,
            shared: None,
            handles: None,
            flags: None,
            placed: None,
            options: None,
            states: None,
            names: None,
        });
    }

    /// The names after functions with this text.
    fn names(written: &str) -> super::super::unnamed::Names {
        let mut binding = Binding {
            owners: crate::owners::Table::from_tsv(OWNERS, FIELDS).unwrap(),
            ..Binding::default()
        };
        binding.mark();
        super::super::unnamed::Names::new(
            &binding.unnamed,
            &Default::default(),
            [written].into_iter(),
            |_| BTreeSet::new(),
        )
    }

    /// A type as it is written.
    fn item<'a>(out: &'a str, head: &str) -> &'a str {
        let from = out.find(head).unwrap_or_else(|| panic!("no {head} in {out}"));
        let to = out[from..].find("\n}").unwrap();
        &out[from..from + to + 2]
    }

    #[test]
    fn replay_omits_lending_after_a_type_is_refused() {
        let binding = Binding {
            globals: super::super::bind::globals(
                "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n\
                 00020000\t4\tRack\trows\tarray\t4\t1\tu32\t\n\
                 00020010\t4\tLatch\tindex\tscalar\t\t\tu32\t\n",
            )
            .unwrap(),
            ..Binding::default()
        };
        let mut closed = Closed::from_tsv(
            "owner\tfield\tkind\ttable\tvariant\tslot\tentry\nLatch\tkind\tLatchKind\t1\tOpen\t0\t1\n",
            "owner\tfield\tlender\tlist\tpart\tindex\nLatch\tborrowed\tRack\trows\tpart\tindex\n",
            "",
            &mut Default::default(),
        ).unwrap();
        closed.hold(&binding.owners, &binding.globals, &binding.variants);
        let tables = group::tables(&binding, &closed, None).unwrap();
        let mut known = Known::default();
        known
            .roots
            .insert(1, [("rack".into(), false), ("latch".into(), false)].into());
        let emit = Emit {
            tables: &tables,
            known: &known,
            shared: None,
            handles: None,
            flags: None,
            placed: None,
            options: None,
            states: None,
            names: None,
        };
        let names = [(1, "read".into())].into();
        let raw = [(
            1,
            syn::parse_quote!(
                fn lifted_read(arg_1: u32) {}
            ),
        )]
        .into();
        let functions = [(
            1,
            super::super::own::example("fn read(local: &Latch) {}", &[]),
        )]
        .into();

        let complete = emit.replay(&names, &raw, &functions, &BTreeMap::new(), &BTreeSet::new());
        assert!(complete.contains("rack: Rack"));
        assert!(complete.contains("w.latch.lend(r, &w.rack)"));
        assert!(complete.contains("object_0.lend(r, &w.rack)"));

        let mut owners = emit.owners(false);
        owners.push("Rack", "pub struct Rack { rows: [u32; }");
        let mut refused = BTreeMap::new();
        owners.items(&Default::default(), &mut refused).unwrap();
        assert!(refused.contains_key("Rack"));
        let replay = emit.replay(&names, &raw, &functions, &refused, &BTreeSet::new());

        syn::parse_file(&replay).unwrap();
        assert!(!replay.contains("rack: Rack"));
        assert!(!replay.contains("&w.rack"));
        assert!(!replay.contains("fn lend(&mut self, r: &mut Rng, from: &Rack)"));
        assert!(replay.contains("fn case_00000001"));
        let layout = emit.layout(&refused);
        assert!(layout.contains("Latch\tindex"));
        assert!(!layout.contains("Rack\t"));
    }

    #[test]
    fn a_struct_has_only_the_fields_that_say_something() {
        // The door is the only one with an unnamed field.
        let names = names("door.oxf0x = 1; hall.front");
        with(|emit| {
            let emit = Emit { names: Some(&names), ..*emit };
            let out = names.settle(&emit.owners(false).source());
            syn::parse_file(&out).unwrap();
            let want = "pub struct Door {\npub methods: Box<dyn DoorMethods>,\npub state: u32,\n/// Not named yet.\npub(crate) unknown_1: u32,\n}";
            assert_eq!(item(&out, "pub struct Door"), want);
            assert_eq!(item(&out, "pub struct Lamp"), "pub struct Lamp {\npub level: u32,\n}");
            assert!(!out.contains("gap_") && !out.contains("oxf"), "{out}");
            let offset = |word: &&str| crate::owners::generated(word);
            assert_eq!(group::words(&out).into_iter().find(offset), None);
            // The offsets are in the replay and in the table.
            let out = names.settle(&emit.replay(
                &Default::default(),
                &Default::default(),
                &Default::default(),
                &Default::default(),
                &Default::default(),
            ));
            syn::parse_file(&out).unwrap();
            assert!(out.contains("impl Layout for Door { const SIZE: u32 = 16;"), "{out}");
            assert!(out.contains("self.state.store(m, at + 8);"), "{out}");
            assert!(out.contains("self.unknown_1.store(m, at + 12);"), "{out}");
            let out = names.settle(&emit.layout(&BTreeMap::new()));
            let want = "type\tfield\toffset\tsize\nDoor\t\t0\t16\nDoor\tmethods\t0\t4\nDoor\tstate\t8\t4\nDoor\tunknown_1\t12\t4\n";
            assert!(out.starts_with(want), "{out}");
        });
    }

    #[test]
    fn a_method_with_one_function_is_in_no_trait() {
        let check = "00000001\thall\tDoor\tcheck\n";
        placed(check, |emit| {
            let out = emit.owners(false).source();
            let want = "pub trait DoorMethods {\nfn close(&mut self);\nfn lamp(&self) -> &Lamp;\n}";
            assert_eq!(item(&out, "pub trait DoorMethods"), want);
            let source = "fn lifted_check<M: Memory>(memory: &mut M, ecx: u32, arg_1: u32) -> Result<u32, M::Error> { Ok(arg_1) }";
            let raw = [(1, syn::parse_str(source).unwrap())].into();
            let group = [(1, crate::binary::clean::own::example("fn check(ecx: &Door, arg_1: u32) { }", &[]))].into();
            let out = emit.direct("Door", &raw, &group);
            let want = "m.direct(at, 128, 1, true, |m, id, a| lifted::lifted_check(id, a[0], m));\n";
            assert_eq!(out, want);
        });
        let all = format!("{check}00000002\thall\tDoor\tclose\n00000003\thall\tDoor\tlamp\n");
        placed(&all, |emit| {
            let out = emit.owners(false).source();
            syn::parse_file(&out).unwrap();
            assert!(!out.contains("DoorMethods") && !out.contains("methods"), "{out}");
            assert!(item(&out, "pub struct Door").starts_with("pub struct Door {\npub state"));
            // Its objects are still where calls can come from.
            let out = emit.replay(
                &BTreeMap::new(),
                &BTreeMap::new(),
                &BTreeMap::new(),
                &BTreeMap::new(),
                &BTreeSet::new(),
            );
            syn::parse_file(&out).unwrap();
            assert!(out.contains("m.object(at);"), "{out}");
        });
    }

    #[test]
    fn replay_keeps_two_raw_words_for_a_wide_input_and_result() {
        with(|emit| {
            let raw = syn::parse_str(
                "fn lifted_exchange(arg_1: u32, arg_2: u32, arg_3: u32) -> (u32, u32) {
                    (arg_1, arg_2 ^ arg_3)
                }",
            )
            .unwrap();
            let mut f = super::super::own::example(
                "fn exchange(serial: u64, tag: u32) { serial ^ (u64::from(tag) << 32) }",
                &[],
            );
            f.answer = Answer::Word;
            f.results = vec!["u64".into()];
            assert_eq!(
                emit.signature("exchange", &f),
                "pub fn exchange(serial: u64, tag: u32) -> u64"
            );
            let mut out = String::new();
            emit.case(&mut out, "exchange", 1, &raw, &f, false, false, |_| false);
            syn::parse_file(&out).unwrap();
            for want in [
                "lifted::lifted_exchange(raw_arg_1, raw_arg_2, raw_arg_3)",
                "exchange::exchange(u64::from(raw_arg_1) | (u64::from(raw_arg_2) << 32), raw_arg_3)",
                "raw.0 == own as u32 && raw.1 == (own >> 32) as u32",
            ] {
                assert!(out.contains(want), "{want} in {out}");
            }
        });
    }

    #[test]
    fn a_struct_holds_its_virtual_methods() {
        with(|emit| {
            let out = emit.owners(false).source();
            syn::parse_file(&out).unwrap();
            let want = "pub struct Door {\npub methods: Box<dyn DoorMethods>,\npub state: u32,\npub ";
            assert!(out.contains(want), "{out}");
            let want = "pub trait DoorMethods {\nfn check(&mut self, argument: u32) -> u32;\nfn close(&mut self);\nfn lamp(&self) -> &Lamp;\n}";
            assert!(out.contains(want), "{out}");
            assert!(out.contains("pub trait Bell {"), "{out}");
            assert!(!out.contains("BellMethods"), "{out}");
            // What has a trait object somewhere inside cannot be copied.
            let copied = |ty: &str| {
                let want = format!("#[derive(Clone, Debug)]\npub struct {ty} {{");
                out.contains(&want)
            };
            assert!(copied("Lamp") && !copied("Door") && !copied("Hall"), "{out}");
        });
    }

    #[test]
    fn a_stand_in_learns_its_address_when_it_is_stored() {
        with(|emit| {
            let out = emit.replay(
                &BTreeMap::new(),
                &BTreeMap::new(),
                &BTreeMap::new(),
                &BTreeMap::new(),
                &BTreeSet::new(),
            );
            syn::parse_file(&out).unwrap();
            assert!(out.contains("impl DoorMethods for MockDoorMethods"), "{out}");
            assert!(out.contains("let id = at + 0;"), "{out}");
            assert!(out.contains("mock.id.set(id); m.object(id);"), "{out}");
            assert!(out.contains("m.answers(id, 256, &mock.a16, 0);"), "{out}");
            // The marks of an object in the heap must not wrap around.
            assert!(out.contains("const HEAP: u32 = 0x0400_0000;"), "{out}");
            assert!(out.contains("const REACH: u32 = 272;"), "{out}");
        });
    }
}

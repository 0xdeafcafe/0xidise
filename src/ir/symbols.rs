//! Optional names from image metadata and caller hints. None of these facts authorises a rewrite.
use super::{
    interval,
    validate::{Plan, valid_name},
    *,
};
use std::collections::BTreeMap;

/// A known guest layout anchored to an input, never inferred from size alone.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Record {
    pub name: &'static str,
    pub fields: &'static [(u32, Type, &'static str)],
}

#[derive(Clone, Default)]
pub struct Symbols {
    /// Named callback and reflection tables found in the image.
    pub layouts: LayoutIndex,
    /// Entry address to (module, function). Prefer these over predictions.
    pub functions: BTreeMap<u32, (String, String)>,
    /// Address to (width, module, value). Only absolute loads of that width match.
    pub globals: BTreeMap<u32, (Type, &'static str, &'static str)>,
    /// (Entry, original argument index) to known layout.
    pub records: BTreeMap<(u32, usize), Record>,
    /// Actual string addresses in the image. Only simple labels may
    /// supply an identifier for a pure literal-returning function.
    pub strings: BTreeMap<u32, String>,
    /// Weak hints group functions. A group alone cannot name an operation.
    pub modules: BTreeMap<u32, String>,
    /// Function names from outside the image. A signature wins over these.
    pub names: BTreeMap<u32, String>,
    /// Sizes and fields of records, from outside the image.
    pub record_facts: crate::facts::Layouts,
    /// Object file or class of a function, from outside the image.
    pub units: BTreeMap<u32, String>,
    /// Settled C++ signatures. Names, types and file placement only.
    pub signatures: Option<std::sync::Arc<crate::signatures::Table>>,
    /// Declared owner types, already registered with the signatures.
    pub owners: Option<std::sync::Arc<crate::owners::Table>>,
    /// Bytes popped by each decoded return, where they agree.
    pub cleanups: BTreeMap<u32, u16>,
}

pub(super) fn local_name(name: &str) -> bool {
    valid_name(name)
        && !matches!(name.trim_end_matches('_'), "memory" | "host")
        && !name.ends_with("_view")
}

/// Whether a name can be a getter beside the generated setters and readers.
pub(crate) fn accessor_name(name: &str) -> bool {
    // A `_view` getter for a pointer gives way to a field of that name.
    valid_name(name)
        && !matches!(name.trim_end_matches('_'), "memory" | "host")
        && !name.starts_with("set_")
        && !name.starts_with("read_")
}

fn global(op: Op, symbols: &Symbols) -> Option<(&'static str, &'static str)> {
    let Op::Load {
        address: Value::Literal(Type::U32, a),
        ty,
    } = op
    else {
        return None;
    };
    let &(expected, module, name) = symbols.globals.get(&(a as u32))?;
    (ty == expected && local_name(name)).then_some((module, name))
}

pub(super) fn module_name(s: &str) -> bool {
    valid_name(s)
        && !matches!(
            s,
            "u8" | "u16"
                | "u32"
                | "u64"
                | "i8"
                | "i16"
                | "i32"
                | "i64"
                | "f32"
                | "bool"
                | "std"
                | "core"
        )
        && !s
            .rsplit_once('_')
            .is_some_and(|(_, part)| part.len() == 8 && part.bytes().all(|b| b.is_ascii_hexdigit()))
}

fn label_path(text: &str, topic: Option<&str>) -> Option<String> {
    if !(4..=64).contains(&text.len())
        || !text.starts_with(|c: char| c.is_ascii_alphabetic())
        || !text
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
    {
        return None;
    }
    let label = topics::split_case(text).replace('-', "_");
    let module = topic.filter(|m| module_name(m)).unwrap_or("labels");
    let stem = label
        .strip_prefix(module)
        .and_then(|s| s.strip_prefix('_'))
        .filter(|s| s.starts_with(|c: char| c.is_ascii_lowercase()))
        .unwrap_or(&label);
    Some(format!("{module}::{stem}_label_addr"))
}

// Describe literal stores to a single returned object. Do not assign a
// meaning to the constants, even when they look like a sentinel.
fn field_initializer(body: &Block, plan: &Plan) -> Option<String> {
    let (Exit::Return(Value::Slot(base))
    | Exit::ReturnWithStack {
        value: Value::Slot(base),
        ..
    }) = body.exit
    else {
        return None;
    };
    let mut owner = None;
    let mut offsets = std::collections::BTreeSet::new();
    let mut all_max = true;
    for (index, op) in body.ops.iter().enumerate() {
        let Op::Store { value, .. } = op else {
            continue;
        };
        let Value::Literal(Type::U32, n) = *value else {
            return None;
        };
        let site = plan.fields.get(&index)?;
        let stem = plan.labels.get(&index)?.stem.as_deref()?;
        if site.slot != base || owner.replace(stem).is_some_and(|s| s != stem) {
            return None;
        }
        offsets.insert(site.offset);
        all_max &= n == u64::from(u32::MAX);
    }
    if offsets.len() < 2 {
        return None;
    }
    let name = if all_max {
        "set_fields_to_max"
    } else {
        "set_fields"
    };
    Some(format!("{}::{name}", owner?))
}

impl Symbols {
    /// Whether the signature table names this function.
    pub(super) fn signed(&self, id: u32) -> bool {
        self.signatures
            .as_ref()
            .is_some_and(|t| t.contracts.contains_key(&id))
    }

    /// Whether a view name belongs to a guest type from the signature table.
    pub(super) fn shared_type(&self, name: &str) -> bool {
        self.signatures
            .as_ref()
            .is_some_and(|t| t.types.contains_key(name))
    }

    pub(super) fn path(&self, id: u32, f: &Function, plan: &Plan, prefix: &str) -> Option<String> {
        if let Some(c) = self.signatures.as_ref().and_then(|t| t.contracts.get(&id)) {
            return Some(format!("{}::{}", c.module, c.name));
        }
        self.recovered_path(id, f, plan, prefix)
    }

    /// A name from the tool's own evidence. Learned recovery must use this one.
    pub(super) fn recovered_path(
        &self,
        id: u32,
        f: &Function,
        plan: &Plan,
        prefix: &str,
    ) -> Option<String> {
        if let Some((module, name)) = self.functions.get(&id) {
            return (module_name(module) && valid_name(name)).then(|| format!("{module}::{name}"));
        }
        if let Some(copy) = &plan.transfer
            && prefix == "sub"
            && let Exit::Return(value) = f.body.exit
            && copy.addresses.contains(&value)
            && f.body
                .ops
                .iter()
                .enumerate()
                .all(|(i, op)| !op.has_effect() || copy.hidden.contains(&i))
            && let Some(topic) = self.modules.get(&id).filter(|m| module_name(m))
        {
            return Some(format!("{topic}::copy_fields"));
        }
        // Name the enclosing operation only when the entire write set is
        // a clear of the returned record followed by a copy into that record.
        if prefix == "sub"
            && let Some(copy) = &plan.transfer
            && let Some(base) = copy.destination
            && matches!(f.body.exit,Exit::Return(v) | Exit::ReturnWithStack{value:v,..} if v==base)
            && let Some(topic) = self.modules.get(&id).filter(|m| module_name(m))
        {
            let clears = zero_runs::runs(&f.body, plan, f.inputs.len());
            if !clears.is_empty()
                && clears
                    .iter()
                    .all(|run| run.base == base && *run.stores.last().unwrap() < copy.first)
                && f.body.ops.iter().enumerate().all(|(i, op)| {
                    !op.has_effect()
                        || matches!(op, Op::Load { .. })
                        || copy.hidden.contains(&i)
                        || clears.iter().any(|r| r.stores.contains(&i))
                })
            {
                return Some(format!("{topic}::write_record"));
            }
        }
        if !plan.calls
            && plan.writes
            && let Some(path) = field_initializer(&f.body, plan)
        {
            return Some(path);
        }
        // Returning the address of a label does not perform the action it describes.
        if !plan.calls
            && !plan.reads
            && !plan.writes
            && let Exit::Return(value) | Exit::ReturnWithStack { value, .. } = f.body.exit
            && let Value::Literal(Type::U32, address) = value
            && let Some(text) = self.strings.get(&(address as u32))
            && let Some(path) = label_path(text, self.modules.get(&id).map(String::as_str))
        {
            return Some(path);
        }
        // One absolute read feeding a proven predicate, with no other effects.
        if !self.globals.is_empty()
            && !plan.calls
            && !plan.writes
            && let Some(s) = interval::recognise(&f.body, plan)
            && matches!(s.op, interval::Operation::Contains(..))
            && let Some(i) = s.slot.checked_sub(f.inputs.len())
            && f.body.ops.iter().filter(|op| op.has_effect()).count() == 1
            && let Some((module, name)) = global(*f.body.ops.get(i)?, self)
            && module_name(module)
        {
            return Some(format!("{module}::is_{name}_in_range"));
        }
        self.modules
            .get(&id)
            .filter(|m| module_name(m))
            .map(|m| format!("{m}::{prefix}_{id:08x}"))
    }

    pub(super) fn annotate(&self, b: &Block, p: &mut Plan, nested: bool) {
        if let Some(link) = &mut p.link {
            link.from_module = nested;
        }
        for (i, &op) in b.ops.iter().enumerate() {
            if let Some((_, name)) = global(op, self) {
                p.locals.insert(i, name);
            }
        }
        views::children(b, p, |child, plan| self.annotate(child, plan, nested));
    }
}

impl RustFunction {
    pub(super) fn uses_view(&self, name: &str) -> bool {
        self.source.contains(&format!("{name}(")) || self.source.contains(&format!("{name}::"))
    }
}

impl LinkedGraph {
    // A copy helper can absorb every setter on a destination. Retain the
    // analysis and grouping evidence, but don't emit an unused wrapper.
    pub(super) fn folded_destinations(&self) -> std::collections::BTreeSet<&str> {
        let mut folded = std::collections::BTreeSet::new();
        if self.relations.is_empty() {
            return folded;
        }
        for v in &self.structs {
            if v.fields.iter().all(|f| f.reads == 0)
                && v.functions.iter().all(|id| {
                    self.functions
                        .get(id)
                        .is_some_and(|f| !f.uses_view(&v.name))
                })
            {
                folded.insert(v.name.as_str());
            }
        }
        // A parent getter may construct the view for another function.
        for child in self
            .structs
            .iter()
            .flat_map(|v| &v.fields)
            .filter_map(|f| f.pointee.as_deref())
        {
            folded.remove(child);
        }
        folded
    }

    /// Render once, alongside the adapter's Memory and Host definitions.
    /// The original guest address remains the key in `functions`.
    pub fn source(&self) -> String {
        use std::fmt::Write;
        let mut out = String::new();
        tables::emit(self, &mut out);
        if self.functions.values().any(|f| f.divides) {
            out.push_str(DIVISION_SOURCE);
        }
        if self.functions.values().any(RustFunction::uses_handle) {
            out.push_str(HANDLE_SOURCE);
        }
        if self.functions.values().any(RustFunction::uses_float32) {
            out.push_str(FLOAT32_SOURCE);
        }
        if self.functions.values().any(RustFunction::uses_extended) {
            out.push_str(EXTENDED_SOURCE);
        }
        let folded = self.folded_destinations();
        for view in &self.structs {
            if !folded.contains(view.name.as_str()) {
                writeln!(out, "{}", view.source).unwrap();
            }
        }
        for shared in self.types.values() {
            writeln!(out, "{}", shared.source).unwrap();
        }
        let mut modules = BTreeMap::<_, Vec<_>>::new();
        for (&id, f) in &self.functions {
            if let Some((module, _)) = f.symbol.split_once("::") {
                modules.entry(module).or_default().push((id, f));
            } else {
                writeln!(out, "{}", f.source).unwrap();
            }
        }
        for (module, functions) in modules {
            writeln!(out, "pub mod {module} {{").unwrap();
            let mut imports = std::collections::BTreeSet::new();
            for &(id, f) in &functions {
                imports.extend(f.tables.keys().map(String::as_str));
                imports.extend(super::contracts::mentioned(&f.source, &self.types));
                if f.checks_target {
                    imports.insert("TargetError");
                }
                if f.checks_frame {
                    imports.insert("FrameError");
                }
                if f.divides {
                    imports.insert("DivideError");
                }
                if f.uses_machine {
                    imports.insert("Machine");
                }
                for name in f.support_types() {
                    imports.insert(name);
                }
                if f.uses_wide_memory {
                    imports.insert("WideMemory");
                }
                if f.uses_handle() {
                    imports.insert("GuestHandle");
                }
                if f.uses_float32() {
                    imports.insert("Float32");
                }
                if f.uses_extended() {
                    imports.insert("Extended");
                }
                if f.calls_host {
                    imports.insert(if f.calls_word_host {
                        "WordHost"
                    } else {
                        "Host"
                    });
                    if f.source.contains("Transfer::") {
                        imports.insert("Transfer");
                    }
                } else if f.writes_memory && !f.uses_wide_memory {
                    imports.insert("Memory");
                }
                for view in &self.structs {
                    if view.functions.binary_search(&id).is_ok() && f.uses_view(&view.name) {
                        imports.insert(view.name.as_str());
                    }
                }
            }
            for name in imports {
                writeln!(out, "    use super::{name};").unwrap();
            }
            for (_, f) in functions {
                for line in f.source.lines() {
                    writeln!(out, "    {line}").unwrap();
                }
            }
            writeln!(out, "}}").unwrap();
        }
        out
    }
}

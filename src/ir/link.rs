//! Recover a word calling convention from validated callee inputs.
use super::*;
use std::collections::{BTreeMap, BTreeSet};

/// Use [Linker::define_all] to discover callee-first order, or register
/// individual definitions with [Linker::define]. Resolved literal targets
/// become Rust calls. Other transfers retain host dispatch.
/// Place the definitions and callers in the same Rust module.
#[derive(Clone, Default)]
pub struct Linker {
    definitions: BTreeMap<u32, Signature>,
}

#[derive(Clone)]
pub(super) struct Signature {
    pub target: u32,
    pub parameters: Vec<(usize, Type)>,
    pub outputs: Vec<Type>,
    pub reads: bool,
    pub writes: bool,
    pub calls: bool,
    arity: usize,
}

impl Signature {
    pub fn name(&self) -> String {
        format!("sub_{:08x}", self.target)
    }
}

impl Linker {
    /// Link a batch by guest address. Follow direct calls after simplification,
    /// cutting recursive back edges at the host boundary. On error the original
    /// definitions remain unchanged. The error includes the failing address.
    pub fn define_all(
        &mut self,
        batch: &BTreeMap<u32, (Function, Option<StackLayout>)>,
    ) -> Result<BTreeMap<u32, RustFunction>, (u32, Error)> {
        fn targets(block: &Block, out: &mut Vec<u32>) {
            match &block.exit {
                Exit::Branch { yes, no, .. } => {
                    targets(yes, out);
                    targets(no, out);
                }
                Exit::Call { target, .. }
                | Exit::CallMany { target, .. }
                | Exit::TailCall { target, .. } => {
                    if let Value::Literal(Type::U32, n) = *target {
                        out.push(n as u32);
                    }
                    if let Exit::Call { next, .. } | Exit::CallMany { next, .. } = &block.exit {
                        targets(next, out);
                    }
                }
                _ => {}
            }
        }

        let mut pending = self.clone();
        let mut code = BTreeMap::new();
        let mut visited = BTreeSet::new();
        // Use an explicit DFS stack so long guest call chains don't consume
        // the compiler's own call stack.
        let mut work = Vec::new();
        for &root in batch.keys() {
            work.push((root, false));
            while let Some((id, emit)) = work.pop() {
                let Some((function, layout)) = batch.get(&id) else {
                    continue;
                };
                if emit {
                    let generated = pending.define(id, function, *layout).map_err(|e| (id, e))?;
                    code.insert(id, generated);
                } else if visited.insert(id) {
                    // Discover targets before requiring tuple definitions. Only
                    // the later define pass may emit code.
                    let plan =
                        validate::analyse(function, *layout, self, false).map_err(|e| (id, e))?;
                    let body = simplify::run(function, &plan);
                    let mut edges = Vec::new();
                    targets(&body.body, &mut edges);
                    work.push((id, true));
                    work.extend(edges.into_iter().rev().map(|t| (t, false)));
                }
            }
        }
        *self = pending;
        Ok(code)
    }

    /// Emit and register a function with a primary word result. Each original input
    /// corresponds to a word at the call site. A nonzero word means true.
    /// No narrowing, register clobbers or stack adjustments are implicit.
    pub fn define(
        &mut self,
        target: u32,
        function: &Function,
        layout: Option<StackLayout>,
    ) -> Result<RustFunction, Error> {
        let error = |message| Error {
            path: vec![],
            operation: None,
            message,
        };
        if self.definitions.contains_key(&target) {
            return Err(error("duplicate link target"));
        }
        let (body, plan) = self.prepare(function, layout)?;
        if plan.outputs[0] != Type::U32
            || body
                .inputs
                .iter()
                .any(|(_, ty)| !matches!(ty, Type::Bool | Type::U32))
        {
            return Err(error(
                "linked functions require bool or u32 inputs and a u32 result",
            ));
        }
        let signature = Signature {
            target,
            outputs: plan.outputs.clone(),
            parameters: body
                .inputs
                .iter()
                .enumerate()
                .filter(|(i, _)| plan.uses[*i] != 0)
                .map(|(i, (_, ty))| (i, *ty))
                .collect(),
            reads: plan.reads,
            writes: plan.writes,
            calls: plan.calls,
            arity: body.inputs.len(),
        };
        let code = emit::render(&body, &plan, &signature.name());
        self.definitions.insert(target, signature);
        Ok(code)
    }

    /// Compile a root against the definitions in this linker without exporting it.
    pub fn compile(
        &self,
        function: &Function,
        layout: Option<StackLayout>,
    ) -> Result<RustFunction, Error> {
        let (body, plan) = self.prepare(function, layout)?;
        Ok(emit::render(&body, &plan, "candidate"))
    }

    fn prepare(
        &self,
        function: &Function,
        layout: Option<StackLayout>,
    ) -> Result<(Function, validate::Plan), Error> {
        let plan = validate::analyse(function, layout, self, false)?;
        let body = simplify::run(function, &plan);
        let plan = validate::analyse(&body, layout, self, true)?;
        Ok((body, plan))
    }

    pub(super) fn resolve(
        &self,
        target: Value,
        arity: usize,
    ) -> Result<Option<&Signature>, &'static str> {
        let Value::Literal(Type::U32, n) = target else {
            return Ok(None);
        };
        let signature = self.definitions.get(&(n as u32));
        if signature.is_some_and(|s| s.arity != arity) {
            return Err("linked call argument count differs from callee inputs");
        }
        Ok(signature)
    }
}

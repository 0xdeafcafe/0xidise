//! MEASUREMENT ONLY. Which call results reach a real consumer, over the whole image.
use super::{Batch, XMM_LANES, lift};
use super::refused::Uses;
use crate::ir::{Block, Exit, Value};
use std::collections::{BTreeMap, BTreeSet};

const EFFECT: u32 = u32::MAX;
const NONE: u32 = u32::MAX - 1;

/// What an argument or result word of a host call holds.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Word {
    Reg(usize),
    Lane(usize),
    Other,
}

struct Site {
    node: u32,
    word: Word,
    host: bool,
    function: u32,
    target: Option<u32>,
}

struct Graph<'a> {
    batch: &'a Batch,
    /// If the first is demanded, so is the second.
    edges: Vec<(u32, u32)>,
    roots: Vec<(u32, u32, &'static str)>,
    nodes: u32,
    inputs: BTreeMap<u32, u32>,
    outputs: BTreeMap<u32, u32>,
    /// Registers then lanes, for calls whose target nobody knows.
    arguments: [u32; 40],
    results: [u32; 40],
    refused: usize,
    missing: usize,
    odd: BTreeMap<(bool, usize, usize, usize), usize>,
    odd_at: BTreeMap<(bool, usize), (u32, u32)>,
    sites: Vec<Site>,
    refused_uses: &'a BTreeMap<u32, Uses>,
    /// First of 32 entry and 32 result nodes for each refused function.
    refused_nodes: BTreeMap<u32, u32>,
}

fn reg(name: &str) -> Option<usize> {
    (lift::INPUTS.iter().position(|n| *n == name))
        .or_else(|| XMM_LANES.iter().position(|n| *n == name).map(|n| n + 8))
}

fn argument(n: usize, arguments: &[Value]) -> Word {
    let wide = matches!(arguments.get(12), Some(Value::Literal(_, f)) if f & (1 << 16) != 0);
    if n < 8 {
        Word::Reg(n)
    } else if wide && n >= arguments.len() - 32 {
        Word::Lane(n + 32 - arguments.len())
    } else {
        Word::Other
    }
}

fn result(n: usize, len: usize) -> Word {
    if n < 7 {
        Word::Reg(lift::RESULTS[n])
    } else if len >= 39 && n >= len - 32 {
        Word::Lane(n + 32 - len)
    } else {
        Word::Other
    }
}

impl Graph<'_> {
    fn node(&mut self) -> u32 {
        self.nodes += 1;
        self.nodes - 1
    }

    fn name(&self, id: u32, n: usize) -> Option<usize> {
        if n == 0 {
            return Some(0);
        }
        reg(self.batch.extra_registers.get(&id)?.get(n - 1)?)
    }

    fn root(&mut self, env: &[u32], v: Value, id: u32, why: &'static str) {
        if let Value::Slot(n) = v
            && env[n] != NONE
        {
            self.roots.push((env[n], id, why));
        }
    }

    fn edge(&mut self, env: &[u32], from: u32, v: Value) {
        if let Value::Slot(n) = v
            && env[n] != NONE
        {
            self.edges.push((from, env[n]));
        }
    }

    fn host_arguments(&mut self, env: &[u32], id: u32, target: Option<u32>, arguments: &[Value]) {
        let known = target.filter(|t| self.batch.functions.contains_key(t));
        if target.is_some() && known.is_none() {
            self.refused += 1;
        }
        for (n, &v) in arguments.iter().enumerate() {
            let at = match argument(n, arguments) {
                Word::Reg(4) | Word::Other => {
                    self.root(env, v, id, if matches!(argument(n, arguments), Word::Other) { "x87 value or call word" } else { "stack pointer" });
                    continue;
                }
                Word::Reg(n) => n,
                Word::Lane(n) => n + 8,
            };
            if let Some(target) = known {
                let f = &self.batch.functions[&target];
                let k = f.inputs.iter().position(|(name, _)| reg(name) == Some(at));
                if let Some(k) = k {
                    self.edge(env, self.inputs[&target] + k as u32, v);
                }
            } else if let Some(target) = target {
                if at < 8 {
                    self.root(env, v, id, "argument of a refused function");
                } else if let Some(&first) = self.refused_nodes.get(&target) {
                    self.edge(env, first + at as u32 - 8, v);
                } else {
                    self.missing += 1;
                    self.root(env, v, id, "argument of a function nobody could read");
                }
            } else {
                self.edge(env, self.arguments[at], v);
            }
        }
    }

    fn block(&mut self, id: u32, mut b: &Block, env: &mut Vec<u32>, yields: u32, params: u32) {
        let outer = env.len();
        loop {
            for &op in &b.ops {
                let own = if op.produces_value() { self.node() } else { NONE };
                let mut copy = op;
                let effect = op.has_effect();
                let why = if effect { effect_name(op) } else { "" };
                copy.map_values(&mut |v| {
                    if effect {
                        self.root(env, v, id, why);
                    } else {
                        self.edge(env, own, v);
                    }
                    v
                });
                if own != NONE {
                    env.push(own);
                }
            }
            let added = b.exit.child_slots();
            match &b.exit {
                Exit::Branch { condition, yes, no } => {
                    self.root(env, *condition, id, "branch condition");
                    self.block(id, yes, env, yields, params);
                    b = no;
                }
                Exit::Join { condition, yes, no, next } => {
                    self.root(env, *condition, id, "branch condition");
                    let first = self.nodes;
                    self.nodes += added as u32;
                    self.block(id, yes, env, first, params);
                    self.block(id, no, env, first, params);
                    env.extend((0..added as u32).map(|n| first + n));
                    b = next;
                }
                Exit::Loop { initial, body } => {
                    let first = self.nodes;
                    self.nodes += added as u32;
                    for (n, &v) in initial.iter().enumerate() {
                        self.edge(env, first + n as u32, v);
                    }
                    env.extend((0..added as u32).map(|n| first + n));
                    // The body of a loop ends this block.
                    self.block(id, body, env, yields, first);
                    break;
                }
                Exit::Continue(vs) => {
                    for (n, &v) in vs.iter().enumerate() {
                        self.edge(env, params + n as u32, v);
                    }
                    break;
                }
                Exit::Yield(vs) => {
                    for (n, &v) in vs.iter().enumerate() {
                        self.edge(env, yields + n as u32, v);
                    }
                    break;
                }
                Exit::Return(v) => {
                    self.edge(env, self.outputs[&id], *v);
                    break;
                }
                Exit::ReturnWithStack { value, pointer } => {
                    self.edge(env, self.outputs[&id], *value);
                    self.root(env, *pointer, id, "stack pointer, x87 value or call word");
                    break;
                }
                Exit::ReturnMany { values, pointer } => {
                    for (n, &v) in values.iter().enumerate() {
                        self.edge(env, self.outputs[&id] + n as u32, v);
                    }
                    if let Some(v) = pointer {
                        self.root(env, *v, id, "stack pointer, x87 value or call word");
                    }
                    break;
                }
                Exit::TailCall { target, arguments, .. } => {
                    let to = self.target(env, id, *target);
                    self.host_arguments(env, id, to, arguments);
                    self.edges.push((self.outputs[&id], self.results[0]));
                    break;
                }
                Exit::Call { target, arguments, next }
                | Exit::CallMany { target, arguments, next, .. } => {
                    let to = self.target(env, id, *target);
                    let linked = to.filter(|t| {
                        (self.batch.functions.get(t)).is_some_and(|f| f.inputs.len() == arguments.len())
                    });
                    if linked.is_none() && let Some(t) = to && let Some(f) = self.batch.functions.get(&t) {
                        let host = self.batch.host_reasons.contains_key(&(id, t));
                        *self.odd.entry((host, f.inputs.len(), arguments.len(), added)).or_default() += 1;
                        if arguments.len() < 10 || !host { self.odd_at.entry((host, arguments.len())).or_insert((id, t)); }
                    }
                    if let Some(t) = linked {
                        for (n, &v) in arguments.iter().enumerate() {
                            self.edge(env, self.inputs[&t] + n as u32, v);
                        }
                    } else {
                        self.host_arguments(env, id, to, arguments);
                    }
                    let known = to.filter(|t| self.batch.functions.contains_key(t));
                    for n in 0..added {
                        let own = self.node();
                        env.push(own);
                        let word = if let Some(t) = linked {
                            self.edges.push((own, self.outputs[&t] + n as u32));
                            match self.name(t, n) {
                                Some(r) if r < 8 => Word::Reg(r),
                                Some(r) => Word::Lane(r - 8),
                                None => Word::Other,
                            }
                        } else {
                            let word = result(n, added);
                            let at = match word {
                                Word::Reg(r) => r,
                                Word::Lane(r) => r + 8,
                                Word::Other => usize::MAX,
                            };
                            if at != usize::MAX && let Some(t) = known {
                                let names = self.batch.extra_registers.get(&t).map_or(0, Vec::len);
                                if let Some(k) = (0..=names).find(|&k| self.name(t, k) == Some(at)) {
                                    self.edges.push((own, self.outputs[&t] + k as u32));
                                }
                            } else if at != usize::MAX && at >= 8 && let Some(first) = to.and_then(|t| self.refused_nodes.get(&t)) {
                                self.edges.push((own, first + 32 + at as u32 - 8));
                            } else if at != usize::MAX && to.is_none() {
                                self.edges.push((own, self.results[at]));
                            }
                            word
                        };
                        self.sites.push(Site { node: own, word, host: to.is_none_or(|t| linked.is_none() || self.batch.host_reasons.contains_key(&(id, t))), function: id, target: to });
                    }
                    b = next;
                }
            }
        }
        env.truncate(outer);
    }

    fn target(&mut self, env: &[u32], id: u32, v: Value) -> Option<u32> {
        match v {
            Value::Literal(_, n) => Some(n as u32),
            Value::Slot(_) => {
                self.root(env, v, id, "call target");
                None
            }
        }
    }
}

fn effect_name(op: crate::ir::Op) -> &'static str {
    use crate::ir::Op;
    match op {
        Op::Store { .. } => "stored word",
        Op::Wide { store: Some(_), .. } => "stored vector",
        Op::Load { .. } | Op::Wide { .. } => "address of a read",
        Op::Divide { .. } => "division",
        Op::CheckFrame { .. } | Op::CheckTarget { .. } => "frame or target check",
        _ => "processor service",
    }
}

pub(super) fn report(batch: &Batch, uses: &BTreeMap<u32, Uses>) {
    run(batch, uses, None);
    for path in std::env::var("OX_ONLY").unwrap().split(':') {
        let text = std::fs::read_to_string(path).unwrap();
        let only = text.lines().map(|l| u32::from_str_radix(l, 16).unwrap()).collect();
        eprintln!("DEMAND ==== scope {path}");
        run(batch, uses, Some(&only));
    }
}

fn run(batch: &Batch, uses: &BTreeMap<u32, Uses>, only: Option<&BTreeSet<u32>>) {
    let skip = |id: u32| only.is_some_and(|o| !o.contains(&id));
    let mut g = Graph {
        batch,
        edges: vec![],
        roots: vec![],
        nodes: 80,
        inputs: BTreeMap::new(),
        outputs: BTreeMap::new(),
        arguments: std::array::from_fn(|n| n as u32),
        results: std::array::from_fn(|n| 40 + n as u32),
        refused: 0,
        missing: 0,
        odd: BTreeMap::new(),
        odd_at: BTreeMap::new(),
        sites: vec![],
        refused_uses: uses,
        refused_nodes: BTreeMap::new(),
    };
    for (&id, f) in &batch.functions {
        g.inputs.insert(id, g.nodes);
        g.nodes += f.inputs.len() as u32;
        g.outputs.insert(id, g.nodes);
        g.nodes += 1 + batch.extra_registers.get(&id).map_or(0, Vec::len) as u32 + 8;
    }
    for (&id, u) in uses.iter().filter(|(id, _)| !skip(**id) || !batch.skipped.contains_key(id)) {
        g.refused_nodes.insert(id, g.nodes);
        g.nodes += 64;
        let _ = u;
    }
    for (&id, u) in uses {
        let Some(&first) = g.refused_nodes.get(&id) else { continue };
        for lane in 0..32u32 {
            let has = |m: u32| m & (1 << lane) != 0;
            let (own, out) = (first + lane, first + 32 + lane);
            // Whoever holds its address can call it.
            g.edges.push((own, g.arguments[8 + lane as usize]));
            g.edges.push((g.results[8 + lane as usize], out));
            if u.unknown || has(u.reads.0) {
                g.roots.push((own, id, if u.unknown { "code nobody could read" } else { "read in a refused function" }));
            }
            if has(u.leaves.0) {
                g.edges.push((out, own));
            }
            for &(target, lanes) in &u.calls {
                let known = target.filter(|t| batch.functions.contains_key(t));
                let refused = target.and_then(|t| g.refused_nodes.get(&t)).copied();
                let input = match (known, refused) {
                    (Some(t), _) => (batch.functions[&t].inputs.iter()).position(|(name, _)| reg(name) == Some(8 + lane as usize)).map(|k| g.inputs[&t] + k as u32),
                    (_, Some(first)) => Some(first + lane),
                    _ => Some(g.arguments[8 + lane as usize]),
                };
                // Register uses are not read here, so count them as uses.
                if lane == 0 && let Some(t) = known {
                    for k in 1..=batch.extra_registers.get(&t).map_or(0, Vec::len) {
                        if g.name(t, k).is_some_and(|at| at < 8) {
                            g.roots.push((g.outputs[&t] + k as u32, id, "register after a call in a refused function"));
                        }
                    }
                }
                let output = match (known, refused) {
                    (Some(t), _) => {
                        let names = batch.extra_registers.get(&t).map_or(0, Vec::len);
                        (0..=names).find(|&k| g.name(t, k) == Some(8 + lane as usize)).map(|k| g.outputs[&t] + k as u32)
                    }
                    (_, Some(first)) => Some(first + 32 + lane),
                    _ => Some(g.results[8 + lane as usize]),
                };
                if has(lanes.0) && let Some(to) = input {
                    g.edges.push((to, own));
                }
                if let Some(from) = output {
                    if u.unknown || has(u.reads.1) {
                        g.roots.push((from, id, "result read in a refused function"));
                    }
                    if has(u.leaves.1) {
                        g.edges.push((out, from));
                    }
                    // A lane from one call can go into another.
                    for &(next, lanes) in &u.calls {
                        if !has(lanes.1) {
                            continue;
                        }
                        let into = match next {
                            Some(t) if batch.functions.contains_key(&t) => (batch.functions[&t].inputs.iter()).position(|(name, _)| reg(name) == Some(8 + lane as usize)).map(|k| g.inputs[&t] + k as u32),
                            Some(t) if g.refused_nodes.contains_key(&t) => Some(g.refused_nodes[&t] + lane),
                            _ => Some(g.arguments[8 + lane as usize]),
                        };
                        if let Some(into) = into {
                            g.edges.push((into, from));
                        }
                    }
                }
            }
        }
    }
    for &id in batch.outside.iter().filter(|&&id| !skip(id)) {
        let Some(f) = batch.functions.get(&id) else { continue };
        for (k, (name, _)) in f.inputs.iter().enumerate() {
            if let Some(at) = reg(name) {
                g.edges.push((g.inputs[&id] + k as u32, g.arguments[at]));
            }
        }
        for k in 0..=batch.extra_registers.get(&id).map_or(0, Vec::len) {
            if let Some(at) = g.name(id, k) {
                g.edges.push((g.results[at], g.outputs[&id] + k as u32));
            }
        }
    }
    for (&id, f) in &batch.functions {
        if skip(id) {
            continue;
        }
        let first = g.inputs[&id];
        let mut env: Vec<u32> = (0..f.inputs.len() as u32).map(|n| first + n).collect();
        g.block(id, &f.body, &mut env, NONE, NONE);
    }
    // Compact adjacency, then a walk from the consumers.
    let mut start = vec![0u32; g.nodes as usize + 1];
    for &(from, _) in &g.edges {
        start[from as usize + 1] += 1;
    }
    for n in 1..start.len() {
        start[n] += start[n - 1];
    }
    let mut at = start.clone();
    let mut to = vec![0u32; g.edges.len()];
    for &(from, next) in &g.edges {
        to[at[from as usize] as usize] = next;
        at[from as usize] += 1;
    }
    // The node that demanded each one, or its position among the roots.
    let mut by = vec![NONE; g.nodes as usize];
    let mut root = vec![NONE; g.nodes as usize];
    let mut steps = vec![0u32; g.nodes as usize];
    let mut work = std::collections::VecDeque::new();
    for (n, &(node, ..)) in g.roots.iter().enumerate() {
        if by[node as usize] == NONE {
            by[node as usize] = EFFECT;
            root[node as usize] = n as u32;
            work.push_back(node);
        }
    }
    while let Some(node) = work.pop_front() {
        for &next in &to[start[node as usize] as usize..start[node as usize + 1] as usize] {
            if by[next as usize] == NONE {
                by[next as usize] = node;
                root[next as usize] = root[node as usize];
                steps[next as usize] = steps[node as usize] + 1;
                work.push_back(next);
            }
        }
    }
    let live = |n: u32| by[n as usize] != NONE;
    if only.is_none() && let Ok(path) = std::env::var("OX_CALLEES") {
        // The same walk without the results that only a call by address could want.
        let vague = ["code nobody could read", "register after a call in a refused function", "argument of a refused function", "argument of a function nobody could read"];
        let mut near = vec![NONE; g.nodes as usize];
        let mut work = std::collections::VecDeque::new();
        for (n, &(node, _, why)) in g.roots.iter().enumerate() {
            if !vague.contains(&why) && near[node as usize] == NONE && !(40..80).contains(&node) {
                near[node as usize] = n as u32;
                work.push_back(node);
            }
        }
        while let Some(node) = work.pop_front() {
            for &next in &to[start[node as usize] as usize..start[node as usize + 1] as usize] {
                if near[next as usize] == NONE && !(40..80).contains(&next) {
                    near[next as usize] = near[node as usize];
                    work.push_back(next);
                }
            }
        }
        for line in std::fs::read_to_string(path).unwrap().lines() {
            let id = u32::from_str_radix(line, 16).unwrap();
            if !batch.functions.contains_key(&id) {
                eprintln!("CALLEE\t{id:08x}\t-\tnot converted\t\t");
            }
            for (k, name) in batch.extra_registers.get(&id).into_iter().flatten().enumerate() {
                let node = g.outputs[&id] + 1 + k as u32;
                let (status, at) = if near[node as usize] != NONE {
                    let (_, at, why) = g.roots[near[node as usize] as usize];
                    ("read", format!("{at:08x}\t{why}"))
                } else if live(node) {
                    ("unproven", "\t".to_owned())
                } else {
                    ("no reader", "\t".to_owned())
                };
                eprintln!("CALLEE\t{id:08x}\t{name}\t{status}\t{at}");
            }
        }
        std::process::exit(0);
    }
    eprintln!("DEMAND odd (host reason, inputs, arguments, results) {:?} at {:x?}", g.odd, g.odd_at);
    for id in [0x20cddu32, 0x3f85d0, 0x3f8630] { if let Some(f) = batch.functions.get(&id) { eprintln!("DEMAND inputs {id:x} {:?} extra {:?}", f.inputs.iter().map(|i| i.0.as_str()).collect::<Vec<_>>(), batch.extra_registers.get(&id)); } }
    eprintln!("DEMAND nodes {} edges {} roots {} functions {} outside {} calls to refused functions {} refused functions read {} not readable {}", g.nodes, g.edges.len(), g.roots.len(), batch.functions.len(), batch.outside.len(), g.refused, uses.values().filter(|u| !u.unknown).count(), uses.values().filter(|u| u.unknown).count());
    let mut counts = BTreeMap::<(String, &str), [usize; 2]>::new();
    let mut why = BTreeMap::<(String, &str), usize>::new();
    let mut shown = BTreeMap::<String, Vec<String>>::new();
    for s in &g.sites {
        let kind = match (s.host, s.target) {
            (false, _) => "converted callee",
            (true, None) => "call by address",
            (true, Some(_)) => "known target through the host",
        };
        let what = match s.word {
            Word::Lane(n) if n % 4 == 0 => "lane 0".to_owned(),
            Word::Lane(_) => "lanes 1-3".to_owned(),
            Word::Reg(n) => format!("reg {}", lift::INPUTS[n]),
            Word::Other => "other".to_owned(),
        };
        let yes = live(s.node);
        counts.entry((what.clone(), kind)).or_default()[usize::from(yes)] += 1;
        if yes && matches!(s.word, Word::Lane(_)) {
            let (_, at, reason) = g.roots[root[s.node as usize] as usize];
            *why.entry((format!("{what} {kind}"), reason)).or_default() += 1;
            let Word::Lane(n) = s.word else { unreachable!() };
            let list = shown.entry(format!("{what} {kind} {reason}")).or_default();
            if list.len() < 4 && steps[s.node as usize] < 12 {
                list.push(format!("{} in {:08x} from {} used in {at:08x} after {} steps", XMM_LANES[n], s.function, s.target.map_or("address".into(), |t| format!("{t:08x}")), steps[s.node as usize]));
            }
        }
    }
    for ((what, kind), [no, yes]) in &counts {
        eprintln!("DEMAND result {what}, {kind}: demanded {yes} not {no}");
    }
    for ((what, reason), n) in &why {
        eprintln!("DEMAND first consumer {what}: {reason} {n}");
    }
    for (what, list) in &shown {
        for one in list {
            eprintln!("DEMAND example {what}: {one}");
        }
    }
    // Union over the functions that a call by address can reach.
    let list = |base: &[u32; 40]| -> Vec<&str> {
        (0..40).filter(|&n| live(base[n])).map(|n| if n < 8 { lift::INPUTS[n] } else { XMM_LANES[n - 8] }).collect()
    };
    eprintln!("DEMAND arguments that some by-address function wants: {:?}", list(&g.arguments));
    eprintln!("DEMAND results that some by-address caller wants: {:?}", list(&g.results));
    // Signature entries that nobody wants.
    let mut results = BTreeMap::<(&str, &str), [usize; 2]>::new();
    let mut inputs = BTreeMap::<(&str, &str), [usize; 2]>::new();
    let mut readers = BTreeMap::<&str, (usize, Vec<u32>)>::new();
    for (&id, f) in &batch.functions {
        if skip(id) {
            continue;
        }
        let out = if batch.outside.contains(&id) { "outside" } else { "inside" };
        for (k, name) in batch.extra_registers.get(&id).into_iter().flatten().enumerate() {
            let what = match reg(name) {
                Some(n) if n >= 8 && n % 4 == 0 => "lane 0",
                Some(n) if n >= 8 => "lanes 1-3",
                Some(_) => "register",
                None => "other",
            };
            results.entry((what, out)).or_default()[usize::from(live(g.outputs[&id] + 1 + k as u32))] += 1;
        }
        for (k, (name, _)) in f.inputs.iter().enumerate() {
            let Some(n) = reg(name) else { continue };
            let what = if n < 8 { "register" } else if n % 4 == 0 { "lane 0" } else { "lanes 1-3" };
            let yes = live(g.inputs[&id] + k as u32);
            inputs.entry((what, out)).or_default()[usize::from(yes)] += 1;
            if yes && out == "outside" {
                let r = readers.entry(name).or_default();
                r.0 += 1;
                if r.1.len() < 6 { r.1.push(id); }
            }
        }
    }
    eprintln!("DEMAND signature results [not, demanded]: {results:?}");
    eprintln!("DEMAND signature inputs [not, demanded]: {inputs:?}");
    for (name, (n, first)) in &readers {
        eprintln!("DEMAND by-address readers of {name}: {n} {first:x?}");
    }
}

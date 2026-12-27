//! Turn a loop over a state number back into nested loops, branches and
//! guards. The lifter writes one arm per basic block when a function has no
//! structured form of its own. Dominators show how those arms nest.
//!
//! This works on the emitted lines. The loop's variables are ordinary mutable
//! bindings by then, so an arm can move without renumbering anything. Both
//! versions are then reduced to flow graphs and compared step by step. A loop
//! that differs in any way, or has more than one entry, keeps its old form.
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

type State = u32;
type Label = usize;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Node {
    /// One line, with any indentation beyond that of its block.
    Line(String),
    If {
        condition: String,
        /// The first block runs when the condition is false.
        inverted: bool,
        yes: Vec<Node>,
        no: Vec<Node>,
    },
    /// Any other braces. Jumps inside a nested loop stay inside it.
    Opaque(Vec<(String, Vec<Node>)>, String),
    /// A `match` with jumps in its cases, by the text before each body.
    Switch(String, Vec<(String, Vec<Node>)>),
    /// Leave the arm for another state.
    Jump(State),
    /// Leave the whole loop with a value.
    Exit(String),
    Continue(Label),
    Break(Label),
    Loop(Label, Vec<Node>),
    Block(Label, Vec<Node>),
}
use Node::*;

pub(super) fn tree(
    lines: &mut std::iter::Peekable<std::str::Lines<'_>>,
    depth: usize,
) -> Option<Vec<Node>> {
    let mut nodes = Vec::new();
    while let Some(&line) = lines.peek() {
        let text = line.trim_start();
        if text.starts_with('}') {
            return Some(nodes);
        }
        lines.next();
        if text.is_empty() {
            continue;
        }
        if !text.ends_with('{') {
            let indent = line.len() - text.len();
            let extra = indent.checked_sub(4 * depth)?;
            nodes.push(Line(format!("{}{text}", " ".repeat(extra))));
            continue;
        }
        let mut parts = vec![(text.to_owned(), tree(lines, depth + 1)?)];
        let close = loop {
            let line = lines.next()?.trim_start();
            if !line.ends_with('{') {
                break line.to_owned();
            }
            parts.push((line.to_owned(), tree(lines, depth + 1)?));
        };
        nodes.push(branch(parts, close));
    }
    Some(nodes)
}

fn branch(mut parts: Vec<(String, Vec<Node>)>, close: String) -> Node {
    let condition = parts[0]
        .0
        .strip_prefix("if ")
        .and_then(|s| s.strip_suffix(" {"))
        .map(str::to_owned);
    let plain = match parts.as_slice() {
        [_] => true,
        [_, (head, _)] => head == "} else {",
        _ => false,
    };
    match condition {
        Some(condition) if plain && close == "}" => {
            let no = if parts.len() == 2 {
                parts.pop().unwrap().1
            } else {
                Vec::new()
            };
            If {
                condition,
                inverted: false,
                yes: parts.pop().unwrap().1,
                no,
            }
        }
        _ => Opaque(parts, close),
    }
}

/// The cases of a `match` that stands as a statement of its own.
fn switch(node: Node) -> Result<Node, Node> {
    let cases = |parts: &[(String, Vec<Node>)], close: &str| {
        let [(head, body)] = parts else { return None };
        if !head.starts_with("match ") || close != "}" {
            return None;
        }
        body.iter()
            .map(|case| match case {
                Line(s) => Some((s.strip_suffix(" => {}")?.to_owned(), Vec::new())),
                Opaque(parts, close) if close == "}" => {
                    let [(head, body)] = parts.as_slice() else {
                        return None;
                    };
                    Some((head.strip_suffix(" => {")?.to_owned(), body.clone()))
                }
                _ => None,
            })
            .collect::<Option<Vec<_>>>()
    };
    match node {
        Opaque(mut parts, close) => match cases(&parts, &close) {
            Some(cases) => Ok(Switch(parts.remove(0).0, cases)),
            None => Err(Opaque(parts, close)),
        },
        node => Err(node),
    }
}

/// Whether control never reaches the node after these.
pub(super) fn leaves(nodes: &[Node]) -> bool {
    match nodes.last() {
        Some(Line(s)) => {
            s == "continue;" || s.starts_with("break") || s.starts_with("return") || s == "loop {}"
        }
        Some(If { yes, no, .. }) => leaves(yes) && leaves(no),
        Some(Switch(_, cases)) => cases.iter().all(|(_, body)| leaves(body)),
        Some(Jump(_) | Exit(_) | Continue(_) | Break(_)) => true,
        _ => false,
    }
}

fn number(text: &str) -> Option<State> {
    text.strip_suffix("u32").unwrap_or(text).parse().ok()
}

/// Split at top-level commas.
pub(super) fn fields(text: &str) -> Vec<&str> {
    let (mut depth, mut start, mut out) = (0i32, 0, Vec::new());
    for (i, c) in text.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                out.push(text[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(text[start..].trim());
    out
}

pub(super) fn mentions(text: &str, name: &str) -> bool {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    text.match_indices(name)
        .any(|(at, _)| !text[..at].ends_with(word) && !text[at + name.len()..].starts_with(word))
}

struct Reader<'a> {
    name: &'a str,
    arms: BTreeMap<State, Vec<Node>>,
    /// The arm for every state that no test names.
    rest: Option<Vec<Node>>,
}

impl Reader<'_> {
    fn dispatch(&mut self, mut nodes: Vec<Node>, low: State, high: Option<State>) -> Option<()> {
        let on_state = match nodes.first() {
            Some(If { condition, .. }) => mentions(condition, self.name),
            Some(Opaque(parts, _)) => parts[0].0 == format!("match {} {{", self.name),
            _ => false,
        };
        if !on_state {
            return self.last(nodes, low, high);
        }
        let after = nodes.split_off(1);
        match nodes.pop()? {
            If {
                condition,
                yes,
                mut no,
                ..
            } => {
                if !after.is_empty() {
                    if !no.is_empty() || !leaves(&yes) {
                        return None;
                    }
                    no = after;
                }
                let test = condition.strip_prefix(self.name)?;
                if let Some(n) = test.strip_prefix(" < ") {
                    let middle = number(n)?;
                    self.dispatch(yes, low, Some(middle))?;
                    return self.dispatch(no, middle, high);
                }
                let (one, others) = if let Some(n) = test.strip_prefix(" == ") {
                    ((number(n)?, yes), no)
                } else {
                    ((number(test.strip_prefix(" != ")?)?, no), yes)
                };
                self.arm(one.0, one.1)?;
                self.dispatch(others, low, high)
            }
            Opaque(parts, _) if after.is_empty() => {
                let [(_, cases)] = <[_; 1]>::try_from(parts).ok()?;
                for case in cases {
                    let Opaque(parts, close) = case else {
                        return None;
                    };
                    let [(head, body)] = <[_; 1]>::try_from(parts).ok()?;
                    if close != "}" {
                        return None;
                    }
                    match head.strip_suffix(" => {")? {
                        "_" => self.last(body, low, high)?,
                        test => match test.split_once("..=") {
                            Some((a, b)) => {
                                self.dispatch(body, number(a)?, Some(number(b)? + 1))?;
                            }
                            None => {
                                // States that share an arm all go to the first.
                                let mut states = test.split(" | ").map(number);
                                let first = states.next()??;
                                self.arm(first, body)?;
                                for state in states {
                                    self.arm(state?, vec![Jump(first)])?;
                                }
                            }
                        },
                    }
                }
                Some(())
            }
            _ => None,
        }
    }

    /// The arm left when every other state in the range has its own.
    fn last(&mut self, body: Vec<Node>, low: State, high: Option<State>) -> Option<()> {
        let Some(high) = high.filter(|high| high - low <= 4096) else {
            return self.rest.replace(body).is_none().then_some(());
        };
        let mut free = (low..high).filter(|n| !self.arms.contains_key(n));
        match (free.next(), free.next()) {
            (Some(n), None) => self.arm(n, body),
            _ => None,
        }
    }

    fn arm(&mut self, state: State, body: Vec<Node>) -> Option<()> {
        self.arms.insert(state, body).is_none().then_some(())
    }

    /// Replace the end of every path by the state it goes to.
    fn jumps(&self, nodes: Vec<Node>, own: State, tail: bool) -> Option<Vec<Node>> {
        let mut out = Vec::new();
        let mut next = None;
        let count = nodes.len();
        for (i, node) in nodes.into_iter().enumerate() {
            let last = tail && i + 1 == count;
            if next.is_some() && node != Line("continue;".into()) {
                return None;
            }
            match node {
                Line(s) if s == "continue;" => {
                    out.push(Jump(next.unwrap_or(own)));
                    return (i + 1 == count).then_some(out);
                }
                Line(s) if s.starts_with("break") => {
                    let value = s.strip_prefix("break")?.strip_suffix(';')?.trim();
                    out.push(Exit(value.into()));
                    return (i + 1 == count).then_some(out);
                }
                Line(s) if mentions(&s, self.name) => {
                    let (kept, to) = self.assignment(&s)?;
                    out.extend(kept.map(Line));
                    next = Some(to);
                }
                If {
                    condition,
                    inverted,
                    yes,
                    no,
                } => {
                    if mentions(&condition, self.name) {
                        return None;
                    }
                    let closed = last && !no.is_empty();
                    let node = If {
                        condition,
                        inverted,
                        yes: self.jumps(yes, own, last)?,
                        no: if no.is_empty() {
                            no
                        } else {
                            self.jumps(no, own, last)?
                        },
                    };
                    out.push(node);
                    if closed {
                        return Some(out);
                    }
                }
                Opaque(parts, close) => {
                    let mut text = String::new();
                    let node = Opaque(parts, close);
                    print(std::slice::from_ref(&node), 0, &Names::default(), &mut text);
                    if !mentions(&text, self.name) && contained(&node, false) {
                        out.push(node);
                        continue;
                    }
                    let Ok(Switch(head, cases)) = switch(node) else {
                        return None;
                    };
                    if mentions(&head, self.name) {
                        return None;
                    }
                    let cases = cases
                        .into_iter()
                        .map(|(test, body)| Some((test, self.jumps(body, own, last)?)))
                        .collect::<Option<_>>()?;
                    out.push(Switch(head, cases));
                    if last {
                        return Some(out);
                    }
                }
                node => out.push(node),
            }
        }
        if tail && !leaves(&out) {
            out.push(Jump(next.unwrap_or(own)));
        } else if next.is_some() {
            return None;
        }
        Some(out)
    }

    fn assignment(&self, line: &str) -> Option<(Option<String>, State)> {
        let (left, right) = line.strip_suffix(';')?.split_once(" = ")?;
        if left == self.name {
            return Some((None, number(right)?));
        }
        let inside = |s: &'_ str| -> Option<Vec<String>> {
            let s = s.strip_prefix('(')?.strip_suffix(')')?;
            Some(fields(s).into_iter().map(str::to_owned).collect())
        };
        let (mut names, mut values) = (inside(left)?, inside(right)?);
        if names.len() != values.len() {
            return None;
        }
        let at = names.iter().position(|n| n == self.name)?;
        names.remove(at);
        let to = number(&values.remove(at))?;
        if names.iter().chain(&values).any(|s| mentions(s, self.name)) {
            return None;
        }
        let kept = match (names.as_slice(), values.as_slice()) {
            ([name], [value]) => format!("{name} = {value};"),
            _ => format!("({}) = ({});", names.join(", "), values.join(", ")),
        };
        Some((Some(kept), to))
    }
}

/// Whether any path leaves the whole loop with a break.
fn exits(nodes: &[Node]) -> bool {
    nodes.iter().any(|node| match node {
        Exit(_) => true,
        If { yes, no, .. } => exits(yes) || exits(no),
        Switch(_, cases) => cases.iter().any(|(_, body)| exits(body)),
        Loop(_, body) | Block(_, body) => exits(body),
        _ => false,
    })
}

/// Whether every unlabelled jump in these braces belongs to a loop in them.
pub(super) fn contained(node: &Node, mut looped: bool) -> bool {
    match node {
        Line(s) => {
            looped || !(s.starts_with("continue") || s.starts_with("break")) || s.contains('\'')
        }
        If { yes, no, .. } => yes.iter().chain(no).all(|n| contained(n, looped)),
        Opaque(parts, _) => {
            let head = &parts[0].0;
            looped |= head.ends_with("loop {") || head.contains("while ") || head.contains("for ");
            parts
                .iter()
                .flat_map(|p| &p.1)
                .all(|n| contained(n, looped))
        }
        _ => true,
    }
}

fn links(nodes: &[Node]) -> bool {
    let text = |s: &str| s.contains("self::") || s.contains("super::");
    nodes.iter().any(|node| match node {
        Line(s) | Exit(s) => text(s),
        If {
            condition, yes, no, ..
        } => text(condition) || links(yes) || links(no),
        Opaque(parts, close) => {
            text(close) || parts.iter().any(|(head, body)| text(head) || links(body))
        }
        Switch(head, cases) => text(head) || cases.iter().any(|(_, body)| links(body)),
        Loop(_, body) | Block(_, body) => links(body),
        Jump(_) | Continue(_) | Break(_) => false,
    })
}

fn targets(nodes: &[Node], out: &mut Vec<State>) {
    for node in nodes {
        match node {
            Jump(to) => out.push(*to),
            If { yes, no, .. } => {
                targets(yes, out);
                targets(no, out);
            }
            Switch(_, cases) => cases.iter().for_each(|(_, body)| targets(body, out)),
            _ => {}
        }
    }
}

struct Graph {
    arms: BTreeMap<State, Vec<Node>>,
    /// States in reverse postorder, and the place of each.
    order: Vec<State>,
    at: BTreeMap<State, usize>,
    above: BTreeMap<State, State>,
    /// Members of the loop at each header.
    loops: BTreeMap<State, BTreeSet<State>>,
    /// Forward edges into each state.
    entries: BTreeMap<State, usize>,
}

impl Graph {
    fn new(arms: BTreeMap<State, Vec<Node>>, start: State) -> Option<Self> {
        let next: BTreeMap<State, Vec<State>> = arms
            .iter()
            .map(|(&n, body)| {
                let mut to = Vec::new();
                targets(body, &mut to);
                (n, to)
            })
            .collect();
        let mut order = Vec::new();
        let mut seen = BTreeSet::from([start]);
        let mut stack = vec![(start, 0)];
        while let Some((n, i)) = stack.last_mut() {
            match next.get(n)?.get(*i) {
                Some(&to) => {
                    *i += 1;
                    if seen.insert(to) {
                        stack.push((to, 0));
                    }
                }
                None => {
                    order.push(*n);
                    stack.pop();
                }
            }
        }
        order.reverse();
        let at: BTreeMap<_, _> = order.iter().copied().zip(0..).collect();
        let mut from: BTreeMap<State, Vec<State>> = BTreeMap::new();
        for &n in &order {
            for &to in &next[&n] {
                from.entry(to).or_default().push(n);
            }
        }
        let mut above = BTreeMap::from([(start, start)]);
        loop {
            let mut changed = false;
            for n in &order[1..] {
                let mut best: Option<State> = None;
                for &p in from[n].iter().filter(|p| above.contains_key(p)) {
                    best = Some(best.map_or(p, |mut a| {
                        let mut b = p;
                        while a != b {
                            if at[&a] > at[&b] {
                                a = above[&a];
                            } else {
                                b = above[&b];
                            }
                        }
                        a
                    }));
                }
                changed |= above.insert(*n, best?) != best;
            }
            if !changed {
                break;
            }
        }
        let mut graph = Self {
            arms,
            order,
            at,
            above,
            loops: BTreeMap::new(),
            entries: BTreeMap::new(),
        };
        for &n in &graph.order {
            for &to in &next[&n] {
                if graph.at[&to] > graph.at[&n] {
                    *graph.entries.entry(to).or_default() += 1;
                    continue;
                }
                if !graph.dominates(to, n) {
                    return None;
                }
                let members = graph.loops.entry(to).or_default();
                members.insert(to);
                let mut work = vec![n];
                while let Some(n) = work.pop() {
                    if members.insert(n) {
                        work.extend(&from[&n]);
                    }
                }
            }
        }
        Some(graph)
    }

    fn dominates(&self, a: State, mut b: State) -> bool {
        while self.at[&b] > self.at[&a] {
            b = self.above[&b];
        }
        a == b
    }

    /// The outermost loop that a state follows although only its members
    /// lead there.
    fn left(&self, n: State) -> Option<State> {
        let above = self.above[&n];
        self.order
            .iter()
            .copied()
            .find(|h| (self.loops.get(h)).is_some_and(|m| m.contains(&above) && !m.contains(&n)))
    }

    /// States to write after `n` instead of at the jump that reaches them.
    /// The second list goes behind the loop at `n`.
    fn placed(&self, n: State) -> [Vec<State>; 2] {
        let mut inside = Vec::new();
        let mut behind = Vec::new();
        for &m in &self.order[1..] {
            match self.left(m) {
                Some(h) if h == n => behind.push(m),
                None if self.above[&m] == n && self.entries[&m] > 1 => inside.push(m),
                _ => {}
            }
        }
        // An early return reads best where it happens.
        let ends = |&m: &State| {
            let mut to = Vec::new();
            targets(&self.arms[&m], &mut to);
            self.entries[&m] == 1 && to.is_empty()
        };
        if behind.len() > 1 {
            let keep = behind.iter().all(ends);
            let last = behind.last().copied();
            behind.retain(|m| !ends(m) || (keep && Some(*m) == last));
        }
        [inside, behind]
    }
}

type Live = BTreeSet<String>;

/// The variables and values of a plain assignment.
fn assigned(line: &str) -> Option<(Vec<&str>, Vec<&str>)> {
    let (left, right) = line.strip_suffix(';')?.split_once(" = ")?;
    if left.contains(' ') && !left.starts_with('(') {
        return None;
    }
    let list = |s: &str| s.starts_with('(') && s.ends_with(')');
    if !list(left) {
        return Some((vec![left], vec![right]));
    }
    let names = fields(&left[1..left.len() - 1]);
    let values = list(right).then(|| fields(&right[1..right.len() - 1]))?;
    (names.len() == values.len()).then_some((names, values))
}

/// Write several variables at once only if one still needs the old value of
/// another.
fn ordered(mut pairs: Vec<(&str, &str)>) -> Vec<Node> {
    let mut out = Vec::new();
    while !pairs.is_empty() {
        let free = (0..pairs.len()).find(|&i| {
            let others = pairs.iter().enumerate().filter(|(j, _)| *j != i);
            !others
                .into_iter()
                .any(|(_, (_, value))| mentions(value, pairs[i].0))
        });
        let Some(i) = free else { break };
        let (name, value) = pairs.remove(i);
        out.push(Line(format!("{name} = {value};")));
    }
    if !pairs.is_empty() {
        let (names, values): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
        out.push(Line(format!(
            "({}) = ({});",
            names.join(", "),
            values.join(", ")
        )));
    }
    out
}

/// Walk an arm backwards and drop values that no path reads again. `known`
/// holds what each state reads.
fn unread(
    nodes: &mut Vec<Node>,
    vars: &Live,
    known: &BTreeMap<State, Live>,
    mut live: Live,
) -> Live {
    let reads = |text: &str, live: &mut Live| {
        live.extend(vars.iter().filter(|v| mentions(text, v)).cloned());
    };
    let mut out = Vec::new();
    while let Some(mut node) = nodes.pop() {
        match &mut node {
            Jump(to) => live = known.get(to).cloned().unwrap_or_default(),
            Exit(value) => {
                live.clear();
                reads(value, &mut live);
            }
            Line(s) => {
                let store =
                    assigned(s).filter(|(names, _)| names.iter().all(|n| vars.contains(*n)));
                if let Some((names, values)) = store {
                    let pairs: Vec<_> = (names.into_iter().zip(values))
                        .filter(|(name, value)| live.contains(*name) || value.contains('?'))
                        .collect();
                    for (name, _) in &pairs {
                        live.remove(*name);
                    }
                    for (_, value) in &pairs {
                        reads(value, &mut live);
                    }
                    out.extend(ordered(pairs).into_iter().rev());
                    continue;
                }
                if s.starts_with("return") {
                    live.clear();
                }
                reads(s, &mut live);
            }
            If {
                condition, yes, no, ..
            } => {
                let other = unread(no, vars, known, live.clone());
                live = unread(yes, vars, known, live);
                live.extend(other);
                reads(condition, &mut live);
            }
            Switch(head, cases) => {
                let after = std::mem::take(&mut live);
                for (_, body) in cases {
                    live.extend(unread(body, vars, known, after.clone()));
                }
                reads(head, &mut live);
            }
            node => {
                let mut text = String::new();
                print(std::slice::from_ref(node), 0, &Names::default(), &mut text);
                reads(&text, &mut live);
            }
        }
        out.push(node);
    }
    out.reverse();
    *nodes = out;
    live
}

/// A state resets every variable the lifter carries, needed or not.
fn prune(arms: &mut BTreeMap<State, Vec<Node>>) {
    fn collect(nodes: &[Node], vars: &mut Live) {
        for node in nodes {
            match node {
                Line(s) => {
                    let Some((names, _)) = assigned(s) else {
                        continue;
                    };
                    let plain = |n: &str| n.chars().all(|c| c.is_alphanumeric() || c == '_');
                    if names.iter().all(|n| plain(n)) {
                        vars.extend(names.into_iter().map(str::to_owned));
                    }
                }
                If { yes, no, .. } => {
                    collect(yes, vars);
                    collect(no, vars);
                }
                Switch(_, cases) => cases.iter().for_each(|(_, body)| collect(body, vars)),
                _ => {}
            }
        }
    }
    let mut vars = Live::new();
    arms.values().for_each(|body| collect(body, &mut vars));
    let mut known = BTreeMap::new();
    loop {
        let next: BTreeMap<_, _> = arms
            .iter()
            .map(|(&n, body)| (n, unread(&mut body.clone(), &vars, &known, Live::new())))
            .collect();
        if next == known {
            break;
        }
        known = next;
    }
    for body in arms.values_mut() {
        unread(body, &vars, &known, Live::new());
    }
}

#[derive(Default)]
struct Builder {
    /// Where a jump to each state goes in the code being written.
    open: BTreeMap<State, Node>,
    count: Label,
}

impl Builder {
    fn write(&mut self, graph: &Graph, n: State, depth: usize) -> Option<Vec<Node>> {
        // Leave room for the blocks around this function.
        if depth > 200 {
            return None;
        }
        let [inside, behind] = graph.placed(n);
        let labels = |list: &[State], this: &mut Self| {
            list.iter()
                .map(|&m| {
                    this.count += 1;
                    this.open.insert(m, Break(this.count));
                    this.count
                })
                .collect::<Vec<_>>()
        };
        let outer = labels(&behind, self);
        let header = graph.loops.contains_key(&n).then(|| {
            self.count += 1;
            self.open.insert(n, Continue(self.count));
            self.count
        });
        let inner = labels(&inside, self);
        let mut nodes = self.resolve(graph, &graph.arms[&n], depth)?;
        nodes = self.follow(graph, nodes, &inside, &inner, depth)?;
        if let Some(label) = header {
            self.open.remove(&n);
            nodes = vec![Loop(label, nodes)];
        }
        self.follow(graph, nodes, &behind, &outer, depth)
    }

    fn follow(
        &mut self,
        graph: &Graph,
        mut nodes: Vec<Node>,
        states: &[State],
        labels: &[Label],
        depth: usize,
    ) -> Option<Vec<Node>> {
        for (&m, &label) in states.iter().zip(labels) {
            self.open.remove(&m);
            nodes = vec![Block(label, nodes)];
            nodes.extend(self.write(graph, m, depth + 1)?);
        }
        Some(nodes)
    }

    fn resolve(&mut self, graph: &Graph, nodes: &[Node], depth: usize) -> Option<Vec<Node>> {
        let mut out = Vec::new();
        for node in nodes {
            match node {
                Jump(to) => match self.open.get(to) {
                    Some(jump) => out.push(jump.clone()),
                    None => out.extend(self.write(graph, *to, depth + 1)?),
                },
                If {
                    condition,
                    inverted,
                    yes,
                    no,
                } => out.push(If {
                    condition: condition.clone(),
                    inverted: *inverted,
                    yes: self.resolve(graph, yes, depth + 1)?,
                    no: self.resolve(graph, no, depth + 1)?,
                }),
                Switch(head, cases) => {
                    let cases = cases
                        .iter()
                        .map(|(test, body)| {
                            // A case is two levels in.
                            Some((test.clone(), self.resolve(graph, body, depth + 2)?))
                        })
                        .collect::<Option<_>>()?;
                    out.push(Switch(head.clone(), cases));
                }
                node => out.push(node.clone()),
            }
        }
        Some(out)
    }
}

fn uses(nodes: &[Node], jump: &Node) -> usize {
    nodes
        .iter()
        .map(|node| match node {
            If { yes, no, .. } => uses(yes, jump) + uses(no, jump),
            Switch(_, cases) => cases.iter().map(|(_, body)| uses(body, jump)).sum(),
            Loop(_, body) | Block(_, body) => uses(body, jump),
            node => usize::from(node == jump),
        })
        .sum()
}

fn relabel(nodes: &mut [Node], from: Label, to: Label) {
    for node in nodes {
        match node {
            Break(label) if *label == from => *label = to,
            If { yes, no, .. } => {
                relabel(yes, from, to);
                relabel(no, from, to);
            }
            Switch(_, cases) => {
                (cases.iter_mut()).for_each(|(_, body)| relabel(body, from, to));
            }
            Loop(_, body) | Block(_, body) => relabel(body, from, to),
            _ => {}
        }
    }
}

/// Remove jumps to where control goes anyway. `falls` lists every jump that
/// means the same as running off the end.
fn tidy(mut nodes: Vec<Node>, falls: &[Node]) -> Vec<Node> {
    let mut out: Vec<Node> = Vec::new();
    nodes.reverse();
    while let Some(node) = nodes.pop() {
        let last = nodes.is_empty();
        match node {
            jump @ (Continue(_) | Break(_)) => {
                if !falls.contains(&jump) {
                    out.push(jump);
                }
                return out;
            }
            If {
                condition,
                mut inverted,
                mut yes,
                mut no,
            } => {
                if no.is_empty() && !last && leaves(&yes) {
                    // Both sides meet at the end of a block.
                    let meets = matches!(yes.last(), Some(jump @ Break(_)) if falls.contains(jump));
                    if meets {
                        nodes.reverse();
                        no = std::mem::take(&mut nodes);
                    }
                }
                let end = nodes.is_empty();
                let falls = if end { falls } else { &[] };
                // What follows an arm that leaves needs no nesting.
                if !no.is_empty() && end {
                    if leaves(&no) && !leaves(&tidy(no.clone(), falls)) && leaves(&yes) {
                        // Both arms fall through. Keep them side by side.
                    } else if leaves(&tidy(yes.clone(), falls)) {
                        no.reverse();
                        nodes = std::mem::take(&mut no);
                        out.push(If {
                            condition,
                            inverted,
                            yes: tidy(yes, &[]),
                            no,
                        });
                        continue;
                    }
                }
                yes = tidy(yes, falls);
                no = tidy(no, falls);
                if yes.is_empty() {
                    std::mem::swap(&mut yes, &mut no);
                    inverted = !inverted;
                }
                out.push(If {
                    condition,
                    inverted,
                    yes,
                    no,
                });
            }
            Switch(head, cases) => {
                let falls = if last { falls } else { &[] };
                let cases = cases
                    .into_iter()
                    .map(|(test, body)| (test, tidy(body, falls)))
                    .collect();
                out.push(Switch(head, cases));
            }
            Loop(label, body) => {
                let mut body = tidy(body, &[Continue(label)]);
                // The end of a loop reads best as its exit test.
                let again = body.iter().rposition(
                    |n| matches!(n, If { yes, no, .. } if no.is_empty() && *yes == [Continue(label)]),
                );
                if let Some(at) = again
                    && leaves(&body[at + 1..])
                {
                    let rest = body.split_off(at + 1);
                    if let Some(If { inverted, yes, .. }) = body.last_mut() {
                        *inverted = !*inverted;
                        *yes = rest;
                    }
                }
                out.push(Loop(label, body));
            }
            Block(label, mut body) => {
                if let [Loop(inner, _)] = body.as_slice() {
                    // Leaving a block that holds just a loop is leaving the loop.
                    let inner = *inner;
                    relabel(&mut body, label, inner);
                    body.reverse();
                    nodes.extend(body);
                    continue;
                }
                let mut ends = vec![Break(label)];
                if last {
                    ends.extend_from_slice(falls);
                }
                body = tidy(body, &ends);
                if uses(&body, &Break(label)) == 0 {
                    out.extend(body);
                    if leaves(&out) {
                        return out;
                    }
                } else {
                    out.push(Block(label, body));
                }
            }
            node => out.push(node),
        }
    }
    out
}

#[derive(Default)]
struct Names {
    labels: BTreeMap<Label, String>,
    exit: Option<String>,
}

/// Name just the labels that a plain `break` or `continue` cannot reach.
fn label(nodes: &[Node], inner: Option<Label>, need: &mut Vec<Label>) {
    for node in nodes {
        match node {
            Break(l) | Continue(l) if Some(*l) != inner && !need.contains(l) => need.push(*l),
            If { yes, no, .. } => {
                label(yes, inner, need);
                label(no, inner, need);
            }
            Switch(_, cases) => cases.iter().for_each(|(_, body)| label(body, inner, need)),
            Loop(l, body) => label(body, Some(*l), need),
            Block(l, body) => {
                if !need.contains(l) {
                    need.push(*l);
                }
                // Nor does the compiler accept one inside a labelled block.
                label(body, None, need);
            }
            _ => {}
        }
    }
}

/// An integer type, or a literal that names one.
fn integer(word: &str) -> bool {
    let kind = word.trim_start_matches(|c: char| c.is_ascii_hexdigit() || matches!(c, 'x' | '_'));
    matches!(
        kind,
        "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64" | "u128" | "i128" | "usize"
    )
}

pub(super) fn negate(condition: &str) -> String {
    // NaN fails both a comparison and its opposite.
    let plain =
        !condition.contains(" && ") && !condition.contains("f32") && !condition.contains("f64");
    for (a, b) in [
        (" == ", " != "),
        (" != ", " == "),
        (" < ", " >= "),
        (" >= ", " < "),
        (" > ", " <= "),
        (" <= ", " > "),
    ] {
        // Neither does a comparison of names say that they are not floats.
        // A float literal has a point, so a side of digits alone is an integer.
        let digits = |s: &str| !s.is_empty() && s.chars().all(|c| c.is_ascii_digit());
        let number = |s: &str| {
            s.split_once(a).is_some_and(|(x, y)| digits(x) || digits(y))
                || s.split(|c: char| !c.is_alphanumeric() && c != '_')
                    .any(integer)
        };
        let exact = matches!(a, " == " | " != ") || number(condition);
        if plain && exact && condition.matches(a).count() == 1 && !condition.contains(" || ") {
            let (left, right) = condition.split_once(a).unwrap();
            let closed = |s: &str| {
                let mut depth = 0;
                let loose = s.chars().any(|c| {
                    depth += i32::from(c == '(') - i32::from(c == ')');
                    depth < 0 || (depth == 0 && matches!(c, '&' | '|' | '^'))
                });
                depth == 0 && !loose
            };
            if closed(left) && closed(right) {
                return format!("{left}{b}{right}");
            }
        }
    }
    match condition.strip_prefix('!') {
        Some(rest) if rest.chars().all(|c| c.is_alphanumeric() || c == '_') => rest.to_owned(),
        Some(rest) if super::plain::enclosed(rest).is_some() => {
            super::plain::enclosed(rest).unwrap().to_owned()
        }
        _ => format!("!({condition})"),
    }
}

fn print(nodes: &[Node], depth: usize, names: &Names, out: &mut String) {
    let indent = "    ".repeat(depth);
    let name = |l: &Label| {
        names
            .labels
            .get(l)
            .map_or(String::new(), |n| format!(" '{n}"))
    };
    let head = |l: &Label| {
        names
            .labels
            .get(l)
            .map_or(String::new(), |n| format!("'{n}: "))
    };
    for node in nodes {
        match node {
            Line(s) => writeln!(out, "{indent}{s}").unwrap(),
            If {
                condition,
                inverted,
                yes,
                no,
            } => {
                let test = if *inverted {
                    negate(condition)
                } else {
                    condition.clone()
                };
                writeln!(out, "{indent}if {test} {{").unwrap();
                print(yes, depth + 1, names, out);
                if !no.is_empty() {
                    writeln!(out, "{indent}}} else {{").unwrap();
                    print(no, depth + 1, names, out);
                }
                writeln!(out, "{indent}}}").unwrap();
            }
            Opaque(parts, close) => {
                for (head, body) in parts {
                    writeln!(out, "{indent}{head}").unwrap();
                    print(body, depth + 1, names, out);
                }
                writeln!(out, "{indent}{close}").unwrap();
            }
            Switch(head, cases) => {
                writeln!(out, "{indent}{head}").unwrap();
                for (test, body) in cases {
                    if body.is_empty() {
                        writeln!(out, "{indent}    {test} => {{}}").unwrap();
                        continue;
                    }
                    writeln!(out, "{indent}    {test} => {{").unwrap();
                    print(body, depth + 2, names, out);
                    writeln!(out, "{indent}    }}").unwrap();
                }
                writeln!(out, "{indent}}}").unwrap();
            }
            Exit(value) => {
                let exit = names.exit.as_ref().expect("a label for every exit");
                let gap = if value.is_empty() { "" } else { " " };
                writeln!(out, "{indent}break '{exit}{gap}{value};").unwrap();
            }
            Continue(l) => writeln!(out, "{indent}continue{};", name(l)).unwrap(),
            Break(l) => writeln!(out, "{indent}break{};", name(l)).unwrap(),
            Loop(l, body) => {
                let mut body = body.as_slice();
                let mut test = None;
                if let [
                    If {
                        condition,
                        inverted,
                        yes,
                        no,
                    },
                    rest @ ..,
                ] = body
                    && no.is_empty()
                    && yes.as_slice() == [Break(*l)]
                {
                    test = Some(if *inverted {
                        condition.clone()
                    } else {
                        negate(condition)
                    });
                    body = rest;
                }
                let keyword = test.map_or("loop".into(), |t| format!("while {t}"));
                writeln!(out, "{indent}{}{keyword} {{", head(l)).unwrap();
                print(body, depth + 1, names, out);
                writeln!(out, "{indent}}}").unwrap();
            }
            Block(l, body) => {
                writeln!(out, "{indent}{}{{", head(l)).unwrap();
                print(body, depth + 1, names, out);
                writeln!(out, "{indent}}}").unwrap();
            }
            Jump(_) => unreachable!("unresolved state"),
        }
    }
}

/// One step of a flow graph.
#[derive(Clone, Debug)]
enum Step {
    Do(String, usize),
    Test(String, usize, usize),
    Pick(String, Vec<(String, usize)>),
    Go(usize),
    End(String),
}

/// Both versions as graphs over the same kind of steps.
#[derive(Default)]
struct Steps {
    list: Vec<Step>,
    jumps: BTreeMap<Label, [usize; 2]>,
    states: BTreeMap<State, usize>,
}

impl Steps {
    fn add(&mut self, step: Step) -> usize {
        self.list.push(step);
        self.list.len() - 1
    }

    /// Lower the nodes so that they continue at `next`. Returns their entry.
    fn lower(&mut self, nodes: &[Node], mut next: usize) -> usize {
        for node in nodes.iter().rev() {
            next = match node {
                Line(s) if s.starts_with("return") => self.add(Step::End(s.clone())),
                Line(s) => self.add(Step::Do(s.clone(), next)),
                If {
                    condition,
                    inverted,
                    yes,
                    no,
                } => {
                    let yes = self.lower(yes, next);
                    let no = self.lower(no, next);
                    let (a, b) = if *inverted { (no, yes) } else { (yes, no) };
                    self.add(Step::Test(condition.clone(), a, b))
                }
                Opaque(..) => {
                    let mut text = String::new();
                    print(std::slice::from_ref(node), 0, &Names::default(), &mut text);
                    self.add(Step::Do(text, next))
                }
                Switch(head, cases) => {
                    let cases = cases
                        .iter()
                        .map(|(test, body)| (test.clone(), self.lower(body, next)))
                        .collect();
                    self.add(Step::Pick(head.clone(), cases))
                }
                Exit(value) => self.add(Step::End(format!("break {value}"))),
                Jump(to) => self.states[to],
                Continue(l) => self.jumps[l][0],
                Break(l) => self.jumps[l][1],
                Loop(l, body) => {
                    let head = self.add(Step::Go(0));
                    self.jumps.insert(*l, [head, next]);
                    let entry = self.lower(body, head);
                    self.list[head] = Step::Go(entry);
                    head
                }
                Block(l, body) => {
                    self.jumps.insert(*l, [next, next]);
                    self.lower(body, next)
                }
            };
        }
        next
    }

    fn at(&self, mut n: usize) -> Option<(usize, &Step)> {
        for _ in 0..=self.list.len() {
            match &self.list[n] {
                Step::Go(to) => n = *to,
                step => return Some((n, step)),
            }
        }
        // A loop with nothing in it.
        None
    }

    /// Whether both do the same things in the same order on every path.
    fn same(&self, a: usize, other: &Self, b: usize) -> bool {
        let mut seen = BTreeSet::new();
        let mut work = vec![(a, b)];
        while let Some((a, b)) = work.pop() {
            let (Some((a, x)), Some((b, y))) = (self.at(a), other.at(b)) else {
                return false;
            };
            if !seen.insert((a, b)) {
                continue;
            }
            match (x, y) {
                (Step::Do(s, a), Step::Do(t, b)) if s == t => work.push((*a, *b)),
                (Step::Test(s, a, c), Step::Test(t, b, d)) if s == t => {
                    work.extend([(*a, *b), (*c, *d)]);
                }
                (Step::Test(s, a, c), Step::Test(t, b, d))
                    if negate(s) == *t || *s == negate(t) =>
                {
                    work.extend([(*a, *d), (*c, *b)]);
                }
                (Step::Pick(s, a), Step::Pick(t, b))
                    if s == t && a.iter().map(|c| &c.0).eq(b.iter().map(|c| &c.0)) =>
                {
                    work.extend(a.iter().zip(b).map(|(a, b)| (a.1, b.1)));
                }
                (Step::End(s), Step::End(t)) if s == t => {}
                _ => return false,
            }
        }
        true
    }
}

/// Read loops and labelled blocks back from emitted text, with jumps resolved
/// the way the compiler would. The proof then covers the text itself, not
/// only the tree it was printed from.
#[derive(Default)]
struct Text {
    count: usize,
    /// Open loops and blocks from the outside in.
    open: Vec<(Option<String>, Label, bool)>,
    /// The label that stands for leaving the original loop.
    exit: Option<String>,
}

impl Text {
    fn read(&mut self, nodes: Vec<Node>) -> Option<Vec<Node>> {
        nodes.into_iter().map(|node| self.node(node)).collect()
    }

    fn node(&mut self, node: Node) -> Option<Node> {
        Some(match switch(node).unwrap_or_else(|node| node) {
            Switch(head, cases) => Switch(
                head,
                cases
                    .into_iter()
                    .map(|(test, body)| Some((test, self.read(body)?)))
                    .collect::<Option<_>>()?,
            ),
            Line(s) if s.starts_with("break") || s.starts_with("continue") => self.jump(&s)?,
            If {
                condition,
                inverted,
                yes,
                no,
            } => If {
                condition,
                inverted,
                yes: self.read(yes)?,
                no: self.read(no)?,
            },
            Opaque(mut parts, close) => {
                let (name, kind) = match parts[0].0.strip_prefix('\'') {
                    Some(head) => {
                        let (name, kind) = head.split_once(": ")?;
                        (Some(name.to_owned()), kind.to_owned())
                    }
                    None => (None, parts[0].0.clone()),
                };
                let test = kind
                    .strip_prefix("while ")
                    .and_then(|s| s.strip_suffix(" {"));
                let looped = kind == "loop {" || test.is_some();
                if parts.len() != 1 || close != "}" || !(looped || kind == "{") {
                    return Some(Opaque(parts, close));
                }
                self.count += 1;
                let label = self.count;
                self.open.push((name, label, looped));
                let mut body = self.read(parts.pop()?.1)?;
                self.open.pop();
                if let Some(test) = test {
                    let leave = If {
                        condition: test.to_owned(),
                        inverted: true,
                        yes: vec![Break(label)],
                        no: Vec::new(),
                    };
                    body.insert(0, leave);
                }
                if looped {
                    Loop(label, body)
                } else {
                    Block(label, body)
                }
            }
            node => node,
        })
    }

    fn jump(&self, line: &str) -> Option<Node> {
        let (word, rest) = line.strip_suffix(';')?.split_at(line.find([' ', ';'])?);
        let rest = rest.trim_start();
        let label = match rest.strip_prefix('\'') {
            Some(rest) => {
                let (name, value) = rest.split_once(' ').unwrap_or((rest, ""));
                if word == "break" && self.exit.as_deref() == Some(name) {
                    return Some(Exit(value.to_owned()));
                }
                let found = self.open.iter().rev();
                let (_, label, _) = found
                    .into_iter()
                    .find(|(n, ..)| n.as_deref() == Some(name))
                    .filter(|_| value.is_empty())?;
                *label
            }
            None => {
                // The compiler refuses a plain jump across a labelled block.
                let (_, label, looped) = self.open.last()?;
                (*looped && rest.is_empty()).then_some(*label)?
            }
        };
        match word {
            "break" => Some(Break(label)),
            "continue" => Some(Continue(label)),
            _ => None,
        }
    }
}

fn check(graph: &Graph, start: State, nodes: &[Node]) -> bool {
    let mut old = Steps::default();
    for &n in graph.arms.keys() {
        let step = old.add(Step::Go(0));
        old.states.insert(n, step);
    }
    let end = old.add(Step::End("fell off the end".into()));
    for (n, body) in &graph.arms {
        let entry = old.lower(body, end);
        let step = old.states[n];
        old.list[step] = Step::Go(entry);
    }
    let mut new = Steps::default();
    let end = new.add(Step::End("ran past the last statement".into()));
    let entry = new.lower(nodes, end);
    old.same(old.states[&start], &new, entry)
}

/// Rewrite one emitted loop. `head` is what precedes `loop {` on its line,
/// such as the binding of its value. `declared` finds the initial value of
/// a variable. Returns the new text and the name of the variable it no
/// longer needs.
pub(super) fn rebuild(
    text: &str,
    depth: usize,
    declared: impl Fn(&str) -> Option<String>,
) -> Option<(String, String)> {
    let mut lines = text.lines().peekable();
    let nodes = tree(&mut lines, depth)?;
    if lines.peek().is_some() {
        return None;
    }
    let [Opaque(parts, close)] = <[_; 1]>::try_from(nodes).ok()? else {
        return None;
    };
    let [(head, body)] = <[_; 1]>::try_from(parts).ok()?;
    let binding = head.strip_suffix("loop {")?;
    let name = match body.first()? {
        If { condition, .. } => condition.split_once(' ')?.0.to_owned(),
        Opaque(parts, _) => parts[0]
            .0
            .strip_prefix("match ")?
            .strip_suffix(" {")?
            .to_owned(),
        _ => return None,
    };
    let start = number(&declared(&name)?)?;
    let mut reader = Reader {
        name: &name,
        arms: BTreeMap::new(),
        rest: None,
    };
    reader.dispatch(body, 0, None)?;
    if reader.arms.is_empty() {
        return None;
    }
    let read = |reader: &Reader<'_>, own, body: &[Node]| reader.jumps(body.to_vec(), own, true);
    let mut arms = BTreeMap::new();
    for (&n, body) in &reader.arms {
        arms.insert(n, read(&reader, n, body)?);
    }
    if let Some(rest) = &reader.rest {
        // The last arm stands for the one state that has none of its own.
        let mut known = vec![start];
        for body in arms.values() {
            targets(body, &mut known);
        }
        let first = reader.arms.keys().last()? + 1;
        let guess = (known.iter().copied())
            .find(|n| !arms.contains_key(n))
            .unwrap_or(first);
        let body = read(&reader, guess, rest)?;
        targets(&body, &mut known);
        if known.iter().any(|n| *n != guess && !arms.contains_key(n)) {
            return None;
        }
        arms.insert(guess, body);
    }
    prune(&mut arms);
    let mut graph = Graph::new(arms, start)?;
    // The index still lists the calls of an arm that nothing reaches.
    let dead = |n: &State| !graph.order.contains(n);
    if (graph.arms.iter()).any(|(n, body)| dead(n) && links(body)) {
        return None;
    }
    let nodes = Builder::default().write(&graph, start, 0)?;
    let nodes = tidy(nodes, &[]);

    let mut need = Vec::new();
    label(&nodes, None, &mut need);
    let mut names = Names::default();
    let fresh = |base: &str, taken: &BTreeMap<Label, String>| {
        (1..)
            .map(|n| match n {
                1 => base.to_owned(),
                n => format!("{base}_{n}"),
            })
            .find(|n| !text.contains(&format!("'{n}")) && !taken.values().any(|t| t == n))
            .unwrap()
    };
    let mut loops = BTreeSet::new();
    headers(&nodes, &mut loops);
    for l in need {
        let base = if loops.contains(&l) { "again" } else { "step" };
        let name = fresh(base, &names.labels);
        names.labels.insert(l, name);
    }
    let indent = "    ".repeat(depth);
    let mut out = String::new();
    // A plain break could only leave the innermost of the new loops.
    if binding.is_empty() && !exits(&nodes) {
        print(&nodes, depth, &names, &mut out);
    } else {
        let exit = fresh("done", &names.labels);
        writeln!(out, "{indent}{binding}'{exit}: {{").unwrap();
        names.exit = Some(exit);
        print(&nodes, depth + 1, &names, &mut out);
        writeln!(out, "{indent}{close}").unwrap();
    }
    // Cases that run into each other need a labelled block each. A tall stack
    // of those reads worse than the state did.
    let deepest = |text: &str| {
        let depth = |line: &str| (line.len() - line.trim_start().len()) / 4;
        text.lines().map(depth).max()
    };
    if graph.arms.values().any(|body| tables(body)) && deepest(&out) > Some(DEEPEST) {
        return None;
    }
    let mut lines = out.lines().peekable();
    let mut nodes = tree(&mut lines, depth)?;
    let mut text = Text::default();
    if let Some(exit) = names.exit {
        let Some(Opaque(mut parts, _)) = nodes.pop() else {
            return None;
        };
        nodes = parts.pop()?.1;
        text.exit = Some(exit);
    }
    let nodes = text.read(nodes)?;
    // Loops that an arm already had compare the same way.
    let mut arms = Text {
        count: text.count,
        ..Text::default()
    };
    for body in graph.arms.values_mut() {
        *body = arms.read(std::mem::take(body))?;
    }
    check(&graph, start, &nodes).then_some((out, name))
}

/// How deep a loop with jumps in a table may end up.
const DEEPEST: usize = 8;

fn tables(nodes: &[Node]) -> bool {
    nodes.iter().any(|node| match node {
        Switch(..) => true,
        If { yes, no, .. } => tables(yes) || tables(no),
        _ => false,
    })
}

fn headers(nodes: &[Node], out: &mut BTreeSet<Label>) {
    for node in nodes {
        match node {
            Loop(l, body) => {
                out.insert(*l);
                headers(body, out);
            }
            Block(_, body) => headers(body, out),
            If { yes, no, .. } => {
                headers(yes, out);
                headers(no, out);
            }
            Switch(_, cases) => cases.iter().for_each(|(_, body)| headers(body, out)),
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn nest(body: &str) -> Option<String> {
        rebuild(body, 0, |_| Some("0u32".into())).map(|(text, _)| text)
    }

    #[test]
    fn a_table_in_an_arm_keeps_its_jumps() {
        let text = nest(
            "let result = loop {
    match state {
        0u32 => {
            match kind {
                1u32 => {
                    x = 5u32;
                    state = 1u32;
                }
                2u32 => {
                    break 7u32;
                }
                _ => {
                    state = 2u32;
                }
            }
        }
        1u32 | 3u32 => {
            x = next(x)?;
            if x == 0u32 {
                break x;
            }
            state = 3u32;
        }
        _ => {
            break 9u32;
        }
    }
};
",
        )
        .unwrap();
        assert_eq!(
            text,
            "let result = 'done: {
    match kind {
        1u32 => {
            x = 5u32;
            loop {
                x = next(x)?;
                if x == 0u32 {
                    break 'done x;
                }
            }
        }
        2u32 => {
            break 'done 7u32;
        }
        _ => {
            break 'done 9u32;
        }
    }
};
"
        );
    }

    #[test]
    fn a_tall_stack_of_steps_keeps_its_state() {
        // Each case also runs into the next one.
        let chain = |count: u32| {
            let mut text = "let result = loop {\n    match state {\n        0u32 => {\n            match kind {\n".to_owned();
            for n in 1..count {
                let line = format!(
                    "                {n}u32 => {{\n                    state = {n}u32;\n                }}\n"
                );
                text.push_str(&line);
            }
            text.push_str(&format!("                _ => {{\n                    state = {count}u32;\n                }}\n            }}\n        }}\n"));
            for n in 1..count {
                let next = n + 1;
                let line = format!(
                    "        {n}u32 => {{\n            x = step(x, {n}u32)?;\n            state = {next}u32;\n        }}\n"
                );
                text.push_str(&line);
            }
            text.push_str("        _ => {\n            break x;\n        }\n    }\n};\n");
            text
        };
        assert!(nest(&chain(3)).is_some());
        assert!(nest(&chain(12)).is_none());
    }

    #[test]
    fn swapped_cases_are_told_apart() {
        let steps = |one: &str, two: &str| {
            let text = format!(
                "match kind {{\n    1u32 => {{\n        {one}\n    }}\n    _ => {{\n        {two}\n    }}\n}}\n"
            );
            let nodes = tree(&mut text.lines().peekable(), 0).unwrap();
            let nodes = Text::default().read(nodes).unwrap();
            let mut steps = Steps::default();
            let end = steps.add(Step::End("end".into()));
            let entry = steps.lower(&nodes, end);
            (steps, entry)
        };
        let (a, at) = steps("x = 1u32;", "x = 2u32;");
        let (b, bt) = steps("x = 2u32;", "x = 1u32;");
        assert!(a.same(at, &a, at));
        assert!(!a.same(at, &b, bt));
    }

    #[test]
    fn only_a_single_comparison_flips() {
        for (test, opposite) in [
            ("a == b", "a != b"),
            ("(a as i32) < 4", "(a as i32) >= 4"),
            ("!found", "found"),
            ("f32::from_bits(a) < x", "!(f32::from_bits(a) < x)"),
            ("(a != b) & (c == d)", "!((a != b) & (c == d))"),
            ("a | b == c", "!(a | b == c)"),
        ] {
            assert_eq!(negate(test), opposite);
        }
    }

    #[test]
    fn two_counted_loops_nest() {
        let source = "\
loop {
    match state {
        0u32 => {
            (j, state) = (0u32, 1u32);
        }
        1u32 => {
            memory.write(j, 4, i)?;
            j = j.wrapping_add(1);
            if j < 4 {
                continue;
            }
            state = 2u32;
        }
        _ => {
            i = i.wrapping_add(1);
            if i == 8u32 {
                return Ok(());
            }
            state = 0u32;
        }
    }
}
";
        assert_eq!(
            nest(source).unwrap(),
            "\
loop {
    j = 0u32;
    loop {
        memory.write(j, 4, i)?;
        j = j.wrapping_add(1);
        if j >= 4 {
            break;
        }
    }
    i = i.wrapping_add(1);
    if i == 8u32 {
        return Ok(());
    }
}
"
        );
    }

    #[test]
    fn arms_that_meet_become_a_branch() {
        let source = "\
let value = loop {
    if state == 0u32 {
        if a == 1u32 {
            (x, state) = (5u32, 1u32);
            continue;
        }
        (x, state) = (6u32, 1u32);
    } else {
        break x;
    }
};
";
        assert_eq!(
            nest(source).unwrap(),
            "\
let value = 'done: {
    if a == 1u32 {
        x = 5u32;
    } else {
        x = 6u32;
    }
    break 'done x;
};
"
        );
    }

    #[test]
    fn a_loop_with_two_entries_keeps_its_state() {
        let source = "\
loop {
    match state {
        0u32 => {
            if a == 1u32 {
                state = 1u32;
                continue;
            }
            state = 2u32;
        }
        1u32 => {
            f(1);
            state = 2u32;
        }
        _ => {
            f(2);
            state = 1u32;
        }
    }
}
";
        assert_eq!(nest(source), None);
    }

    #[test]
    fn a_state_that_is_not_a_constant_is_left_alone() {
        for text in [
            "loop {\n    if state == 0u32 {\n        state = next;\n    } else {\n        return;\n    }\n}\n",
            "loop {\n    if state == 0u32 {\n        f(state);\n        state = 1u32;\n    } else {\n        return;\n    }\n}\n",
        ] {
            assert_eq!(nest(text), None);
        }
    }

    #[test]
    fn unread_resets_go_and_swaps_stay_together() {
        let source = "\
loop {
    match state {
        0u32 => {
            (a, b, c, state) = (1u32, 2u32, 0u32, 1u32);
        }
        _ => {
            c = f(a);
            if c == 0u32 {
                return Ok(b);
            }
            (a, b, c, state) = (b, a, 0u32, 1u32);
        }
    }
}
";
        assert_eq!(
            nest(source).unwrap(),
            "\
a = 1u32;
b = 2u32;
loop {
    c = f(a);
    if c == 0u32 {
        return Ok(b);
    }
    (a, b) = (b, a);
}
"
        );
    }

    #[test]
    fn an_unreached_arm_with_a_call_keeps_the_loop() {
        let body = |dead: &str| {
            format!(
                "loop {{
    match state {{
        0u32 => {{
            {dead}
            state = 1u32;
            continue;
        }}
        _ => {{
            return 7;
        }}
    }}
}}
"
            )
        };
        let start = |_: &str| Some("1u32".to_owned());
        assert!(rebuild(&body("f();"), 0, start).is_some());
        assert!(rebuild(&body("self::f();"), 0, start).is_none());
    }

    #[test]
    fn a_loop_without_a_value_is_left_by_name() {
        let source = "\
loop {
    match state {
        0u32 => {
            f(i);
            if i == 3u32 {
                break;
            }
            i = g(i);
            if i == 9u32 {
                continue;
            }
            state = 1u32;
        }
        _ => {
            h(i);
            break;
        }
    }
}
";
        let new = nest(source).unwrap();
        assert!(new.starts_with("'done: {\n"), "{new}");
        assert_eq!(new.matches("break 'done;").count(), 2, "{new}");
        // The plain one leaves the inner loop only.
        assert!(new.contains("if i != 9u32 {\n            break;"), "{new}");
    }

    #[test]
    fn the_text_is_read_as_the_compiler_reads_it() {
        let read = |source: &str| {
            let nodes = tree(&mut source.lines().peekable(), 0).unwrap();
            Text::default().read(nodes)
        };
        let inner = |jump: &str| {
            read(&format!(
                "'a: loop {{\n    loop {{\n        {jump}\n    }}\n}}\n"
            ))
        };
        assert_ne!(inner("break;"), inner("break 'a;"));
        assert!(inner("break 'b;").is_none());
        assert!(read("break;\n").is_none());
        assert!(read("loop {\n    'a: {\n        break;\n    }\n}\n").is_none());
    }

    #[test]
    fn the_check_sees_a_dropped_or_swapped_step() {
        let arms = BTreeMap::from([(0, vec![Line("f();".into()), Line("return;".into())])]);
        let graph = Graph::new(arms, 0).unwrap();
        assert!(check(
            &graph,
            0,
            &[Line("f();".into()), Line("return;".into())]
        ));
        assert!(!check(&graph, 0, &[Line("return;".into())]));
        assert!(!check(&graph, 0, &[Line("f();".into())]));
    }
}

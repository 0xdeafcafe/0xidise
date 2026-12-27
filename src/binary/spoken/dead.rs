//! Blocks that no input can enter, because a condition around them already
//! settled the one in front of them. Only names that are never assigned again
//! count, so what was true at the test still holds inside.
use super::code::{Body, Code, Math, Node, Num, Pattern, Place, To};
use std::collections::{BTreeSet, HashMap, HashSet};

/// Values an expression can still have, as inclusive ranges.
type Set = Vec<(i128, i128)>;

const FULL: (i128, i128) = (i128::MIN, i128::MAX);

fn common(a: &Set, b: &Set) -> Set {
    let pairs = a.iter().flat_map(|x| b.iter().map(move |y| (x, y)));
    pairs
        .map(|(x, y)| (x.0.max(y.0), x.1.min(y.1)))
        .filter(|(low, high)| low <= high)
        .collect()
}

fn without(set: &Set) -> Set {
    let mut left = vec![FULL];
    for &(low, high) in set {
        let mut around = Set::new();
        if low > i128::MIN {
            around.push((i128::MIN, low - 1));
        }
        if high < i128::MAX {
            around.push((high + 1, i128::MAX));
        }
        left = common(&left, &around);
    }
    left
}

type Facts = HashMap<String, Set>;

/// Most values listed one by one.
const POINTS: usize = 1024;

/// Each value of a small set.
fn points(set: &Set) -> Option<Vec<i128>> {
    let mut all = Vec::new();
    for &(low, high) in set {
        let count = high.checked_sub(low)?;
        if count >= (POINTS - all.len()) as i128 {
            return None;
        }
        all.extend(low..=high);
    }
    Some(all)
}

fn listed(mut values: Vec<i128>) -> Set {
    values.sort_unstable();
    values.dedup();
    values.into_iter().map(|n| (n, n)).collect()
}

/// Largest value a word of this type holds, or what every type holds if the
/// text does not say.
fn top(base: &Node, by: &Node) -> i128 {
    let of = |num: Num| (num != Num::Weak && !num.signed()).then(|| num.wrap(-1));
    let known = match (by, base) {
        (Node::Number(num, _), _) if of(*num).is_some() => of(*num),
        (_, Node::Cast(_, To::Num(num))) => of(*num),
        (_, Node::Method(base, _, _, given)) => match &given[..] {
            [by] => return top(base, by),
            _ => None,
        },
        _ => None,
    };
    known.unwrap_or(127)
}

struct Finder<'a> {
    /// Memory that never changes.
    constant: &'a dyn Fn(u32) -> Option<u8>,
    /// Names that change after they were set.
    assigned: HashSet<usize>,
    /// Names that are another name plus a number.
    moved: HashMap<usize, (String, i128, i128)>,
    dead: BTreeSet<usize>,
}

pub fn blocks(code: &Code, constant: &dyn Fn(u32) -> Option<u8>) -> BTreeSet<usize> {
    let mut finder = Finder {
        constant,
        assigned: HashSet::new(),
        moved: HashMap::new(),
        dead: BTreeSet::new(),
    };
    finder.assignments(&code.body);
    finder.body(&code.body, &mut Facts::new());
    finder.dead
}

fn each<'n>(node: &'n Node, nodes: &mut Vec<&'n Node>, bodies: &mut Vec<&'n Body>) {
    match node {
        Node::Let(_, value, other) => {
            nodes.extend(value.as_deref());
            bodies.extend(other);
        }
        Node::Test(_, v)
        | Node::Assign(_, v)
        | Node::Update(_, _, v)
        | Node::Not(v)
        | Node::Negate(v)
        | Node::Cast(v, _)
        | Node::Repeat(v, _)
        | Node::Field(v, _)
        | Node::Try(v) => nodes.push(v),
        Node::Math(_, a, b)
        | Node::Both(a, b)
        | Node::Either(a, b)
        | Node::Range(a, b, _)
        | Node::Item(a, b) => nodes.extend([&**a, b]),
        Node::If(test, yes, no) => {
            nodes.push(test);
            bodies.push(yes);
            nodes.extend(no.as_deref());
        }
        Node::Match(v, arms) => {
            nodes.push(v);
            for (_, guard, body) in arms {
                nodes.extend(guard);
                bodies.push(body);
            }
        }
        Node::Loop(_, body) | Node::Block(_, body) => bodies.push(body),
        Node::While(_, v, body) | Node::For(_, _, v, body) => {
            nodes.push(v);
            bodies.push(body);
        }
        Node::Break(_, v) | Node::Return(v) => nodes.extend(v.as_deref()),
        Node::List(items)
        | Node::Linked(_, items)
        | Node::Runtime(_, items)
        | Node::Static(_, _, items)
        | Node::Invoke(_, items) => nodes.extend(items),
        Node::New(_, fields) | Node::Known(_, fields) => nodes.extend(fields.iter().map(|f| &f.1)),
        Node::Method(v, _, _, items) => {
            nodes.push(v);
            nodes.extend(items);
        }
        Node::Closure(c) => nodes.push(&c.body),
        Node::Number(..)
        | Node::Bool(_)
        | Node::Text
        | Node::Slot(_)
        | Node::Constant(_)
        | Node::Continue(_)
        | Node::Maker(_) => {}
    }
}

/// Whether nothing after the body runs.
fn leaves(body: &Body) -> bool {
    matches!(
        body.steps.last(),
        Some(Node::Return(_) | Node::Break(..) | Node::Continue(_))
    )
}

impl Finder<'_> {
    fn assignments(&mut self, body: &Body) {
        let mut bodies = vec![body];
        while let Some(body) = bodies.pop() {
            let mut nodes: Vec<_> = body.steps.iter().collect();
            while let Some(node) = nodes.pop() {
                if let Node::Assign(place, _) | Node::Update(_, place, _) = node {
                    self.place(place);
                }
                // Set later, perhaps on several paths.
                if let Node::Let(pattern, None, _) = node {
                    self.pattern(pattern);
                }
                each(node, &mut nodes, &mut bodies);
            }
        }
    }

    fn place(&mut self, place: &Place) {
        match place {
            Place::Slot(n) => {
                self.assigned.insert(*n);
            }
            Place::Item(base, _) | Place::Field(base, _) => self.place(base),
            Place::List(items) => items.iter().for_each(|p| self.place(p)),
            Place::Wild => {}
        }
    }

    fn pattern(&mut self, pattern: &Pattern) {
        match pattern {
            Pattern::Slot(n) => {
                self.assigned.insert(*n);
            }
            Pattern::List(items) => items.iter().for_each(|p| self.pattern(p)),
            _ => {}
        }
    }

    /// A name for an expression that always gives the same value.
    fn key(&self, node: &Node) -> Option<String> {
        Some(match node {
            Node::Number(_, n) => n.to_string(),
            Node::Slot(n) if !self.assigned.contains(n) => format!("s{n}"),
            Node::Cast(v, To::Num(num)) => format!("{}:{num:?}", self.key(v)?),
            Node::Not(v) => format!("!({})", self.key(v)?),
            Node::Math(op, a, b) => format!("({} {op:?} {})", self.key(a)?, self.key(b)?),
            _ => return None,
        })
    }

    fn values(&self, node: &Node, facts: &Facts) -> Set {
        let own = match node {
            Node::Number(_, n) => vec![(*n, *n)],
            Node::Bool(b) => vec![(i128::from(*b), i128::from(*b))],
            Node::Cast(v, To::Num(num)) => {
                let set = self.values(v, facts);
                let fits =
                    |&(low, high): &(i128, i128)| num.wrap(low) == low && num.wrap(high) == high;
                if num.bits() < 127 && set.iter().all(fits) {
                    set
                } else if num.bits() < 127 && num.wrap(-1) > 0 {
                    vec![(0, num.wrap(-1))]
                } else {
                    vec![FULL]
                }
            }
            Node::Math(Math::And, a, b) => {
                let mask = [a, b].into_iter().find_map(|v| match **v {
                    Node::Number(_, n) if n >= 0 => Some(n),
                    _ => None,
                });
                vec![mask.map_or(FULL, |n| (0, n))]
            }
            Node::Try(v) => self.values(v, facts),
            Node::Method(base, name, _, given) => {
                self.method(base, name, given, facts).unwrap_or(vec![FULL])
            }
            _ => vec![FULL],
        };
        match self.key(node).and_then(|k| facts.get(&k)) {
            Some(known) => common(&own, known),
            None => own,
        }
    }

    /// Address arithmetic, and reads of a constant table.
    fn method(&self, base: &Node, name: &str, given: &[Node], facts: &Facts) -> Option<Set> {
        if let ("read", [at, Node::Number(_, bytes)]) = (name, given) {
            let read = |at: i128| {
                let at = u32::try_from(at).ok()?;
                (0..u32::try_from(*bytes).ok()?).try_fold(0, |value, n| {
                    let byte = (self.constant)(at.checked_add(n)?)?;
                    Some(value | i128::from(byte) << (8 * n))
                })
            };
            let values: Option<_> = points(&self.values(at, facts))?
                .into_iter()
                .map(read)
                .collect();
            return Some(listed(values?));
        }
        let run = match name {
            "wrapping_add" => i128::checked_add,
            "wrapping_sub" => i128::checked_sub,
            "wrapping_mul" => i128::checked_mul,
            _ => return None,
        };
        let [other] = given else { return None };
        let a = points(&self.values(base, facts))?;
        let [b] = points(&self.values(other, facts))?[..] else {
            return None;
        };
        // Words that wrap around are left alone.
        let top = top(base, other);
        let word = |a| run(a, b).filter(|n| (0..=top).contains(n));
        let values: Option<_> = a.into_iter().map(word).collect();
        Some(listed(values?))
    }

    /// Note that `node` is one of `set`. False if it cannot be.
    fn limit(&self, node: &Node, set: &Set, facts: &mut Facts) -> bool {
        let left = common(&self.values(node, facts), set);
        let possible = !left.is_empty();
        // What bounds an offset bounds the pointer it was taken from.
        if let Node::Slot(n) = node
            && let Some((base, by, top)) = self.moved.get(n)
            && let Some(all) = points(&common(
                &left,
                &vec![(0, if *top > 127 { *top } else { i128::MAX })],
            ))
        {
            let back = all.into_iter().map(|v| v - by);
            // Only a known width says where a word wraps around.
            let back: Vec<_> = if *top > 127 {
                back.map(|v| v.rem_euclid(top + 1)).collect()
            } else {
                back.collect()
            };
            if back.iter().all(|v| (0..=*top).contains(v)) {
                let back = listed(back);
                let known = facts
                    .get(base)
                    .map_or(back.clone(), |old| common(old, &back));
                facts.insert(base.clone(), known);
            }
        }
        if let Some(key) = self.key(node) {
            facts.insert(key, left);
        }
        possible
    }

    /// Note that a condition came out as `want`. False if it cannot.
    fn assume(&self, test: &Node, want: bool, facts: &mut Facts) -> bool {
        match test {
            Node::Bool(b) => *b == want,
            Node::Not(v) => self.assume(v, !want, facts),
            Node::Both(a, b) if want => self.assume(a, true, facts) && self.assume(b, true, facts),
            Node::Either(a, b) if !want => {
                self.assume(a, false, facts) && self.assume(b, false, facts)
            }
            Node::Both(a, b) | Node::Either(a, b) => {
                let one = |v: &Node| self.assume(v, want, &mut facts.clone());
                one(a) || one(b)
            }
            Node::Math(op, a, b) => {
                use Math::{Eq, Ge, Gt, Le, Lt, Ne};
                let op = match (op, want) {
                    (Eq, false) | (Ne, true) => Ne,
                    (Eq, true) | (Ne, false) => Eq,
                    (Lt, true) | (Ge, false) => Lt,
                    (Le, true) | (Gt, false) => Le,
                    (Gt, true) | (Le, false) => Gt,
                    (Ge, true) | (Lt, false) => Ge,
                    _ => return true,
                };
                let (x, y) = (self.values(a, facts), self.values(b, facts));
                let against = |op, other: &Set| {
                    let low = other.iter().map(|r| r.0).min().unwrap_or(i128::MIN);
                    let high = other.iter().map(|r| r.1).max().unwrap_or(i128::MAX);
                    match op {
                        Eq => other.clone(),
                        Ne if low == high => without(other),
                        Lt => vec![(i128::MIN, high.saturating_sub(1))],
                        Le => vec![(i128::MIN, high)],
                        Gt => vec![(low.saturating_add(1), i128::MAX)],
                        Ge => vec![(low, i128::MAX)],
                        _ => vec![FULL],
                    }
                };
                let back = match op {
                    Lt => Gt,
                    Le => Ge,
                    Gt => Lt,
                    Ge => Le,
                    op => op,
                };
                self.limit(a, &against(op, &y), facts) && self.limit(b, &against(back, &x), facts)
            }
            // A boolean by name.
            Node::Slot(_) => {
                let n = i128::from(want);
                self.limit(test, &vec![(n, n)], facts)
            }
            _ => true,
        }
    }

    fn kill(&mut self, body: &Body) {
        let mut bodies = vec![body];
        while let Some(body) = bodies.pop() {
            self.dead.insert(body.id);
            let mut nodes: Vec<_> = body.steps.iter().collect();
            while let Some(node) = nodes.pop() {
                each(node, &mut nodes, &mut bodies);
            }
        }
    }

    fn kill_node(&mut self, node: &Node) {
        let (mut nodes, mut bodies) = (vec![node], Vec::new());
        while let Some(node) = nodes.pop() {
            each(node, &mut nodes, &mut bodies);
        }
        for body in bodies {
            self.kill(body);
        }
    }

    fn body(&mut self, body: &Body, facts: &mut Facts) {
        for step in &body.steps {
            self.node(step, facts);
        }
    }

    fn node(&mut self, node: &Node, facts: &mut Facts) {
        match node {
            Node::Let(Pattern::Slot(n), Some(value), _) => {
                if !self.assigned.contains(n)
                    && let Node::Method(from, name, _, given) = &**value
                    && let [other @ Node::Number(_, by)] = &given[..]
                    && let Some(base) = self.key(from)
                {
                    let (by, top) = (*by, top(from, other));
                    match name.as_str() {
                        "wrapping_add" => drop(self.moved.insert(*n, (base, by, top))),
                        "wrapping_sub" => drop(self.moved.insert(*n, (base, -by, top))),
                        _ => {}
                    }
                }
                self.node(value, facts);
                let set = self.values(value, facts);
                if !self.assigned.contains(n) && set != [FULL] {
                    facts.insert(format!("s{n}"), set);
                }
            }
            Node::If(test, yes, no) => {
                self.node(test, &mut facts.clone());
                let mut inside = facts.clone();
                let entered = self.assume(test, true, &mut inside);
                if entered {
                    self.body(yes, &mut inside);
                } else {
                    self.kill(yes);
                }
                let mut after = facts.clone();
                let skipped = self.assume(test, false, &mut after);
                if let Some(no) = no {
                    if skipped {
                        self.node(no, &mut after.clone());
                    } else {
                        self.kill_node(no);
                    }
                }
                // Only the other way goes on.
                if leaves(yes) && skipped {
                    *facts = after;
                }
            }
            Node::Match(value, arms) => {
                self.node(value, &mut facts.clone());
                let mut left = vec![FULL];
                for (pattern, guard, body) in arms {
                    let set = pattern_set(pattern);
                    let mut inside = facts.clone();
                    let here = common(&left, set.as_ref().unwrap_or(&vec![FULL]));
                    let entered = self.limit(value, &here, &mut inside)
                        && guard
                            .as_ref()
                            .is_none_or(|g| self.assume(g, true, &mut inside));
                    if entered {
                        self.body(body, &mut inside);
                    } else {
                        self.kill(body);
                    }
                    if guard.is_none()
                        && let Some(set) = set
                    {
                        left = common(&left, &without(&set));
                    }
                }
            }
            _ => {
                let (mut nodes, mut bodies) = (Vec::new(), Vec::new());
                each(node, &mut nodes, &mut bodies);
                for node in nodes {
                    self.node(node, &mut facts.clone());
                }
                for body in bodies {
                    self.body(body, &mut facts.clone());
                }
            }
        }
    }
}

/// Numbers a pattern accepts. None if it is about something else.
fn pattern_set(p: &Pattern) -> Option<Set> {
    match p {
        Pattern::Wild | Pattern::Slot(_) => Some(vec![FULL]),
        Pattern::Range(a, b) => Some(vec![(*a, *b)]),
        Pattern::Literal(node) => match **node {
            Node::Number(_, n) => Some(vec![(n, n)]),
            Node::Bool(b) => Some(vec![(b.into(), b.into())]),
            _ => None,
        },
        Pattern::Or(all) => {
            let sets: Option<Vec<_>> = all.iter().map(pattern_set).collect();
            Some(sets?.concat())
        }
        _ => None,
    }
}

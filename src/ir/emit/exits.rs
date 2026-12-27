//! Leave early where a value or a loop allows it. A value chosen by nested
//! branches becomes a labelled block that breaks out with each answer. Code
//! that only ever leaves the function moves out of the loop it is written in.
//! Guards in a row that do the same become one.
//!
//! As in [flat](super::flat), whole lines move and no name changes its meaning.
use super::flat::{bound, finish, flat_text, height, inside, left, print, size, test, uses};
use super::nest::{Node, contained, tree};
use Node::{If, Line, Opaque};

/// Values handed out of a loop. More would only move the clutter.
const HANDED: usize = 6;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Exits {
    /// Values that became labelled blocks.
    pub ladders: usize,
    /// Loops that the rest of the function moved out of.
    pub loops: usize,
    /// Nested branches that got a block of their own to leave.
    pub apart: usize,
    /// Guards joined with the one before.
    pub joined: usize,
}

pub(super) fn apply(source: &str) -> Option<(String, Exits)> {
    let mut count = Exits::default();
    let mut text = source.to_owned();
    // Moving code out of one loop can put it at the end of another.
    for _ in 0..16 {
        let before = count;
        let mut nodes = unchained(tree(&mut text.lines().peekable(), 0)?);
        let Some(Opaque(parts, _)) = nodes.last_mut() else {
            return None;
        };
        let [(_, body)] = parts.as_mut_slice() else {
            return None;
        };
        *body = block(std::mem::take(body), &mut count);
        if count == before {
            break;
        }
        let mut new = String::with_capacity(text.len());
        print(&nodes, 0, &mut new);
        if !text.ends_with('\n') {
            new.pop();
        }
        text = flat_text(&new)?;
    }
    (count != Exits::default()).then_some((text, count))
}

/// Read `if a {} else if b {} else {}` as the nested branches it stands for.
/// Printing writes the chain again.
fn unchained(nodes: Vec<Node>) -> Vec<Node> {
    let one = |node| match node {
        If {
            condition,
            inverted,
            yes,
            no,
        } => If {
            condition,
            inverted,
            yes: unchained(yes),
            no: unchained(no),
        },
        Opaque(parts, close) => {
            let mut parts: Vec<_> = (parts.into_iter())
                .map(|(head, body)| (head, unchained(body)))
                .collect();
            let test = |head: &str, lead: &str| {
                let test = head.strip_prefix(lead)?.strip_suffix(" {")?;
                Some(test.to_owned())
            };
            let chain = close == "}"
                && parts.len() > 2
                && test(&parts[0].0, "if ").is_some()
                && parts[1..].iter().enumerate().all(|(n, (head, _))| {
                    test(head, "} else if ").is_some() || n + 2 == parts.len() && head == "} else {"
                });
            if !chain {
                return Opaque(parts, close);
            }
            let mut no = Vec::new();
            if parts.last().is_some_and(|p| p.0 == "} else {") {
                no = parts.pop().unwrap().1;
            }
            while let Some((head, yes)) = parts.pop() {
                let lead = if parts.is_empty() {
                    "if "
                } else {
                    "} else if "
                };
                no = vec![If {
                    condition: test(&head, lead).unwrap(),
                    inverted: false,
                    yes,
                    no,
                }];
            }
            no.pop().unwrap()
        }
        node => node,
    };
    nodes.into_iter().map(one).collect()
}

/// Rewrite one block.
fn block(nodes: Vec<Node>, count: &mut Exits) -> Vec<Node> {
    let mut out: Vec<Node> = Vec::with_capacity(nodes.len());
    let total = nodes.len();
    for (n, node) in nodes.into_iter().enumerate() {
        match node {
            If {
                condition,
                inverted,
                yes,
                no,
            } => {
                let node = If {
                    condition,
                    inverted,
                    yes: block(yes, count),
                    no: block(no, count),
                };
                match join(out.last(), &node) {
                    Some(both) => {
                        count.joined += 1;
                        *out.last_mut().unwrap() = both;
                    }
                    None => match apart(&node).filter(|_| n + 1 < total) {
                        Some(node) => {
                            count.apart += 1;
                            out.push(node);
                        }
                        None => out.push(node),
                    },
                }
            }
            Opaque(parts, close) => {
                if let Some(node) = ladder(&parts, &close) {
                    count.ladders += 1;
                    out.push(node);
                    continue;
                }
                if n + 1 == total
                    && close == "}"
                    && let [(head, body)] = parts.as_slice()
                    && head == "loop {"
                    && let Some((node, rest)) = leave(body)
                {
                    count.loops += 1;
                    out.push(node);
                    out.extend(rest);
                    continue;
                }
                let matched = parts[0].0.contains("match ");
                let inner = parts.into_iter().map(|(head, body)| {
                    // The arms of a match are blocks of their own.
                    let body = if matched {
                        let arm = |node| match node {
                            Opaque(arms, close) => {
                                let arms = arms.into_iter();
                                let arms = arms.map(|(h, b)| (h, block(b, count)));
                                Opaque(arms.collect(), close)
                            }
                            node => node,
                        };
                        body.into_iter().map(arm).collect()
                    } else {
                        block(body, count)
                    };
                    (head, body)
                });
                out.push(Opaque(inner.collect(), close));
            }
            node => {
                // A test that changes nothing, before the same way out.
                while let Line(s) = &node
                    && let Some(If {
                        condition, yes, no, ..
                    }) = out.last()
                    && no.is_empty()
                    && left(yes)
                    && matches!(yes.as_slice(), [Line(other)] if other == s)
                    && !["?", "::", "let "].iter().any(|s| condition.contains(s))
                {
                    count.joined += 1;
                    out.pop();
                }
                out.push(node);
            }
        }
    }
    out
}

/// Two guards that leave the same way, as one.
fn join(before: Option<&Node>, node: &Node) -> Option<Node> {
    let guard = |node: &'_ Node| -> Option<(String, Vec<Node>)> {
        let If {
            condition,
            inverted,
            yes,
            no,
        } = node
        else {
            return None;
        };
        let short = yes.len() == 1 && no.is_empty() && left(yes);
        (short && !condition.starts_with("let ")).then(|| (test(condition, *inverted), yes.clone()))
    };
    let ((first, a), (second, b)) = (guard(before?)?, guard(node)?);
    // `a && b || c` needs no parentheses, but nobody should have to know.
    let side = |s: String| {
        if s.contains(" && ") {
            format!("({s})")
        } else {
            s
        }
    };
    if a != b || first.len() + second.len() > 90 {
        return None;
    }
    Some(If {
        condition: format!("{} || {}", side(first), side(second)),
        inverted: false,
        yes: a,
        no: Vec::new(),
    })
}

/// The first name bound by a pattern.
fn first_name(names: &str) -> &str {
    let names = names.trim_start_matches(['(', '[']);
    let names = names.strip_prefix("mut ").unwrap_or(names);
    let end = names.find(|c: char| !c.is_alphanumeric() && c != '_');
    &names[..end.unwrap_or(names.len())]
}

/// Whether a label is already written somewhere in these nodes.
fn labelled(nodes: &[Node], label: &str) -> bool {
    let found = |s: &str| {
        let mut rest = s.match_indices(label);
        rest.any(|(at, _)| {
            !s[at + label.len()..].starts_with(|c: char| c.is_alphanumeric() || c == '_')
        })
    };
    nodes.iter().any(|node| match node {
        Line(s) => found(s),
        If { yes, no, .. } => labelled(yes, label) || labelled(no, label),
        Opaque(parts, _) => {
            let mut parts = parts.iter();
            parts.any(|(head, body)| found(head) || labelled(body, label))
        }
        _ => true,
    })
}

/// Nested branches that more lines follow, as a block that each arm leaves.
fn apart(node: &Node) -> Option<Node> {
    let before = height(std::slice::from_ref(node));
    if before < 3 || !contained(node, false) {
        return None;
    }
    let label = unused(std::slice::from_ref(node), "arms");
    let body = inside(vec![node.clone()], &label);
    (height(&body) + 1 < before).then(|| Opaque(vec![(format!("{label}: {{"), body)], "}".into()))
}

/// `let x = if a { v } else { ...; if b { .. } else { .. } };`
fn ladder(parts: &[(String, Vec<Node>)], close: &str) -> Option<Node> {
    let (head, first) = parts.first()?;
    if close != "};" {
        return None;
    }
    // `let x = { ...; if a { v } else { .. } };`
    if let Some(names) = (head.strip_prefix("let ")).and_then(|h| h.strip_suffix(" = {")) {
        let (whole, before) = first.split_last()?;
        let safe = before.iter().all(|n| contained(n, false));
        return safe.then(|| opened_value(names, before, whole))?;
    }
    if parts.last()?.0 != "} else {" {
        return None;
    }
    let (names, condition) = head
        .strip_prefix("let ")?
        .strip_suffix(" {")?
        .split_once(" = if ")?;
    // Back to nested branches, whatever the chain looked like.
    let mut rest = parts.last()?.1.clone();
    for (head, body) in parts[1..parts.len() - 1].iter().rev() {
        let condition = head.strip_prefix("} else if ")?.strip_suffix(" {")?;
        rest = vec![If {
            condition: condition.to_owned(),
            inverted: false,
            yes: body.clone(),
            no: rest,
        }];
    }
    let whole = If {
        condition: condition.to_owned(),
        inverted: false,
        yes: parts[0].1.clone(),
        no: rest,
    };
    opened_value(names, &[], &whole)
}

/// A label that nothing in these nodes uses yet.
fn unused(nodes: &[Node], stem: &str) -> String {
    let mut label = format!("'{stem}");
    let mut number = 2;
    while labelled(nodes, &label) {
        label = format!("'{stem}_{number}");
        number += 1;
    }
    label
}

/// Bind `names` to a labelled block: the lines `first`, then `whole` in steps.
fn opened_value(names: &str, first: &[Node], whole: &Node) -> Option<Node> {
    let If { condition, .. } = whole else {
        return None;
    };
    let before = height(std::slice::from_ref(whole));
    // An unlabelled jump may not cross a labelled block.
    if before < 2 || condition.starts_with("let ") || !contained(whole, false) {
        return None;
    }
    let mut body = first.to_vec();
    body.push(whole.clone());
    let label = unused(&body, "value");
    body.pop();
    steps(whole.clone(), &label, &mut body)?;
    // The block itself costs one level, unless it was there already.
    let before = before.max(height(first)) + usize::from(!first.is_empty());
    if height(&body) >= before {
        return None;
    }
    Some(Opaque(
        vec![(format!("let {names} = {label}: {{"), body)],
        "};".into(),
    ))
}

fn steps(node: Node, label: &str, out: &mut Vec<Node>) -> Option<()> {
    let If {
        condition,
        inverted,
        yes,
        no,
    } = node
    else {
        return None;
    };
    if no.is_empty() || condition.starts_with("let ") {
        return None;
    }
    // The shorter arm answers first.
    let weight = |nodes: &[Node]| (height(nodes), size(nodes));
    let first = weight(&yes) <= weight(&no);
    let (guard, mut other) = if first { (yes, no) } else { (no, yes) };
    let mut guard = opened(guard, label);
    finish(&mut guard, &|v| format!("break {label} {v};"))?;
    out.push(If {
        condition,
        inverted: inverted != !first,
        yes: guard,
        no: Vec::new(),
    });
    match other.pop()? {
        node @ If { .. } if !left(std::slice::from_ref(&node)) => {
            out.extend(other);
            steps(node, label, out)
        }
        node => {
            other.push(node);
            // It has to end in a value or leave some other way.
            let plain = left(&other) || matches!(other.last(), Some(Line(s)) if !s.ends_with(';'));
            out.extend(other);
            plain.then_some(())
        }
    }
}

/// An arm that ends in branches of its own, with those answered in steps too.
fn opened(nodes: Vec<Node>, label: &str) -> Vec<Node> {
    let branches = matches!(nodes.last(), Some(If { .. })) && !left(&nodes);
    if !branches {
        return nodes;
    }
    let mut out = nodes.clone();
    let Some(last) = out.pop() else { return nodes };
    match steps(last, label, &mut out) {
        Some(()) => out,
        None => nodes,
    }
}

/// Whether every path through these nodes returns from the function, without
/// a jump to a loop around them.
fn returns(nodes: &[Node]) -> bool {
    let ends = match nodes.last() {
        Some(Line(s)) => s.starts_with("return ") || s == "return;",
        Some(If { yes, no, .. }) => returns(yes) && returns(no),
        // Without a jump out, only a return ends an endless loop.
        Some(Opaque(parts, close)) => {
            close == "}" && parts[0].0 == "loop {" && !broken(&parts[0].1)
        }
        _ => false,
    };
    ends && nodes
        .iter()
        .all(|node| contained(node, false) && !names_label(node))
}

/// Whether a loop with this body can end.
fn broken(nodes: &[Node]) -> bool {
    nodes.iter().any(|node| match node {
        Line(s) => s.starts_with("break"),
        If { yes, no, .. } => broken(yes) || broken(no),
        Opaque(parts, _) => {
            let head = &parts[0].0;
            let looped =
                head.ends_with("loop {") || head.contains("while ") || head.starts_with("for ");
            parts.iter().any(|(_, body)| {
                if looped {
                    names_labels(body)
                } else {
                    broken(body)
                }
            })
        }
        _ => true,
    })
}

fn names_labels(nodes: &[Node]) -> bool {
    nodes.iter().any(names_label)
}

/// Whether something in this node jumps to a label.
fn names_label(node: &Node) -> bool {
    match node {
        Line(s) => s.starts_with("break '") || s.starts_with("continue '"),
        If { yes, no, .. } => names_labels(yes) || names_labels(no),
        Opaque(parts, _) => parts.iter().any(|(_, body)| names_labels(body)),
        _ => true,
    }
}

/// Take the part that returns from the function out of an endless loop.
fn leave(body: &[Node]) -> Option<(Node, Vec<Node>)> {
    if broken(body) {
        return None;
    }
    let mut best = None;
    let mut path = Vec::new();
    find(body, &mut path, &mut best);
    let (weight, path) = best?;
    if weight < 3 {
        return None;
    }
    let mut body = body.to_vec();
    let mut seen = Vec::new();
    let rest = cut(&mut body, &path, &mut seen)?;
    // Everything bound on the way that the moved lines still read.
    let mut handed: Vec<(String, bool)> = Vec::new();
    for (name, mutable) in seen {
        if uses(&rest, &name) {
            handed.retain(|(n, _)| *n != name);
            handed.push((name, mutable));
        }
    }
    if handed.len() > HANDED {
        return None;
    }
    let names: Vec<_> = handed.iter().map(|(n, _)| n.as_str()).collect();
    let pattern: Vec<_> = handed
        .iter()
        .map(|(n, m)| if *m { format!("mut {n}") } else { n.clone() })
        .collect();
    let (head, value, close) = match names.as_slice() {
        [] => ("loop {".to_owned(), "break;".to_owned(), "}"),
        [name] => (
            format!("let {} = loop {{", pattern[0]),
            format!("break {name};"),
            "};",
        ),
        _ => (
            format!("let ({}) = loop {{", pattern.join(", ")),
            format!("break ({});", names.join(", ")),
            "};",
        ),
    };
    place(&mut body, &path, Line(value))?;
    Some((Opaque(vec![(head, body)], close.into()), rest))
}

/// A way down: the node to enter and which arm of it.
type Step = (usize, bool);
/// The arms to enter, and the first node to take there.
type Path = (Vec<Step>, usize);

/// Find the largest tail of a block that returns.
fn find(nodes: &[Node], steps: &mut Vec<Step>, best: &mut Option<(usize, Path)>) {
    if returns(&nodes[nodes.len().saturating_sub(1)..]) {
        let mut from = nodes.len() - 1;
        while from > 0 && !names_label(&nodes[from - 1]) && contained(&nodes[from - 1], false) {
            from -= 1;
        }
        // The loop has to keep something to go round for.
        let weight = size(&nodes[from..]);
        if (from > 0 || !steps.is_empty()) && best.as_ref().is_none_or(|b| b.0 < weight) {
            *best = Some((weight, (steps.clone(), from)));
        }
    }
    for (n, node) in nodes.iter().enumerate() {
        if let If { yes, no, .. } = node {
            for (first, arm) in [(true, yes), (false, no)] {
                if !arm.is_empty() {
                    steps.push((n, first));
                    find(arm, steps, best);
                    steps.pop();
                }
            }
        }
    }
}

fn arm<'a>(
    mut nodes: &'a mut Vec<Node>,
    steps: &[Step],
    seen: &mut Vec<(String, bool)>,
) -> Option<&'a mut Vec<Node>> {
    for &(n, first) in steps {
        names(&nodes[..n], seen);
        let If { yes, no, .. } = nodes.get_mut(n)? else {
            return None;
        };
        nodes = if first { yes } else { no };
    }
    Some(nodes)
}

fn names(nodes: &[Node], seen: &mut Vec<(String, bool)>) {
    for node in nodes {
        let text = match node {
            Line(s) => s,
            Opaque(parts, _) => &parts[0].0,
            _ => continue,
        };
        for name in bound(std::slice::from_ref(node)) {
            let pattern = text.split(" = ").next().unwrap_or(text);
            let mutable = pattern
                .match_indices("mut ")
                .any(|(at, _)| first_name(&pattern[at..]) == name);
            seen.push((name.to_owned(), mutable));
        }
    }
}

fn cut(body: &mut Vec<Node>, path: &Path, seen: &mut Vec<(String, bool)>) -> Option<Vec<Node>> {
    let nodes = arm(body, &path.0, seen)?;
    names(&nodes[..path.1], seen);
    Some(nodes.split_off(path.1))
}

fn place(body: &mut Vec<Node>, path: &Path, node: Node) -> Option<()> {
    arm(body, &path.0, &mut Vec::new())?.push(node);
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lowered(body: &str) -> String {
        let body: String = body.lines().map(|l| format!("    {l}\n")).collect();
        let text = format!("pub fn f(a: u32) -> u32 {{\n{body}}}\n");
        let new = apply(&text).map_or(text, |(new, _)| new);
        let lines: Vec<_> = new.lines().collect();
        let inner = lines[1..lines.len() - 1].iter();
        inner.map(|l| format!("{}\n", &l[4..])).collect()
    }

    #[test]
    fn a_value_chosen_in_steps_breaks_out_with_each_answer() {
        assert_eq!(
            lowered(
                "\
let b = if a == 0u32 {
    1u32
} else {
    let c = g(a);
    if c == 0u32 {
        2u32
    } else {
        let d = g(c);
        if d == 0u32 {
            2u32
        } else {
            d
        }
    }
};
h(b);
h(b)"
            ),
            "\
let b = 'value: {
    if a == 0u32 {
        break 'value 1u32;
    }
    let c = g(a);
    if c == 0u32 {
        break 'value 2u32;
    }
    let d = g(c);
    if d == 0u32 {
        break 'value 2u32;
    }
    d
};
h(b);
h(b)
"
        );
    }

    #[test]
    fn an_arm_with_steps_of_its_own_is_opened_too() {
        let text = lowered(
            "\
let b = if a == 7u32 {
    let c = g(a);
    if c == 0u32 {
        1u32
    } else {
        let d = g(c);
        if d == 0u32 {
            d
        } else {
            h(d)
        }
    }
} else {
    let c = g(a);
    if c == 0u32 {
        2u32
    } else {
        let d = h(c);
        let e = h(d);
        if e == 0u32 {
            e
        } else {
            g(e)
        }
    }
};
Ok(b)",
        );
        assert!(text.contains("let b = 'value: {"), "{text}");
        assert!(!text.contains("else"), "{text}");
        assert_eq!(text.matches("break 'value").count(), 5, "{text}");
    }

    #[test]
    fn a_ladder_with_lines_after_it_gets_a_block_to_leave() {
        let new = lowered(
            "\
let mut s = 0u32;
if a == 0u32 {
    s = 1u32;
} else {
    let b = g(a);
    if b == 1u32 {
        s = 2u32;
    } else {
        let c = h(b);
        if c == 2u32 {
            s = 3u32;
        } else {
            k(c);
            if c == 4u32 {
                m(c);
            }
        }
    }
}
n(s);
s",
        );
        assert_eq!(
            new,
            "\
let mut s = 0u32;
'arms: {
    if a == 0u32 {
        s = 1u32;
        break 'arms;
    }
    let b = g(a);
    if b == 1u32 {
        s = 2u32;
        break 'arms;
    }
    let c = h(b);
    if c == 2u32 {
        s = 3u32;
        break 'arms;
    }
    k(c);
    if c == 4u32 {
        m(c);
    }
}
n(s);
s
"
        );
    }

    #[test]
    fn a_value_block_with_lines_before_its_branches_is_opened() {
        let new = lowered(
            "\
let b = {
    let c = g(a);
    if c == 0u32 {
        h(c);
        1u32
    } else {
        let d = h(c);
        if d == 1u32 {
            k(d);
            2u32
        } else {
            d
        }
    }
};
b",
        );
        assert_eq!(
            new,
            "\
let b = 'value: {
    let c = g(a);
    if c == 0u32 {
        h(c);
        break 'value 1u32;
    }
    let d = h(c);
    if d != 1u32 {
        break 'value d;
    }
    k(d);
    2u32
};
b
"
        );
    }

    #[test]
    fn a_chain_inside_a_value_is_opened_like_nested_branches() {
        let new = lowered(
            "\
let b = if a == 0u32 {
    g(a);
    1u32
} else {
    let c = h(a);
    if c == 1u32 {
        k(c);
        2u32
    } else if c == 2u32 {
        m(c);
        3u32
    } else {
        let d = h(c);
        if d == 0u32 {
            n(d);
            4u32
        } else {
            d
        }
    }
};
b",
        );
        assert_eq!(
            new,
            "\
let b = 'value: {
    if a == 0u32 {
        g(a);
        break 'value 1u32;
    }
    let c = h(a);
    if c == 1u32 {
        k(c);
        break 'value 2u32;
    }
    if c == 2u32 {
        m(c);
        break 'value 3u32;
    }
    let d = h(c);
    if d != 0u32 {
        break 'value d;
    }
    n(d);
    4u32
};
b
"
        );
    }

    #[test]
    fn the_rest_of_the_function_leaves_the_loop() {
        assert_eq!(
            lowered(
                "\
let mut b = a;
loop {
    let c = g(b);
    let d = h(c);
    if c == 0u32 {
        k(d);
        if d == 1u32 {
            return 5u32;
        }
        k(b);
        return d;
    }
    b = c;
}"
            ),
            "\
let mut b = a;
let d = loop {
    let c = g(b);
    let d = h(c);
    if c == 0u32 {
        break d;
    }
    b = c;
};
k(d);
if d == 1u32 {
    return 5u32;
}
k(b);
d
"
        );
    }

    #[test]
    fn guards_that_leave_the_same_way_join() {
        assert_eq!(
            lowered(
                "if a == 0u32 {\n    return 1u32;\n}\nif a == 9u32 {\n    return 1u32;\n}\ng(a)"
            ),
            "if a == 0u32 || a == 9u32 {\n    return 1u32;\n}\ng(a)\n"
        );
    }

    #[test]
    fn a_test_with_one_outcome_goes() {
        let text = |test: &str| format!("if {test} {{\n    return 1u32;\n}}\nreturn 1u32;\n");
        assert_eq!(lowered(&text("a == 0u32")), "1u32\n");
        // This one can fail.
        assert!(lowered(&text("g(a)? == 0u32")).starts_with("if "));
    }

    /// The moved lines would go round another loop, or the jump would cross
    /// the label.
    #[test]
    fn jumps_to_other_loops_stay_where_they_are() {
        for text in [
            "loop {\n    let c = g(a);\n    if c == 0u32 {\n        k(c);\n        if a == 1u32 {\n            continue;\n        }\n        k(a);\n        k(a);\n        return c;\n    }\n    if c == 9u32 {\n        break;\n    }\n}\na\n",
            "loop {\n    let b = if a == 0u32 {\n        1u32\n    } else {\n        let c = g(a);\n        if c == 0u32 {\n            2u32\n        } else {\n            if c == 1u32 {\n                break;\n            }\n            c\n        }\n    };\n    h(b);\n}\na\n",
        ] {
            assert!(!lowered(text).contains('\''), "{}", lowered(text));
            assert!(lowered(text).contains("loop {"), "{}", lowered(text));
        }
    }
}

#[cfg(test)]
mod export {
    /// OXIDISE_EXPORT=dir OXIDISE_TO=dir cargo test exits_of_an_export -- --ignored
    /// Take these steps in an export that is already on disk, to measure them.
    #[test]
    #[ignore = "needs an export"]
    fn exits_of_an_export() {
        let dir = std::path::PathBuf::from(std::env::var("OXIDISE_EXPORT").unwrap());
        let to = std::path::PathBuf::from(std::env::var("OXIDISE_TO").unwrap());
        let index = std::fs::read_to_string(dir.join("index.tsv")).unwrap();
        let paths: std::collections::BTreeSet<_> = (index.lines().skip(1))
            .map(|l| l.split('\t').nth(3).unwrap())
            .collect();
        for path in paths {
            let text = std::fs::read_to_string(dir.join(path)).unwrap();
            let mut out = String::with_capacity(text.len());
            let mut function = String::new();
            for line in text.split_inclusive('\n') {
                if function.is_empty() && !line.starts_with("pub fn ") {
                    out.push_str(line);
                    continue;
                }
                function.push_str(line);
                if line.trim_end() == "}" {
                    let new = super::apply(&function).map(|(new, _)| new);
                    out.push_str(new.as_ref().unwrap_or(&function));
                    function.clear();
                }
            }
            let path = to.join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, out).unwrap();
        }
    }
}

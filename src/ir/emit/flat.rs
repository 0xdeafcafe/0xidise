//! Print branches the way a person would write them. The last branch of a
//! function or loop body becomes a guard that leaves early, an `else` after an
//! arm that already left goes away, and tests that only wrap each other merge.
//!
//! Only whole lines move, never into another loop or closure. A name that a
//! moved line binds must not mean something else further down, or the branch
//! stays as it was.
use super::nest::{Node, fields, leaves, mentions, negate, tree};
use Node::{If, Line, Opaque};
use std::fmt::Write;

/// Branches rewritten by each rule, and those left because a name was in the way.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Flattened {
    pub guards: usize,
    pub merged: usize,
    pub chained: usize,
    pub declined: usize,
}

/// What happens after the last line of a block.
#[derive(Clone, Copy, PartialEq, Eq)]
enum End<'a> {
    /// The function returns this block's value.
    Value,
    /// The function returns.
    Unit,
    /// The innermost loop starts again.
    Loop,
    /// The block with this label is over.
    Label(&'a str),
    Other,
}

/// With `labels`, a branch that ends a labelled block leaves it early as well.
pub(super) fn apply(source: &str, labels: bool) -> Option<(String, Flattened)> {
    let mut nodes = tree(&mut source.lines().peekable(), 0)?;
    let mut count = Flattened::default();
    let Some(Opaque(parts, close)) = nodes.last_mut() else {
        return None;
    };
    let [(head, body)] = parts.as_mut_slice() else {
        return None;
    };
    if close != "}" || !(head.contains("fn ") || head.starts_with(')')) {
        return None;
    }
    let end = if head.contains(") -> ") {
        End::Value
    } else {
        End::Unit
    };
    let mut new = flat(std::mem::take(body), end, labels, &mut count);
    // The last value needs no `return`.
    if let Some(Line(s)) = new.last_mut() {
        if end == End::Unit && s == "return;" {
            new.pop();
        } else if let Some(value) = s.strip_prefix("return ").and_then(|s| s.strip_suffix(';')) {
            *s = value.to_owned();
        }
    }
    *body = new;
    let mut out = String::with_capacity(source.len());
    write(&nodes, 0, &mut out, &mut count);
    if !source.ends_with('\n') {
        out.pop();
    }
    Some((out, count))
}

pub(super) fn height(nodes: &[Node]) -> usize {
    let one = |node: &Node| match node {
        If { yes, no, .. } => {
            1 + height(yes).max(match no.as_slice() {
                // Printed as `else if`.
                [next @ If { .. }] => height(std::slice::from_ref(next)) - 1,
                no => height(no),
            })
        }
        Opaque(parts, _) => 1 + parts.iter().map(|p| height(&p.1)).max().unwrap_or(0),
        _ => 0,
    };
    nodes.iter().map(one).max().unwrap_or(0)
}

pub(super) fn size(nodes: &[Node]) -> usize {
    let one = |node: &Node| match node {
        If { yes, no, .. } => 1 + size(yes) + size(no),
        Opaque(parts, _) => 1 + parts.iter().map(|p| size(&p.1)).sum::<usize>(),
        _ => 1,
    };
    nodes.iter().map(one).sum()
}

pub(super) fn left(nodes: &[Node]) -> bool {
    leaves(nodes)
        || matches!(nodes.last(), Some(Line(s))
            if s.starts_with("continue ") || s.starts_with("unreachable!") || s.starts_with("panic!"))
}

/// A complete value on a line of its own.
pub(super) fn value(line: &str) -> bool {
    let depth = |open, close| line.matches(open).count() == line.matches(close).count();
    !line.ends_with([';', ',', '{', '}'])
        && !line.starts_with([' ', '/', ')', ']', '}', '.', '#'])
        && depth('(', ')')
        && depth('[', ']')
}

/// A value that can be written twice, being only names and numbers.
fn plain(line: &str) -> bool {
    let inner = line
        .strip_prefix("Ok(")
        .and_then(|s| s.strip_suffix(')'))
        .unwrap_or(line);
    line.len() <= 80
        && value(line)
        && inner
            .chars()
            .all(|c| c.is_alphanumeric() || matches!(c, '_' | '(' | ')' | ',' | ' '))
        && !inner.match_indices('(').any(|(at, _)| {
            inner[..at].ends_with(|c: char| c.is_alphanumeric() || matches!(c, '_' | ')'))
        })
}

/// Change the value that every path through a block ends with.
pub(super) fn finish(nodes: &mut [Node], change: &dyn Fn(&str) -> String) -> Option<()> {
    if left(nodes) {
        return Some(());
    }
    match nodes.last_mut()? {
        Line(s) if value(s) => {
            *s = change(s);
            Some(())
        }
        If { yes, no, .. } if !no.is_empty() => {
            finish(yes, change)?;
            finish(no, change)
        }
        _ => None,
    }
}

/// Make a block leave where it would otherwise have ended.
fn terminate(mut nodes: Vec<Node>, end: End<'_>) -> Option<Vec<Node>> {
    if left(&nodes) {
        return Some(nodes);
    }
    match end {
        End::Value => finish(&mut nodes, &|v| format!("return {v};"))?,
        End::Unit => nodes.push(Line("return;".into())),
        End::Loop => nodes.push(Line("continue;".into())),
        End::Label(label) => nodes.push(Line(format!("break {label};"))),
        End::Other => return None,
    }
    Some(nodes)
}

/// Names bound directly in a block.
pub(super) fn bound(nodes: &[Node]) -> Vec<&str> {
    let pattern = |s: &'_ str| -> Option<(usize, usize)> {
        let start = s.strip_prefix("let ").map(|_| 4)?;
        let ends = [" = ", ": ", ";"].iter().filter_map(|e| s[start..].find(e));
        Some((start, start + ends.min()?))
    };
    let mut out = Vec::new();
    for node in nodes {
        let text = match node {
            Line(s) => s,
            Opaque(parts, _) => &parts[0].0,
            _ => continue,
        };
        if let Some((from, to)) = pattern(text) {
            let words = text[from..to].split(|c: char| !c.is_alphanumeric() && c != '_');
            out.extend(words.filter(|w| !matches!(*w, "" | "mut" | "_")));
        }
    }
    out
}

pub(super) fn uses(nodes: &[Node], name: &str) -> bool {
    nodes.iter().any(|node| match node {
        Line(s) => mentions(s, name),
        If {
            condition, yes, no, ..
        } => mentions(condition, name) || uses(yes, name) || uses(no, name),
        Opaque(parts, close) => {
            mentions(close, name)
                || parts
                    .iter()
                    .any(|(head, body)| mentions(head, name) || uses(body, name))
        }
        _ => true,
    })
}

/// Whether the names of a block can join those of the block around it.
fn free(nodes: &[Node], after: &[Node]) -> bool {
    bound(nodes).iter().all(|name| !uses(after, name))
}

pub(super) fn test(condition: &str, inverted: bool) -> String {
    if !inverted {
        return condition.to_owned();
    }
    // `!(...)` around the whole test comes off again.
    if let Some(inner) = condition
        .strip_prefix("!(")
        .and_then(|s| s.strip_suffix(')'))
    {
        let mut depth = 0i32;
        let closed = inner.chars().all(|c| {
            depth += i32::from(c == '(') - i32::from(c == ')');
            depth >= 0
        });
        if closed && depth == 0 {
            return inner.to_owned();
        }
    }
    negate(condition)
}

/// A test that can stand beside `&&`.
fn operand(text: String) -> String {
    let mut depth = 0i32;
    let loose = text.char_indices().any(|(at, c)| {
        depth += i32::from(matches!(c, '(' | '[')) - i32::from(matches!(c, ')' | ']'));
        depth == 0 && (text[at..].starts_with("||") || text[at..].starts_with(".."))
    });
    if loose { format!("({text})") } else { text }
}

/// Join a branch with the only branch inside it.
fn merge(node: Node, count: &mut Flattened) -> Node {
    let If {
        condition,
        inverted,
        mut yes,
        mut no,
    } = node
    else {
        return node;
    };
    // An empty first arm is only the second one's opposite.
    let mut inverted = inverted;
    if yes.is_empty() && !no.is_empty() && !condition.starts_with("let ") {
        std::mem::swap(&mut yes, &mut no);
        inverted = !inverted;
    }
    if let [If { condition: c, .. }] = yes.as_slice()
        && !c.starts_with("let ")
        && !condition.starts_with("let ")
        && let Some(inner) = yes.pop()
        && let If {
            condition: second,
            inverted: other,
            yes: a,
            no: b,
        } = merge(inner, count)
    {
        let join =
            |first: String, second: String| format!("{} && {}", operand(first), operand(second));
        let first = test(&condition, inverted);
        // Both ways to fail have to do the same.
        if b == no && size(&b) <= 1 {
            count.merged += 1;
            return If {
                condition: join(first, test(&second, other)),
                inverted: false,
                yes: a,
                no,
            };
        }
        if a == no && size(&a) <= 1 {
            count.merged += 1;
            return If {
                condition: join(first, test(&second, !other)),
                inverted: false,
                yes: b,
                no,
            };
        }
        yes.push(If {
            condition: second,
            inverted: other,
            yes: a,
            no: b,
        });
    }
    If {
        condition,
        inverted,
        yes,
        no,
    }
}

/// `let x = if test {` split into `x` and `test`.
fn chosen(node: &Node) -> Option<(&str, &str)> {
    let Opaque(parts, close) = node else {
        return None;
    };
    let [(head, _), (other, _)] = parts.as_slice() else {
        return None;
    };
    if other != "} else {" || close != "};" {
        return None;
    }
    let head = head.strip_prefix("let ")?.strip_suffix(" {")?;
    let (names, condition) = head.split_once(" = if ")?;
    (!condition.starts_with("let ")).then_some((names, condition))
}

fn flat(nodes: Vec<Node>, end: End<'_>, labels: bool, count: &mut Flattened) -> Vec<Node> {
    let mut out = Vec::new();
    // Nodes still to do, last one first.
    let mut rest: Vec<Node> = nodes.into_iter().rev().collect();
    while let Some(node) = rest.pop() {
        // The value that follows can be written at the end of each arm.
        let tail = match rest.as_slice() {
            [Line(s)] if end == End::Value && plain(s) => Some(s.clone()),
            _ => None,
        };
        let last = rest.is_empty() || tail.is_some();
        match merge(node, count) {
            If {
                condition,
                inverted,
                yes,
                no,
            } => {
                let swap = !condition.starts_with("let ");
                let full = |nodes: &[Node]| {
                    let mut nodes = nodes.to_vec();
                    if let Some(s) = &tail
                        && !left(&nodes)
                    {
                        nodes.push(Line(s.clone()));
                    }
                    nodes
                };
                let clash = |nodes: &[Node]| {
                    tail.as_ref().is_some_and(|s| {
                        !left(nodes) && bound(nodes).iter().any(|name| mentions(s, name))
                    })
                };
                // Which arm leaves first, if either can.
                let plan = if last && end != End::Other {
                    let (a, b) = (height(&yes), height(&no));
                    if a.max(b) == 0 && (no.is_empty() || !left(&yes) && !left(&no)) {
                        None
                    } else if clash(&yes) || clash(&no) {
                        count.declined += 1;
                        None
                    } else {
                        let first = !swap || (a, size(&yes)) <= (b, size(&no));
                        let [mut guard, mut other] = if first { [&yes, &no] } else { [&no, &yes] };
                        // An arm that has left already is the natural guard.
                        if swap && left(other) && !left(guard) && height(other) == height(guard) {
                            std::mem::swap(&mut guard, &mut other);
                        }
                        let first = std::ptr::eq(guard, &yes);
                        let guard = terminate(full(guard), end);
                        guard
                            .filter(|_| tail.is_some() || rest.is_empty())
                            .map(|guard| (guard, full(other), first))
                    }
                } else if left(&yes) && !no.is_empty() {
                    Some((yes.clone(), no.clone(), true))
                } else if left(&no) && swap && !yes.is_empty() {
                    Some((no.clone(), yes.clone(), false))
                } else {
                    None
                };
                let plan = plan.filter(|(_, other, _)| {
                    if last {
                        return true;
                    }
                    let ok = free(other, &rest);
                    count.declined += usize::from(!ok);
                    ok
                });
                if let Some((guard, other, first)) = plan {
                    count.guards += 1;
                    if last {
                        rest.clear();
                    }
                    out.push(If {
                        condition,
                        inverted: inverted != !first,
                        yes: flat(guard, End::Other, labels, count),
                        no: Vec::new(),
                    });
                    rest.extend(other.into_iter().rev());
                    continue;
                }
                let end = if rest.is_empty() { end } else { End::Other };
                out.push(If {
                    condition,
                    inverted,
                    yes: flat(yes, end, labels, count),
                    no: flat(no, end, labels, count),
                });
            }
            node @ Opaque(..) => {
                if let Some((names, condition)) = chosen(&node) {
                    let (names, condition) = (names.to_owned(), condition.to_owned());
                    let Opaque(mut parts, close) = node else {
                        unreachable!()
                    };
                    match choose(&names, &condition, &parts, &rest, end, count) {
                        Some((nodes, all)) => {
                            count.guards += 1;
                            if all {
                                rest.clear();
                            }
                            rest.extend(nodes.into_iter().rev());
                        }
                        None => {
                            for (_, body) in &mut parts {
                                *body = flat(std::mem::take(body), End::Other, labels, count);
                            }
                            out.push(Opaque(parts, close));
                        }
                    }
                    continue;
                }
                let Opaque(mut parts, close) = node else {
                    unreachable!()
                };
                let head = &parts[0].0;
                let looped = head.ends_with("loop {")
                    || head.starts_with("while ")
                    || head.starts_with("for ")
                    || head.starts_with('\'')
                        && (head.contains(": while ") || head.contains(": for "));
                let label = head
                    .strip_suffix(": {")
                    .filter(|l| labels && l.starts_with('\'') && close == "}")
                    .map(str::to_owned);
                let inner = if looped {
                    End::Loop
                } else if let Some(label) = &label {
                    End::Label(label)
                } else if head.starts_with("match ") && rest.is_empty() && close == "}" {
                    end
                } else {
                    End::Other
                };
                if head.contains("match ") {
                    for arm in &mut parts[0].1 {
                        if let Opaque(arms, _) = arm {
                            for (_, body) in arms {
                                *body = flat(std::mem::take(body), inner, labels, count);
                            }
                        }
                    }
                } else {
                    for (_, body) in &mut parts {
                        *body = flat(std::mem::take(body), inner, labels, count);
                    }
                }
                out.push(Opaque(parts, close));
            }
            node => out.push(node),
        }
    }
    out
}

/// Rewrite a variable set by two arms. Either one arm leaves, or the value is
/// all that the function still returns. Says whether what follows is included.
fn choose(
    names: &str,
    condition: &str,
    parts: &[(String, Vec<Node>)],
    after: &[Node],
    end: End<'_>,
    count: &mut Flattened,
) -> Option<(Vec<Node>, bool)> {
    let (yes, no) = (&parts[0].1, &parts[1].1);
    let set = |nodes: &[Node]| {
        let mut nodes = nodes.to_vec();
        match nodes.last_mut()? {
            Line(s) if value(s) => *s = format!("let {names} = {s};"),
            node @ If { .. } => {
                let If {
                    condition,
                    inverted,
                    yes,
                    no,
                } = std::mem::replace(node, Line(String::new()))
                else {
                    unreachable!()
                };
                if no.is_empty() {
                    return None;
                }
                let head = format!("let {names} = if {} {{", test(&condition, inverted));
                *node = Opaque(vec![(head, yes), ("} else {".into(), no)], "};".into());
            }
            node @ Opaque(..) => {
                let Opaque(parts, close) = node else {
                    unreachable!()
                };
                if close != "}" {
                    return None;
                }
                parts[0].0 = format!("let {names} = {}", parts[0].0);
                *close = "};".into();
            }
            _ => return None,
        }
        Some(nodes)
    };
    for (guard, other, first) in [(yes, no, true), (no, yes, false)] {
        if left(guard) && !left(other) {
            // The variable itself is bound again after everything moved.
            let own: Vec<_> = fields(names.trim_matches(['(', ')']));
            let hidden = bound(other)
                .into_iter()
                .any(|name| !own.contains(&name) && uses(after, name));
            if hidden {
                count.declined += 1;
                return None;
            }
            let mut nodes = vec![If {
                condition: condition.to_owned(),
                inverted: !first,
                yes: guard.clone(),
                no: Vec::new(),
            }];
            nodes.extend(set(other)?);
            return Some((nodes, false));
        }
    }
    let [Line(line)] = after else { return None };
    if end != End::Value || !plain(line) || height(yes).max(height(no)) == 0 {
        return None;
    }
    let own = names.strip_prefix("mut ").unwrap_or(names);
    let own = own.split(": ").next()?;
    let (before, behind) = line.split_once(own)?;
    let edge = |c: char| c.is_alphanumeric() || c == '_';
    if before.ends_with(edge) || behind.starts_with(edge) {
        return None;
    }
    let others = format!("{before} {behind}");
    let each = fields(own.trim_matches(['(', ')']));
    if each.iter().any(|name| mentions(&others, name))
        || [yes, no].iter().any(|arm| {
            // Deeper names could hide one as well.
            let words = others.split(|c: char| !edge(c)).filter(|w| !w.is_empty());
            words
                .into_iter()
                .any(|w| w != "Ok" && !w.starts_with(|c: char| c.is_ascii_digit()) && uses(arm, w))
        })
    {
        count.declined += 1;
        return None;
    }
    let (mut yes, mut no) = (yes.clone(), no.clone());
    let whole = |v: &str| format!("{before}{v}{behind}");
    finish(&mut yes, &whole)?;
    finish(&mut no, &whole)?;
    let node = If {
        condition: condition.to_owned(),
        inverted: false,
        yes,
        no,
    };
    Some((vec![node], true))
}

pub(super) fn print(nodes: &[Node], depth: usize, out: &mut String) {
    write(nodes, depth, out, &mut Flattened::default());
}

/// The body of a block with this label, where the last branches leave it early.
pub(super) fn inside(nodes: Vec<Node>, label: &str) -> Vec<Node> {
    flat(nodes, End::Label(label), true, &mut Flattened::default())
}

/// The text alone, for another pass.
pub(super) fn flat_text(source: &str) -> Option<String> {
    apply(source, true).map(|(text, _)| text)
}

fn write(nodes: &[Node], depth: usize, out: &mut String, count: &mut Flattened) {
    let indent = "    ".repeat(depth);
    for node in nodes {
        match node {
            Line(s) => writeln!(out, "{indent}{s}").unwrap(),
            If { .. } => {
                write!(out, "{indent}").unwrap();
                chain(node, depth, out, count);
                writeln!(out, "{indent}}}").unwrap();
            }
            Opaque(parts, close) => {
                for (n, (head, body)) in parts.iter().enumerate() {
                    if n > 0
                        && n + 1 == parts.len()
                        && head == "} else {"
                        && let [next @ If { no, .. }] = body.as_slice()
                        && !no.is_empty()
                    {
                        count.chained += 1;
                        write!(out, "{indent}}} else ").unwrap();
                        chain(next, depth, out, count);
                        continue;
                    }
                    writeln!(out, "{indent}{head}").unwrap();
                    write(body, depth + 1, out, count);
                }
                writeln!(out, "{indent}{close}").unwrap();
            }
            _ => unreachable!("a jump that was never emitted"),
        }
    }
}

/// A branch and its `else if` arms, up to the last brace.
fn chain(node: &Node, depth: usize, out: &mut String, count: &mut Flattened) {
    let indent = "    ".repeat(depth);
    let If {
        condition,
        inverted,
        yes,
        no,
    } = node
    else {
        unreachable!()
    };
    writeln!(out, "if {} {{", test(condition, *inverted)).unwrap();
    write(yes, depth + 1, out, count);
    match no.as_slice() {
        [] => {}
        [next @ If { .. }] => {
            count.chained += 1;
            write!(out, "{indent}}} else ").unwrap();
            chain(next, depth, out, count);
        }
        no => {
            writeln!(out, "{indent}}} else {{").unwrap();
            write(no, depth + 1, out, count);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn flattened(body: &str, result: &str) -> String {
        let body: String = body.lines().map(|l| format!("    {l}\n")).collect();
        let text = format!("pub fn f(a: u32) -> {result} {{\n{body}}}");
        let (new, _) = apply(&text, false).unwrap();

        let lines: Vec<_> = new.lines().collect();
        lines[1..lines.len() - 1]
            .iter()
            .map(|l| format!("{}\n", &l[4..]))
            .collect()
    }

    #[test]
    fn the_shorter_arm_leaves_first() {
        let new = flattened(
            "\
if a == 0u32 {
    let b = g(a);
    if b != 1u32 {
        h(b);
        k(b)
    } else {
        5u32
    }
} else {
    7u32
}",
            "u32",
        );
        assert_eq!(
            new,
            "\
if a != 0u32 {
    return 7u32;
}
let b = g(a);
if b != 1u32 {
    h(b);
    k(b)
} else {
    5u32
}
"
        );
    }

    #[test]
    fn a_labelled_block_is_left_as_soon_as_an_arm_is_done() {
        let body = "\
let mut b = a;
'step: {
    if a == 0u32 {
        b = 1u32;
    } else {
        g(a);
        if a == 1u32 {
            b = 2u32;
        } else {
            h(a);
            loop {
                if k(a) {
                    break 'step;
                }
            }
        }
    }
}
b";
        let new = "\
let mut b = a;
'step: {
    if a == 0u32 {
        b = 1u32;
        break 'step;
    }
    g(a);
    if a == 1u32 {
        b = 2u32;
        break 'step;
    }
    h(a);
    loop {
        if k(a) {
            break 'step;
        }
    }
}
b
";
        let lines = |s: &str| s.lines().map(|l| format!("    {l}\n")).collect::<String>();
        let text = format!("pub fn f(a: u32) -> u32 {{\n{}}}\n", lines(body));
        let (left, _) = apply(&text, true).unwrap();
        assert_eq!(
            left,
            format!("pub fn f(a: u32) -> u32 {{\n{}}}\n", lines(new))
        );
        // Without the option the block keeps its shape.
        let (kept, _) = apply(&text, false).unwrap();
        assert_eq!(kept, text);
    }

    #[test]
    fn a_loop_body_continues_instead_of_wrapping_its_work() {
        let new = flattened(
            "\
loop {
    if a == 0u32 {
        if b < c {
            x();
            y();
        }
    }
}",
            "()",
        );
        assert_eq!(
            new,
            "loop {\n    if a == 0u32 && b < c {\n        x();\n        y();\n    }\n}\n"
        );
        let new = flattened(
            "\
loop {
    if b < c {
        x();
        if a == 0u32 {
            break;
        }
    }
}",
            "()",
        );
        // The names could be floats, and NaN fails both tests.
        assert!(
            new.contains("if !(b < c) {\n        continue;\n    }\n    x();"),
            "{new}"
        );
    }

    #[test]
    fn a_variable_set_beside_an_early_return_is_set_after_it() {
        let new = flattened(
            "\
let (b, c) = if a == 0u32 {
    return 1u32;
} else {
    let d = g(a);
    (d, a)
};
h(b, c)",
            "u32",
        );
        assert_eq!(
            new,
            "if a == 0u32 {\n    return 1u32;\n}\nlet d = g(a);\nlet (b, c) = (d, a);\nh(b, c)\n"
        );
    }

    #[test]
    fn a_name_that_means_something_else_later_stays_in_its_block() {
        let text = "\
let b = g(a);
let c = if a == 0u32 {
    return 1u32;
} else {
    let b = h(a);
    b
};
k(b, c)
";
        assert_eq!(flattened(text.trim_end(), "u32"), text);
    }

    #[test]
    fn branches_in_an_else_become_a_chain() {
        let new = flattened(
            "\
let b = if a == 0u32 {
    1u32
} else {
    if a == 1u32 {
        2u32
    } else {
        3u32
    }
};
g(b);
h(b)",
            "u32",
        );
        assert_eq!(
            new,
            "\
let b = if a == 0u32 {
    1u32
} else if a == 1u32 {
    2u32
} else {
    3u32
};
g(b);
h(b)
"
        );
    }

    #[test]
    fn a_value_after_the_branch_ends_each_arm() {
        let new = flattened(
            "\
let b = if a == 0u32 {
    0u32
} else {
    if g(a) == 1u32 {
        h(a);
    }
    a
};
Ok((b, 1u32))",
            "Result<(u32, u32), E>",
        );
        assert_eq!(
            new,
            "\
if a == 0u32 {
    return Ok((0u32, 1u32));
}
if g(a) == 1u32 {
    h(a);
}
Ok((a, 1u32))
"
        );
    }
}

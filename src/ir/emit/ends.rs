//! Write an ending once. When both arms of a branch end in the same lines,
//! those lines move behind it. A test that then changes nothing goes away.
//!
//! As in [flat](super::flat), whole lines move and no name changes its meaning.
use super::flat::{bound, print, uses, value};
use super::nest::{Node, tree};
use Node::{If, Line, Opaque};

/// The new text and the number of branches that shared an ending.
pub(super) fn apply(source: &str) -> Option<(String, usize)> {
    let mut nodes = tree(&mut source.lines().peekable(), 0)?;
    let mut count = 0;
    nodes = block(nodes, &mut count);
    if count == 0 {
        return None;
    }
    let mut out = String::with_capacity(source.len());
    print(&nodes, 0, &mut out);
    if !source.ends_with('\n') {
        out.pop();
    }
    Some((out, count))
}

/// Inner branches come first, so their endings can meet further out.
fn block(nodes: Vec<Node>, count: &mut usize) -> Vec<Node> {
    let mut out: Vec<Node> = Vec::with_capacity(nodes.len());
    // Backwards, because what follows decides which names can move out.
    for node in nodes.into_iter().rev() {
        let node = match node {
            If {
                condition,
                inverted,
                yes,
                no,
            } => If {
                condition,
                inverted,
                yes: block(yes, count),
                no: block(no, count),
            },
            Opaque(parts, close) => {
                let parts = parts.into_iter().map(|(head, b)| (head, block(b, count)));
                Opaque(parts.collect(), close)
            }
            node => node,
        };
        match shared(&node, &out) {
            Some(nodes) => {
                *count += 1;
                out.extend(nodes.into_iter().rev());
            }
            None => out.push(node),
        }
    }
    out.reverse();
    out
}

/// Whether a line is a statement or value of its own, not part of a longer one.
fn whole(node: &Node) -> bool {
    match node {
        Line(s) => value(s.strip_suffix(';').unwrap_or(s)),
        _ => true,
    }
}

/// The branch without its shared ending, then the ending. `after` is what
/// follows in the same block, in any order.
fn shared(node: &Node, after: &[Node]) -> Option<Vec<Node>> {
    let (names, condition, inverted, yes, no) = match node {
        If {
            condition,
            inverted,
            yes,
            no,
        } => (None, condition.as_str(), *inverted, yes, no),
        Opaque(parts, close) if close == "};" => {
            let [(head, yes), (other, no)] = parts.as_slice() else {
                return None;
            };
            let (names, condition) = (head.strip_prefix("let ")?)
                .strip_suffix(" {")?
                .split_once(" = if ")?;
            if other != "} else {" {
                return None;
            }
            (Some(names), condition, false, yes, no)
        }
        _ => return None,
    };
    if condition.starts_with("let ") {
        return None;
    }
    let pairs = yes.iter().rev().zip(no.iter().rev());
    let mut same = pairs.take_while(|(a, b)| a == b && whole(a)).count();
    if names.is_some() {
        // The value has to be one of the lines that move.
        if same == 0 || !matches!(yes.last(), Some(Line(s)) if value(s)) {
            return None;
        }
    }
    let (kept, end) = loop {
        if same == 0 {
            return None;
        }
        let (a, end) = yes.split_at(yes.len() - same);
        let b = &no[..no.len() - same];
        // The ending may not read a name that only one arm binds.
        let inner = bound(a).into_iter().chain(bound(b));
        if inner.into_iter().all(|name| !uses(end, name)) {
            break ([a.to_vec(), b.to_vec()], end);
        }
        same -= 1;
    };
    // Nor hide a name that is read later.
    if bound(end).iter().any(|name| uses(after, name)) {
        return None;
    }
    let [yes, no] = kept;
    let mut out = Vec::new();
    match (yes.is_empty(), no.is_empty()) {
        (true, true) => {
            // The test itself could read or call.
            if ["?", "::"].iter().any(|s| condition.contains(s)) {
                return None;
            }
        }
        (true, false) => out.push(If {
            condition: condition.to_owned(),
            inverted: !inverted,
            yes: no,
            no: yes,
        }),
        _ => out.push(If {
            condition: condition.to_owned(),
            inverted,
            yes,
            no,
        }),
    }
    out.extend_from_slice(end);
    if let Some(names) = names {
        let Some(Line(value)) = out.pop() else {
            return None;
        };
        // A value under its own name needs no new one.
        if value != names {
            out.push(Line(format!("let {names} = {value};")));
        }
    }
    Some(out)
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
    fn endings_meet_behind_every_branch_that_repeats_them() {
        let new = lowered(
            "\
let result = if a == 0u32 {
    let b = g(a);
    if b == 1u32 {
        let c = h(b)?;
        k(c)?;
        c
    } else {
        if b == 2u32 {
            m(b)?;
            let c = h(b)?;
            k(c)?;
            c
        } else {
            let c = h(b)?;
            k(c)?;
            c
        }
    }
} else {
    n(a)?;
    7u32
};
Ok(result)",
        );
        assert_eq!(
            new,
            "\
let result = if a == 0u32 {
    let b = g(a);
    if b != 1u32 {
        if b == 2u32 {
            m(b)?;
        }
    }
    let c = h(b)?;
    k(c)?;
    c
} else {
    n(a)?;
    7u32
};
Ok(result)
"
        );
    }

    #[test]
    fn a_test_goes_only_if_it_does_nothing() {
        assert_eq!(
            lowered("if a == 0u32 {\n    k(a)?;\n} else {\n    k(a)?;\n}\na"),
            "k(a)?;\na\n"
        );
        let reads = "if g(a)? == 0u32 {\n    k(a)?;\n} else {\n    k(a)?;\n}\na\n";
        assert_eq!(lowered(reads), reads);
    }

    #[test]
    fn a_name_in_the_way_keeps_the_ending_inside() {
        // Each arm reads its own `b`.
        let own = "if a == 0u32 {\n    let b = g(a);\n    k(b)?;\n} else {\n    let b = h(a);\n    k(b)?;\n}\na\n";
        assert_eq!(lowered(own), own);
        // The last line means the outer `b`.
        let later = "let b = g(a);\nif a == 0u32 {\n    m(a)?;\n    let b = h(a);\n    k(b)?;\n} else {\n    let b = h(a);\n    k(b)?;\n}\nb\n";
        assert_eq!(lowered(later), later);
    }

    #[test]
    fn half_a_statement_never_moves() {
        let text = "if a == 0u32 {\n    k(\n        a,\n    )?;\n} else {\n    m(\n        a,\n    )?;\n}\na\n";
        assert_eq!(lowered(text), text);
    }
}

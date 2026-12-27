//! Clean up after the passes that leave early. A jump that nothing reaches
//! goes, and a label inside a block of the same name gets a number.
use super::flat::print;
use super::nest::{Node, tree};
use Node::{If, Line, Opaque};

pub(super) fn apply(source: &str) -> Option<String> {
    let mut nodes = tree(&mut source.lines().peekable(), 0)?;
    let mut changed = false;
    reached(&mut nodes, &mut changed);
    distinct(&mut nodes, &mut Vec::new(), &mut changed);
    if !changed {
        return None;
    }
    let mut new = String::with_capacity(source.len());
    print(&nodes, 0, &mut new);
    if !source.ends_with('\n') {
        new.pop();
    }
    Some(new)
}

fn plain_jump(line: &str) -> bool {
    let word = |s: &str| s.chars().all(|c| c.is_alphanumeric() || c == '_');
    let label = |s: &str| s.is_empty() || s.strip_prefix(" '").is_some_and(word);
    line.strip_suffix(';').is_some_and(|s| {
        s.strip_prefix("continue").is_some_and(label) || s.strip_prefix("break").is_some_and(label)
    })
}

/// Drop jumps behind code that never gets past its own end.
fn reached(nodes: &mut Vec<Node>, changed: &mut bool) {
    let mut n = 0;
    while n < nodes.len() {
        match &mut nodes[n] {
            If { yes, no, .. } => {
                reached(yes, changed);
                reached(no, changed);
            }
            Opaque(parts, _) => parts
                .iter_mut()
                .for_each(|(_, body)| reached(body, changed)),
            _ => {}
        }
        while stuck(&nodes[n])
            && let Some(Line(s)) = nodes.get(n + 1)
            && plain_jump(s)
        {
            nodes.remove(n + 1);
            *changed = true;
        }
        n += 1;
    }
}

/// Whether control never comes out behind this node.
fn stuck(node: &Node) -> bool {
    let block = |body: &[Node]| body.last().is_some_and(stuck);
    match node {
        Line(s) => plain_jump(s) || s.starts_with("return ") || s.starts_with("break "),
        If { yes, no, .. } => block(yes) && block(no),
        Opaque(parts, close) => {
            let [(head, body)] = parts.as_slice() else {
                return false;
            };
            let name = opens(head).filter(|_| head.starts_with('\''));
            let kind = name.map_or(head.as_str(), |name| &head[name.len() + 2..]);
            kind == "loop {" && close == "}" && !broken(body, name, true)
        }
        _ => false,
    }
}

/// Whether a `break` in these nodes leaves the loop around them.
fn broken(nodes: &[Node], name: Option<&str>, own: bool) -> bool {
    let line = |s: &str| {
        s.match_indices("break").any(|(at, _)| {
            let rest = s[at + 5..].trim_start();
            match name {
                Some(name) if rest.starts_with('\'') => mentions(rest, name),
                _ => own && !rest.starts_with('\''),
            }
        })
    };
    nodes.iter().any(|node| match node {
        Line(s) => line(s),
        If {
            condition, yes, no, ..
        } => line(condition) || broken(yes, name, own) || broken(no, name, own),
        Opaque(parts, _) => parts.iter().any(|(head, body)| {
            let looped =
                head.ends_with("loop {") || head.contains("while ") || head.contains("for ");
            line(head) || broken(body, name, own && !looped)
        }),
        _ => true,
    })
}

/// The label that a line opens a block with, quote included.
fn opens(head: &str) -> Option<&str> {
    let start = if head.starts_with('\'') {
        0
    } else {
        head.find("= '")? + 2
    };
    let (label, rest) = head[start..].split_once(": ")?;
    rest.ends_with('{').then_some(label)
}

fn sites<'a>(text: &'a str, label: &'a str) -> impl Iterator<Item = usize> + 'a {
    let more = |c: char| c.is_alphanumeric() || c == '_';
    text.match_indices(label)
        .map(|(at, _)| at)
        .filter(move |at| !text[at + label.len()..].starts_with(more))
}

fn mentions(text: &str, label: &str) -> bool {
    sites(text, label).next().is_some()
}

/// Every piece of text in these nodes, but for blocks that open `label` anew.
fn each(nodes: &mut [Node], label: &str, act: &mut impl FnMut(&mut String)) {
    for node in nodes {
        match node {
            Line(s) => act(s),
            If {
                condition, yes, no, ..
            } => {
                act(condition);
                each(yes, label, act);
                each(no, label, act);
            }
            Opaque(parts, _) => {
                for (head, body) in parts {
                    if opens(head) != Some(label) {
                        act(head);
                        each(body, label, act);
                    }
                }
            }
            _ => {}
        }
    }
}

/// The first number that makes this label a new one here.
fn free(label: &str, body: &mut [Node], open: &[String]) -> String {
    let stem = label.trim_end_matches(|c: char| c.is_ascii_digit());
    let stem = stem.strip_suffix('_').unwrap_or(label);
    let mut taken = |name: &String| {
        let mut found = open.contains(name);
        each(body, "", &mut |s| found |= mentions(s, name));
        found
    };
    (2..)
        .map(|n| format!("{stem}_{n}"))
        .find(|name| !taken(name))
        .unwrap()
}

/// Number a label that a block around it already has.
fn distinct(nodes: &mut [Node], open: &mut Vec<String>, changed: &mut bool) {
    for node in nodes {
        match node {
            If { yes, no, .. } => {
                distinct(yes, open, changed);
                distinct(no, open, changed);
            }
            Opaque(parts, _) => {
                for (head, body) in parts {
                    let Some(mut label) = opens(head).map(str::to_owned) else {
                        distinct(body, open, changed);
                        continue;
                    };
                    if open.contains(&label) {
                        let name = free(&label, body, open);
                        let mut rename = |s: &mut String| {
                            let at: Vec<_> = sites(s, &label).collect();
                            for at in at.into_iter().rev() {
                                s.replace_range(at..at + label.len(), &name);
                            }
                        };
                        rename(head);
                        each(body, &label, &mut rename);
                        *changed = true;
                        label = name;
                    }
                    open.push(label);
                    distinct(body, open, changed);
                    open.pop();
                }
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::apply;

    #[test]
    fn a_label_in_a_block_of_the_same_name_gets_a_number() {
        let text = "\
let a = 'value: {
    if x {
        break 'value 1;
    }
    let b = 'value: {
        if y {
            break 'value 2;
        }
        let c = 'value: {
            break 'value 3;
        };
        c
    };
    break 'value b;
};
let d = 'value: {
    break 'value 4;
};
";
        let new = "\
let a = 'value: {
    if x {
        break 'value 1;
    }
    let b = 'value_2: {
        if y {
            break 'value_2 2;
        }
        let c = 'value_3: {
            break 'value_3 3;
        };
        c
    };
    break 'value b;
};
let d = 'value: {
    break 'value 4;
};
";
        assert_eq!(apply(text).unwrap(), new);
        assert_eq!(apply(new), None);
    }

    #[test]
    fn a_jump_behind_an_endless_loop_goes() {
        let around = |inner: &str, jump: &str| {
            format!("loop {{\n    loop {{\n        {inner}\n        step();\n    }}{jump}\n}}\n")
        };
        let text = around("return x;", "\n    continue;");
        assert_eq!(apply(&text).unwrap(), around("return x;", ""));
        // Here the jump is reached.
        assert_eq!(apply(&around("break;", "\n    continue;")), None);
        let named = "'again: loop {\n    'step: loop {\n        loop {\n            break 'step;\n        }\n    }\n    continue;\n}\n";
        assert_eq!(apply(named), None);
        let outer = "'again: loop {\n    loop {\n        loop {\n            break;\n        }\n        continue 'again;\n    }\n    continue;\n}\n";
        assert!(
            apply(outer)
                .unwrap()
                .ends_with("        continue 'again;\n    }\n}\n")
        );
        let left = "loop {\n    return x;\n    continue;\n}\n";
        assert_eq!(apply(left).unwrap(), "loop {\n    return x;\n}\n");
    }
}

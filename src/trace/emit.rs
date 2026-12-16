//! Emit either the fixed replay ABI or just the arguments a candidate uses.
use super::{Node, Program, Test, Value};
use std::cell::Cell;
use std::fmt::Write;
use std::ops::Index;

#[derive(Debug)]
pub struct RustFunction {
    pub source: String,
    /// Input slots retained, in original order.
    pub used_inputs: [bool; 2],
    /// The last parameter is a fallible read callback when true.
    pub reads_memory: bool,
}

pub(super) struct Names {
    slots: [&'static str; 4],
    used: Cell<[bool; 4]>,
}

impl Index<usize> for Names {
    type Output = &'static str;
    fn index(&self, i: usize) -> &Self::Output {
        let mut used = self.used.get();
        used[i] = true;
        self.used.set(used);
        &self.slots[i]
    }
}

impl Names {
    fn describe(&mut self, node: &Node, at: usize) {
        match node {
            Node::Read(addr, width, next) => {
                self.slots[at] = match (at, width) {
                    (2, 1) => "byte",
                    (2, 2) => "halfword",
                    (2, _) => "word",
                    (3, 1) => "next_byte",
                    (3, 2) => "next_halfword",
                    _ => "next_word",
                };
                let base = match addr {
                    Value::Offset(i, _) => Some(*i),
                    Value::Indexed(layout) => {
                        self.slots[layout.index] = if layout.index == 2 {
                            "read_index"
                        } else {
                            "index"
                        };
                        layout.base
                    }
                    _ => None,
                };
                if let Some(i) = base {
                    self.slots[i] = if i == 2 { "pointer" } else { "base" };
                }
                self.describe(next, at + 1);
            }
            Node::If(_, yes, no) => {
                self.describe(yes, at);
                self.describe(no, at);
            }
            Node::Lookup(i, ..) => self.slots[*i] = "key",
            Node::Return(_) => {}
        }
    }
}

impl Program {
    /// Keep the two-input fallible ABI even when some arguments are unused.
    pub fn rust(&self) -> String {
        self.render(false).source
    }

    /// Drop unused arguments and return a plain word for a pure computation.
    pub fn compact_rust(&self) -> RustFunction {
        self.render(true)
    }

    fn render(&self, compact: bool) -> RustFunction {
        let mut vars = Names {
            slots: ["input", "other", "", ""],
            used: Cell::default(),
        };
        vars.describe(&self.0, 2);
        // Keep identifiers distinct when two reads have independent bases.
        for i in 1..4 {
            if vars.slots[..i].contains(&vars.slots[i]) {
                vars.slots[i] = ["input", "second_input", "first_read", "second_read"][i];
            }
        }
        let reads_memory = !vars.slots[2].is_empty();
        let fallible = reads_memory || !compact;
        let body = emit(&self.0, 2, "    ", &vars, fallible);
        let [x, y, _, _] = vars.used.get();
        let mut args = Vec::new();
        for (i, used) in [x, y].into_iter().enumerate() {
            if used || !compact {
                let prefix = if used { "" } else { "_" };
                args.push(format!("{prefix}{}: u32", vars.slots[i]));
            }
        }
        if fallible {
            let param = if reads_memory { "mut read" } else { "_read" };
            args.push(format!("{param}: impl FnMut(u32, u8) -> Result<u32, E>"));
        }
        let (generic, ret) = if fallible {
            ("<E>", "Result<u32, E>")
        } else {
            ("", "u32")
        };
        let args = if fallible {
            format!("\n    {},\n", args.join(",\n    "))
        } else {
            args.join(", ")
        };
        let source = format!("pub fn candidate{generic}({args}) -> {ret} {{\n{body}\n}}");
        RustFunction {
            source,
            used_inputs: [x, y],
            reads_memory,
        }
    }
}

fn emit(node: &Node, at: usize, indent: &str, vars: &Names, fallible: bool) -> String {
    let result = |s: String| if fallible { format!("Ok({s})") } else { s };
    let nested = format!("{indent}    ");
    match node {
        Node::Return(v) => format!("{indent}{}", result(v.rust(vars))),
        Node::Lookup(i, cases, default) => {
            let mut code = format!("match {} {{\n", vars[*i]);
            for (key, value) in cases {
                writeln!(
                    code,
                    "{nested}{key} => {},",
                    Value::Constant(*value).rust(vars)
                )
                .unwrap();
            }
            write!(
                code,
                "{nested}_ => {},\n{indent}}}",
                Value::Constant(*default).rust(vars)
            )
            .unwrap();
            format!("{indent}{}", result(code))
        }
        Node::Read(addr, width, next) => {
            let address = match addr {
                Value::Constant(k) => format!("{k:#010x}"),
                _ => addr.rust(vars),
            };
            let call = format!("read({address}, {width})");
            if matches!(**next, Node::Return(Value::Offset(i, 0)) if i == at) {
                return format!("{indent}{call}");
            }
            let rest = emit(next, at + 1, indent, vars, fallible);
            let name = if vars.used.get()[at] {
                vars.slots[at]
            } else {
                "_"
            };
            format!("{indent}let {name} = {call}?;\n{rest}")
        }
        Node::If(test, yes, no) => {
            let cond = test.rust(vars);
            let inverse = || match *test {
                Test::Equal(i, v) => format!("{} != {}", vars[i], v.rust(vars)),
                Test::Masked(i, mask) => format!("{} & {mask:#x} != 0", vars[i]),
                Test::Bound(i, k, false) => format!("{} >= {k}", vars[i]),
                Test::Negative(i) => format!("({} as i32) >= 0", vars[i]),
                _ => format!("!({cond})"),
            };
            match (&**yes, &**no) {
                (Node::Return(Value::Constant(a)), Node::Return(Value::Constant(b)))
                    if (*a, *b) == (1, 0) || (*a, *b) == (0, 1) =>
                {
                    let condition = if *a == 1 { cond } else { inverse() };
                    format!("{indent}{}", result(format!("u32::from({condition})")))
                }
                (Node::Return(v), Node::Read(..)) => {
                    let early = result(v.rust(vars));
                    let rest = emit(no, at, indent, vars, fallible);
                    format!("{indent}if {cond} {{\n{nested}return {early};\n{indent}}}\n{rest}")
                }
                (Node::Read(..), Node::Return(v)) => {
                    let early = result(v.rust(vars));
                    let rest = emit(yes, at, indent, vars, fallible);
                    format!(
                        "{indent}if {} {{\n{nested}return {early};\n{indent}}}\n{rest}",
                        inverse()
                    )
                }
                _ => format!(
                    "{indent}if {cond} {{\n{}\n{indent}}} else {{\n{}\n{indent}}}",
                    emit(yes, at, &nested, vars, fallible),
                    emit(no, at, &nested, vars, fallible)
                ),
            }
        }
    }
}

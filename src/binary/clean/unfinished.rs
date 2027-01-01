//! The placeholder of an unfinished function runs its lifted code.
//!
//! A clean caller may call a function that is not clean yet through its
//! declared signature (decision 1a of 29 December). Its placeholder turns its
//! parameters back into the words that the lifted code takes and hands them to
//! the one hook that the host installs at start-up, `Unfinished::call`, which
//! runs that code by its address (decision of 29 December: route from
//! placeholders to lifted code). A typed clock read uses the same installed
//! host without dispatching a guest call.
//!
//! The replay installs a hook of its own. The lifted side calls the same
//! recorder in place of the function's lifted body, so both sides make the
//! same calls with the same words and get the same answers.

use super::flow::text;
use super::own::{Answer, Owned};
use crate::ir::{Function, Type};

/// The hook, declared beside the memory of the original program.
pub(super) const DECLARED: &str = include_str!("unfinished.rs.txt");

/// The path of the hook in the crates and in the replay.
pub(super) const USE: &str = "use crate::guest_memory::Unfinished;\n";

/// What the lifted crate of the replay has for the calls of placeholders.
pub(super) const LIFTED: &str = r#"
thread_local! {
    /// The seed of the case, and every call of an unfinished function so far.
    static UNFINISHED: std::cell::RefCell<(u64, Vec<(u32, u32)>)> = const { std::cell::RefCell::new((0, Vec::new())) };
}
const UNFINISHED_MADE: u32 = 0xca11_ca11;

/// A call of an unfinished function, by the lifted side or the typed one. Each
/// side has a list of its own, and the same calls get the same answers.
pub fn unfinished(target: u32, arguments: &[u32], results: &mut [u32]) {
    UNFINISHED.with(|u| {
        let (seed, calls) = &mut *u.borrow_mut();
        calls.extend(arguments.iter().map(|a| (target, *a)));
        calls.push((target, UNFINISHED_MADE));
        let nth = calls.iter().filter(|c| c.1 == UNFINISHED_MADE).count() as u32;
        let mut mixed = (*seed as u32) ^ target;
        for &a in arguments {
            mixed = (mixed ^ a).wrapping_mul(0x0100_0193);
        }
        for (n, result) in results.iter_mut().enumerate() {
            let h = (target.wrapping_mul(0x85eb_ca6b) ^ mixed ^ (n as u32).wrapping_mul(0x27d4_eb2f) ^ nth.wrapping_mul(0x9e37_79b1))
                .wrapping_mul(0xc2b2_ae35);
            let h = h ^ (h >> 15);
            *result = match h & 3 {
                0 => 0,
                1 => 1,
                2 => h | 0x8000_0000,
                _ => h,
            };
        }
    })
}

/// Start the list of one side with the seed of the case, and hand back the
/// list of the side before.
pub fn unfinished_start(seed: u64) -> Vec<(u32, u32)> {
    UNFINISHED.with(|u| {
        let mut u = u.borrow_mut();
        u.0 = seed;
        std::mem::take(&mut u.1)
    })
}
"#;

/// What the replay installs as the host of unfinished functions.
pub(super) fn replay() -> String {
    format!("\nmod guest_memory {{\n{DECLARED}}}\n{REPLAY}")
}

const REPLAY: &str = r#"
/// The typed side of a case calls an unfinished function as the lifted side
/// does.
struct ReplayUnfinished;

impl guest_memory::UnfinishedHost for ReplayUnfinished {
    fn read_ticks(&self) -> u64 {
        lifted::read_ticks()
    }

    fn call(&self, entry: u32, arguments: &[u32], results: &mut [u32]) -> Result<(), ()> {
        lifted::unfinished(entry, arguments, results);
        Ok(())
    }

    fn place(&self, object: *const u8, type_name: &'static str) -> u32 {
        virtual_arguments::word_at((object as usize, type_name))
    }
}
"#;

/// How the placeholder of a function reaches its lifted code.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Frame {
    /// The words that the lifted code takes, in its order.
    pub inputs: Vec<String>,
    /// The first input that is no word, if any.
    pub other: Option<String>,
    /// Inputs that the lifted code only hands back, unchanged, as results
    /// that no caller reads: registers it saves and restores. Any word does.
    pub passed: std::collections::BTreeSet<String>,
    /// Which of its results the clean signature keeps: its result, then the
    /// registers that callers read.
    pub kept: Vec<bool>,
}

impl Frame {
    pub fn new(f: &Function, kept: Vec<bool>) -> Self {
        let other = f.inputs.iter().find(|(_, ty)| *ty != Type::U32);
        let passed = passed_through(f, &kept);
        Self {
            inputs: f.inputs.iter().map(|(name, _)| name.clone()).collect(),
            other: other.map(|(name, _)| name.clone()),
            passed: passed.into_iter().map(|i| f.inputs[i].0.clone()).collect(),
            kept,
        }
    }

    /// How many words the lifted code returns.
    fn results(&self) -> usize {
        self.kept.len().max(1)
    }

    /// Which of them the clean signature keeps.
    fn positions(&self) -> Vec<usize> {
        let kept = self.kept.iter().enumerate().filter(|(_, k)| **k);
        kept.map(|(n, _)| n).collect()
    }
}

/// The inputs of `f` that it only returns unchanged, where `kept` keeps no
/// result.
fn passed_through(f: &Function, kept: &[bool]) -> Vec<usize> {
    use crate::ir::{Exit, Value};
    let count = f.inputs.len();
    // How often each input is used for anything else.
    let mut used = vec![0usize; count];
    let mut note = |v: &Value| {
        if let Value::Slot(n) = *v
            && n < count
        {
            used[n] += 1;
        }
    };
    let mut work = vec![&f.body];
    while let Some(b) = work.pop() {
        for op in &b.ops {
            op.clone().map_values(&mut |v| {
                note(&v);
                v
            });
        }
        match &b.exit {
            Exit::Join {
                condition,
                yes,
                no,
                next,
            } => {
                note(condition);
                work.extend([&**yes, &**no, &**next]);
            }
            Exit::Branch { condition, yes, no } => {
                note(condition);
                work.extend([&**yes, &**no]);
            }
            Exit::Loop { initial, body } => {
                initial.iter().for_each(&mut note);
                work.push(body);
            }
            Exit::Yield(values) | Exit::Continue(values) => values.iter().for_each(&mut note),
            Exit::Call {
                target,
                arguments,
                next,
            }
            | Exit::CallMany {
                target,
                arguments,
                next,
                ..
            } => {
                note(target);
                arguments.iter().for_each(&mut note);
                work.push(next);
            }
            Exit::TailCall {
                target,
                arguments,
                pointer,
            } => {
                note(target);
                arguments.iter().for_each(&mut note);
                pointer.iter().for_each(&mut note);
            }
            Exit::ReturnWithStack { value, pointer } => {
                note(value);
                note(pointer);
            }
            Exit::Return(value) => note(value),
            Exit::ReturnMany { values, pointer } => {
                pointer.iter().for_each(&mut note);
                // A result that a caller reads is a use.
                let read = values
                    .iter()
                    .enumerate()
                    .filter(|(n, _)| kept.get(*n) != Some(&false));
                read.for_each(|(_, v)| note(v));
            }
        }
    }
    (0..count).filter(|&n| used[n] == 0).collect()
}

/// A placeholder that runs the lifted code.
pub(super) struct Placeholder {
    /// The body of the clean function.
    pub block: syn::Block,
    /// The function of the replay's lifted crate that its lifted callers call.
    pub lifted: syn::ItemFn,
}

/// The placeholder of `entry`, which `f` binds and `raw` lifts. `handle` tells
/// a type that holds one word. An error says why it is left to do.
pub(super) fn placeholder(
    entry: u32,
    f: &Owned,
    raw: &syn::ItemFn,
    frame: Option<&Frame>,
    handle: &dyn Fn(&str) -> bool,
) -> Result<Placeholder, String> {
    let frame = frame.ok_or("its lifted code is not known")?;
    if let Some(name) = &frame.other {
        return Err(format!("its lifted code takes `{name}`, which is no word"));
    }
    if matches!(f.answer, Answer::Index { .. } | Answer::Object { .. }) {
        return Err("it returns an object".into());
    }
    // The words that the clean parameters hold, by their lifted names.
    let mut words = std::collections::BTreeMap::new();
    for (name, ty) in &f.inputs[f.owners..] {
        let lifted: Vec<&str> = super::tree::lifted_inputs(f, name).collect();
        let made = match lifted.len() {
            2 if ty == "u64" => Ok(vec![
                format!("{name} as u32"),
                format!("({name} >> 32) as u32"),
            ]),
            1 => word(name, ty, handle).map(|w| vec![w]),
            _ => continue,
        };
        for (n, lifted) in lifted.iter().enumerate() {
            let one = made.as_ref().map(|w| w[n].clone()).map_err(Clone::clone);
            words.insert(lifted.to_string(), one);
        }
    }
    let mut arguments = Vec::new();
    for input in &frame.inputs {
        // A register that it saves and restores: nothing that the caller
        // reads depends on it, so both sides hand over nothing.
        if frame.passed.contains(input) {
            arguments.push("0".to_owned());
            continue;
        }
        match words.get(input) {
            Some(Ok(word)) => arguments.push(word.clone()),
            Some(Err(why)) => return Err(why.clone()),
            None => {
                return Err(format!(
                    "its lifted code reads `{input}`, which no parameter holds"
                ));
            }
        }
    }
    let positions = frame.positions();
    if f.results.len() > positions.len() {
        return Err("it returns more than its lifted code keeps".into());
    }
    let parts = &positions[positions.len() - f.results.len()..];
    let mut results = Vec::new();
    for (ty, at) in f.results.iter().zip(parts) {
        results.push(result(&format!("words[{at}]"), ty, handle)?);
    }
    let count = frame.results();
    let call = format!(
        "Unfinished::call::<{count}>({entry:#010x}, &[{}])",
        arguments.join(", ")
    );
    let value = match &results[..] {
        [] => "()".to_owned(),
        [one] => one.clone(),
        all => format!("({})", all.join(", ")),
    };
    let value = if f.stops {
        format!("Ok({value})")
    } else {
        value
    };
    let source = match results.is_empty() {
        true => format!("{{ {call}; {value} }}"),
        false => format!("{{ let words = {call}; {value} }}"),
    };
    let block =
        syn::parse_str(&source).map_err(|e| format!("cannot parse its placeholder: {e}"))?;
    let lifted = lifted(entry, raw, frame)?;
    Ok(Placeholder { block, lifted })
}

/// The word that a parameter of this type holds.
fn word(name: &str, ty: &str, handle: &dyn Fn(&str) -> bool) -> Result<String, String> {
    let place = |inner: &str, at: &str| match inner.contains("dyn ") {
        true => Err(format!("a parameter of type {ty}")),
        false => Ok(at.to_owned()),
    };
    if let Some(inner) = ty
        .strip_prefix("Option<&mut ")
        .and_then(|t| t.strip_suffix('>'))
    {
        return place(
            inner,
            &format!("{name}.as_deref().map_or(0, |x| Unfinished::place(x))"),
        );
    }
    if let Some(inner) = ty
        .strip_prefix("Option<&")
        .and_then(|t| t.strip_suffix('>'))
    {
        return place(
            inner,
            &format!("{name}.map_or(0, |x| Unfinished::place(x))"),
        );
    }
    if let Some(inner) = ty.strip_prefix("&mut ") {
        return place(inner, &format!("Unfinished::place(&*{name})"));
    }
    if let Some(inner) = ty.strip_prefix('&') {
        return place(inner, &format!("Unfinished::place({name})"));
    }
    Ok(match ty {
        "u32" => name.to_owned(),
        "u8" | "u16" | "bool" => format!("u32::from({name})"),
        "i8" | "i16" | "i32" => format!("{name} as u32"),
        "f32" => format!("{name}.to_bits()"),
        ty if handle(ty) => format!("{name}.0"),
        ty => return Err(format!("a parameter of type {ty}")),
    })
}

/// A result of this type from a word that the lifted code returns.
fn result(word: &str, ty: &str, handle: &dyn Fn(&str) -> bool) -> Result<String, String> {
    Ok(match ty {
        "u32" => word.to_owned(),
        "u8" | "u16" | "i8" | "i16" | "i32" => format!("{word} as {ty}"),
        "bool" => format!("{word} as u8 != 0"),
        "f32" => format!("f32::from_bits({word})"),
        ty if handle(ty) => format!("{ty}({word})"),
        ty => return Err(format!("a result of type {ty}")),
    })
}

/// The function of the replay's lifted crate for `entry`: it has the
/// signature of `raw` and calls the recorder with the words of the frame.
fn lifted(entry: u32, raw: &syn::ItemFn, frame: &Frame) -> Result<syn::ItemFn, String> {
    let mut f = super::emit::concrete(raw.clone());
    let mut words = std::collections::BTreeMap::new();
    for input in &f.sig.inputs {
        let syn::FnArg::Typed(t) = input else {
            continue;
        };
        let name = text(&t.pat);
        let word = match text(&t.ty).as_str() {
            "u32" => name.clone(),
            "u8" | "u16" | "bool" => format!("u32::from({name})"),
            "i8" | "i16" | "i32" => format!("{name} as u32"),
            _ => continue,
        };
        words.insert(name, word);
    }
    // As the placeholder: what is only handed back is no word of the caller.
    let word = |i: &String| match frame.passed.contains(i) {
        true => Some("0"),
        false => words.get(i).map(String::as_str),
    };
    let arguments: Option<Vec<&str>> = frame.inputs.iter().map(word).collect();
    let arguments = arguments.ok_or("its lifted callers do not hand over every word")?;
    // What the lifted body returns: its kept words, perhaps in a `Result`.
    let output = match &f.sig.output {
        syn::ReturnType::Default => None,
        syn::ReturnType::Type(_, ty) => Some(&**ty),
    };
    let (inner, fallible) = match output {
        Some(syn::Type::Path(p)) if p.path.segments.last().is_some_and(|s| s.ident == "Result") => {
            let syn::PathArguments::AngleBracketed(a) = &p.path.segments.last().unwrap().arguments
            else {
                return Err("its lifted code returns an unknown result".into());
            };
            match a.args.first() {
                Some(syn::GenericArgument::Type(t)) => (Some(t.clone()), true),
                _ => return Err("its lifted code returns an unknown result".into()),
            }
        }
        other => (other.cloned(), false),
    };
    let types: Vec<String> = match &inner {
        None => Vec::new(),
        Some(syn::Type::Tuple(t)) => t.elems.iter().map(text).collect(),
        Some(t) => vec![text(t)],
    };
    let positions = frame.positions();
    if !types.is_empty() && types.len() != positions.len() {
        return Err("its lifted code returns other words than it keeps".into());
    }
    let mut values = Vec::new();
    for (ty, at) in types.iter().zip(&positions) {
        values.push(match ty.as_str() {
            "u32" => format!("words[{at}]"),
            "u8" | "u16" | "i8" | "i16" | "i32" => format!("words[{at}] as {ty}"),
            _ => return Err(format!("its lifted code returns a {ty}")),
        });
    }
    let value = match &values[..] {
        [] => "()".to_owned(),
        [one] => one.clone(),
        all => format!("({})", all.join(", ")),
    };
    let value = if fallible {
        format!("Ok({value})")
    } else {
        value
    };
    let count = frame.results();
    let source = format!(
        "{{ let __oxidise_call = crate::replay_limit::enter(); let mut words = [0u32; {count}]; crate::unfinished({entry:#010x}, &[{}], &mut words); {value} }}",
        arguments.join(", ")
    );
    let block =
        syn::parse_str(&source).map_err(|e| format!("cannot parse its lifted stand-in: {e}"))?;
    f.block = Box::new(block);
    Ok(f)
}

/// Declared signatures for functions whose symbol is only a decorated C
/// name, such as the library's `_SetEvent@4`, `@D3DDevice_SetRenderState_Simple@8`
/// or `_strncpy`, which the signature table cannot read. The decoration says
/// the calling convention and, but for `__cdecl`, how many bytes of arguments
/// it takes; for `__cdecl`, the stack words the lifted code reads say it. Each
/// argument and the result is a word: nothing says more, and a word is what
/// the lifted code takes and leaves in EAX. Only the bridge uses them: its
/// callers call the function through this signature and its placeholder runs
/// its lifted code.
pub(super) fn decorated<'a>(
    functions: impl IntoIterator<Item = (u32, &'a str, &'a Function)>,
) -> std::collections::BTreeMap<u32, crate::signatures::Contract> {
    let mut rows = String::new();
    for (id, name, f) in functions {
        if let Some(prototype) = prototype(name, f) {
            rows.push_str(&format!("{id:08x}\tdecorated\t{name}\t{prototype}\n"));
        }
    }
    crate::signatures::Table::from_tsv(&rows)
        .map(|t| t.contracts)
        .unwrap_or_default()
}

/// The C prototype that a decorated name stands for, if it is one.
fn prototype(name: &str, f: &Function) -> Option<String> {
    let (convention, plain, bytes) = if let Some(rest) = name.strip_prefix('@') {
        let (plain, bytes) = rest.rsplit_once('@')?;
        ("__fastcall", plain, Some(bytes.parse::<u32>().ok()?))
    } else if let Some(rest) = name.strip_prefix('_') {
        match rest.rsplit_once('@') {
            Some((plain, bytes)) => ("__stdcall", plain, Some(bytes.parse::<u32>().ok()?)),
            None => ("__cdecl", rest, None),
        }
    } else {
        return None;
    };
    // `__CIacos` and its kind take and leave their value on the x87 stack.
    let identifier = |s: &str| {
        s.chars()
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
            && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    };
    if !identifier(plain) || plain.starts_with("_CI") {
        return None;
    }
    let words = match bytes {
        Some(bytes) if bytes % 4 == 0 => bytes / 4,
        Some(_) => return None,
        None => (f.inputs.iter())
            .filter_map(|(input, _)| input.strip_prefix("arg_")?.parse::<u32>().ok())
            .max()
            .unwrap_or(0),
    };
    let parameters = match words {
        0 => "void".to_owned(),
        n => vec!["unsigned int"; n as usize].join(", "),
    };
    Some(format!("unsigned int {convention} {plain}({parameters})"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_parameter_becomes_the_word_that_the_lifted_code_takes() {
        let handle = |ty: &str| ty == "TagHandle";
        for (ty, want) in [
            ("u32", "x"),
            ("u16", "u32::from(x)"),
            ("bool", "u32::from(x)"),
            ("i16", "x as u32"),
            ("f32", "x.to_bits()"),
            ("TagHandle", "x.0"),
            ("&Door", "Unfinished::place(x)"),
            ("&mut Door", "Unfinished::place(&*x)"),
            ("&[u8]", "Unfinished::place(x)"),
            ("Option<&Door>", "x.map_or(0, |x| Unfinished::place(x))"),
            (
                "Option<&mut Door>",
                "x.as_deref().map_or(0, |x| Unfinished::place(x))",
            ),
        ] {
            assert_eq!(word("x", ty, &handle).as_deref(), Ok(want), "{ty}");
        }
        for ty in ["&dyn DoorMethods", "Option<usize>", "DoorState"] {
            assert_eq!(
                word("x", ty, &handle),
                Err(format!("a parameter of type {ty}"))
            );
        }
    }

    #[test]
    fn a_register_only_handed_back_unread_is_passed_through() {
        use crate::ir::{Block, Exit, Value};
        let inputs = ["ecx", "ebx", "esi"]
            .map(|n| (n.to_owned(), Type::U32))
            .to_vec();
        // ecx and ebx come back as they were, esi also goes to a call.
        let f = Function {
            inputs,
            body: Block {
                ops: vec![],
                exit: Exit::Call {
                    target: Value::Literal(Type::U32, 0x1000),
                    arguments: vec![Value::Slot(2)],
                    next: Box::new(Block {
                        ops: vec![],
                        exit: Exit::ReturnMany {
                            values: vec![Value::Slot(0), Value::Slot(1), Value::Slot(2)],
                            pointer: None,
                        },
                    }),
                },
            },
        };
        assert_eq!(passed_through(&f, &[true, false, false]), [1]);
        assert_eq!(
            passed_through(&f, &[true, true, false]),
            Vec::<usize>::new()
        );
        let frame = Frame::new(&f, vec![true, false, false]);
        assert_eq!(frame.passed, ["ebx".to_owned()].into());
    }

    #[test]
    fn each_word_that_the_lifted_code_returns_becomes_a_result() {
        let handle = |ty: &str| ty == "TagHandle";
        for (ty, value) in [
            ("u32", "w"),
            ("i32", "w as i32"),
            ("bool", "w as u8 != 0"),
            ("f32", "f32::from_bits(w)"),
            ("TagHandle", "TagHandle(w)"),
        ] {
            assert_eq!(result("w", ty, &handle).as_deref(), Ok(value), "{ty}");
        }
        assert!(result("w", "u64", &handle).is_err());
    }

    #[test]
    fn a_decorated_name_gives_a_signature_of_words() {
        let f = |inputs: &[&str]| Function {
            inputs: inputs.iter().map(|n| (n.to_string(), Type::U32)).collect(),
            body: crate::ir::Block {
                ops: vec![],
                exit: crate::ir::Exit::Return(crate::ir::Value::Literal(Type::U32, 0)),
            },
        };
        for (name, inputs, want) in [
            (
                "_SetEvent@4",
                &["arg_1"][..],
                Some("unsigned int __stdcall SetEvent(unsigned int)"),
            ),
            (
                "_SwitchToThread@0",
                &[],
                Some("unsigned int __stdcall SwitchToThread(void)"),
            ),
            (
                "@D3DDevice_SetRenderState_Simple@8",
                &["ecx", "edx"],
                Some(
                    "unsigned int __fastcall D3DDevice_SetRenderState_Simple(unsigned int, unsigned int)",
                ),
            ),
            (
                "_strncpy",
                &["ebx", "arg_1", "arg_3"],
                Some("unsigned int __cdecl strncpy(unsigned int, unsigned int, unsigned int)"),
            ),
            ("__time64", &[], Some("unsigned int __cdecl _time64(void)")),
            ("__CIacos", &[], None),
            ("_odd@6", &[], None),
            ("?evaluate@c_function_definition@@QBEMMM@Z", &[], None),
            ("plain", &[], None),
        ] {
            assert_eq!(prototype(name, &f(inputs)).as_deref(), want, "{name}");
        }
    }

    #[test]
    fn a_decorated_signature_places_its_words() {
        use crate::signatures::{Place, Shape};
        let f = |inputs: &[&str]| Function {
            inputs: inputs.iter().map(|n| (n.to_string(), Type::U32)).collect(),
            body: crate::ir::Block {
                ops: vec![],
                exit: crate::ir::Exit::Return(crate::ir::Value::Literal(Type::U32, 0)),
            },
        };
        let (a, b, c) = (f(&["arg_1", "arg_2"]), f(&["ecx", "edx", "arg_1"]), f(&[]));
        let contracts = decorated([
            (1, "_WaitForSingleObject@8", &a),
            (2, "@OHCD_fQueueControlTransfer@12", &b),
            (3, "__CIpow", &c),
        ]);
        assert_eq!(contracts.keys().copied().collect::<Vec<_>>(), [1, 2]);
        let places = |id| {
            (contracts[&id].parameters.iter())
                .map(|p| p.place.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(places(1), [Place::Stack(0), Place::Stack(0)]);
        assert_eq!(
            places(2),
            [Place::Register(1), Place::Register(2), Place::Stack(0)]
        );
        assert!(matches!(
            contracts[&1].result,
            Shape::Integer {
                bits: 32,
                signed: false
            }
        ));
        assert!(!contracts[&1].variadic);
    }
}

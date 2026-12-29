//! What a pointer input points at when no table gives it an object: the
//! element that its C signature names. A pointer to one number becomes a
//! reference to that number, and one that is read beyond its first element
//! becomes a slice of them. Every other pointer keeps the reason it has no
//! element type, so the refusal says which.
use super::super::super::lift::INPUTS;
use crate::signatures::{Contract, Kind, Place, Table, Type, parse};
use std::collections::BTreeMap;

/// The element behind a pointer input, by its signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in super::super) enum Pointee {
    /// Numbers of this Rust type.
    Scalar(String),
    /// Nothing, until its uses say what.
    Void,
    /// The input is no pointer.
    Value,
    /// Why the signature names no element that a reference can hold.
    Untyped(String),
}

/// The pointee of every pointer input of every function with a signature, by
/// the lifted name of the input.
pub(in super::super) fn from_signatures(table: &Table) -> BTreeMap<(u32, String), Pointee> {
    let mut out = BTreeMap::new();
    for (&id, contract) in &table.contracts {
        for (name, pointee) in of_contract(contract) {
            out.insert((id, name), pointee);
        }
    }
    out
}

/// The pointer inputs of one function. Nothing when the declared parameters
/// and the placed ones cannot be matched one to one, since then which is
/// which is not certain.
fn of_contract(contract: &Contract) -> Vec<(String, Pointee)> {
    let Ok(signature) = parse(&contract.text) else {
        return Vec::new();
    };
    let this = contract.class.is_some()
        && contract
            .parameters
            .first()
            .is_some_and(|p| p.name == "this");
    if contract.variadic
        || contract.parameters.len() - usize::from(this) != signature.parameters.len()
    {
        return Vec::new();
    }
    let names = lifted_names(contract);
    let declared = names.into_iter().skip(usize::from(this));
    let mut out = Vec::new();
    for (name, ty) in declared.zip(&signature.parameters) {
        if let Some(name) = name {
            out.push((name, pointee(ty)));
        }
    }
    out
}

/// The lifted name of each parameter: its register, or the stack word it
/// starts at, counted from one in order. Nothing after a record of unknown
/// size has a known word.
fn lifted_names(contract: &Contract) -> Vec<Option<String>> {
    let mut next = Some(1);
    let mut out = Vec::new();
    for p in &contract.parameters {
        let name = match p.place {
            Place::Register(n) => Some(INPUTS[n].to_owned()),
            Place::Stack(_) => {
                let at = next;
                next = next.zip(p.shape.words()).map(|(at, words)| at + words);
                at.filter(|_| p.shape.words().is_some())
                    .map(|at| format!("arg_{at}"))
            }
        };
        out.push(name);
    }
    out
}

/// What a pointer or reference type leads to.
fn pointee(ty: &Type) -> Pointee {
    let Type::Pointer { to, .. } = ty else {
        return Pointee::Value;
    };
    match &**to {
        Type::Float => Pointee::Scalar("f32".into()),
        Type::Double => Pointee::Scalar("f64".into()),
        Type::Bool => Pointee::Scalar("bool".into()),
        Type::Integer { wide: true, .. } => Pointee::Scalar("u16".into()),
        Type::Integer { bits, signed, .. } => {
            let sign = if *signed { 'i' } else { 'u' };
            Pointee::Scalar(format!("{sign}{bits}"))
        }
        Type::Void => Pointee::Void,
        Type::Pointer { .. } => Pointee::Untyped("points at a pointer, by its signature".into()),
        Type::Named(Kind::Enum, path) => {
            Pointee::Untyped(format!("points at the enum {path}, which has no Rust type"))
        }
        Type::Named(_, path) => {
            Pointee::Untyped(format!("points at {path}, which no table gives fields"))
        }
        Type::Array(..) => Pointee::Untyped("points at a C array, by its signature".into()),
        Type::Function => Pointee::Untyped("points at a function, by its signature".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The pointee of each parameter of a signature, by lifted name.
    fn pointees(text: &str) -> Vec<(String, Pointee)> {
        let table = Table::from_tsv(&format!("00000001\tunit\t?f@@\t{text}\n")).unwrap();
        of_contract(&table.contracts[&1])
    }

    fn scalar(name: &str, ty: &str) -> (String, Pointee) {
        (name.into(), Pointee::Scalar(ty.into()))
    }

    #[test]
    fn each_c_number_has_its_rust_type() {
        let cases = [
            ("float *", "f32"),
            ("double *", "f64"),
            ("bool *", "bool"),
            ("char *", "i8"),
            ("unsigned char *", "u8"),
            ("short *", "i16"),
            ("unsigned short *", "u16"),
            ("wchar_t *", "u16"),
            ("long *", "i32"),
            ("unsigned long *", "u32"),
            ("int const *", "i32"),
            ("unsigned int &", "u32"),
            ("__int64 *", "i64"),
            ("unsigned __int64 *", "u64"),
        ];
        for (c, rust) in cases {
            let text = format!("void __stdcall f({c})");
            assert_eq!(pointees(&text), [scalar("arg_1", rust)], "{c}");
        }
    }

    #[test]
    fn a_pointer_without_a_number_says_why() {
        for c in ["void *", "void const *"] {
            let text = format!("void __stdcall f({c})");
            assert_eq!(pointees(&text), [("arg_1".into(), Pointee::Void)], "{c}");
        }
        let cases = [
            ("char * *", "points at a pointer"),
            ("enum e_mode *", "the enum e_mode"),
            ("struct s_thing *", "s_thing, which no table"),
        ];
        for (c, why) in cases {
            let text = format!("void __stdcall f({c})");
            let [(name, Pointee::Untyped(said))] = &pointees(&text)[..] else {
                panic!("{c}: {:?}", pointees(&text));
            };
            assert_eq!(name, "arg_1");
            assert!(said.contains(why), "{c}: {said}");
        }
    }

    #[test]
    fn each_input_goes_by_where_it_arrives() {
        // A number passed by value is no pointer, and takes its words.
        let text = "void __stdcall rasterizer_get_bloom_values(float *, __int64, float *)";
        let value = ("arg_2".into(), Pointee::Value);
        assert_eq!(
            pointees(text),
            [scalar("arg_1", "f32"), value, scalar("arg_4", "f32")]
        );
        // The object of a method comes first and is no pointee of its own.
        let text = "public: void __thiscall c_thing::get(unsigned long *)";
        assert_eq!(pointees(text), [scalar("arg_1", "u32")]);
        let text = "public: void __stdcall c_thing::get(unsigned long *)";
        assert_eq!(pointees(text), [scalar("arg_2", "u32")]);
        let text = "void __fastcall f(long *, short *, char *)";
        let want = [
            scalar("ecx", "i32"),
            scalar("edx", "i16"),
            scalar("arg_1", "i8"),
        ];
        assert_eq!(pointees(text), want);
        // After a record of unknown size no word is certain.
        let text = "void __stdcall f(struct s_thing, float *)";
        assert_eq!(pointees(text), []);
    }
}

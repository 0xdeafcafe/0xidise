//! Parse the text produced by an MSVC undecorator. Pure text to data, with no
//! knowledge of layouts, sizes or the binary.

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Convention {
    Cdecl,
    Stdcall,
    Thiscall,
    Fastcall,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Struct,
    Union,
    Class,
    Enum,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Type {
    Void,
    Bool,
    /// Wide characters are unsigned 16-bit integers with `wide` set.
    Integer {
        bits: u8,
        signed: bool,
        wide: bool,
    },
    Float,
    Double,
    /// The path keeps enclosing types and template arguments.
    Named(Kind, String),
    /// A reference has the same representation as a pointer.
    Pointer {
        to: Box<Type>,
        constant: bool,
        reference: bool,
    },
    Array(Box<Type>, u32),
    /// Only useful behind a pointer.
    Function,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Name {
    Plain(String),
    Constructor,
    Destructor,
    /// The operator's spelling, such as `=`, `new` or `()`.
    Operator(String),
    /// A user-defined conversion.
    Conversion(Type),
    /// A compiler helper, such as `scalar deleting dtor`.
    Helper(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub convention: Convention,
    /// Absent for constructors, destructors and conversions.
    pub result: Option<Type>,
    /// Enclosing class, including any outer scopes.
    pub class: Option<String>,
    /// Enclosing namespace of a function that belongs to no class.
    pub namespace: Option<String>,
    pub name: Name,
    pub parameters: Vec<Type>,
    pub variadic: bool,
    pub constant: bool,
    pub is_static: bool,
    pub is_virtual: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Token {
    Word(String),
    Quoted(String),
    Scope,
    Dots,
    Mark(char),
}

fn tokens(text: &str) -> Result<Vec<Token>, String> {
    let word = |c: char| c == '_' || c == '$' || c.is_ascii_alphanumeric();
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        if c.is_whitespace() {
            rest = &rest[c.len_utf8()..];
        } else if word(c) {
            let end = rest.find(|c| !word(c)).unwrap_or(rest.len());
            out.push(Token::Word(rest[..end].into()));
            rest = &rest[end..];
        } else if let Some(tail) = rest.strip_prefix("::") {
            out.push(Token::Scope);
            rest = tail;
        } else if let Some(tail) = rest.strip_prefix("...") {
            out.push(Token::Dots);
            rest = tail;
        } else if let Some(tail) = rest.strip_prefix('`') {
            // Quotes can nest in names of locals and thunks.
            let mut depth = 1;
            let end = tail
                .char_indices()
                .find(|&(_, c)| {
                    depth += i32::from(c == '`') - i32::from(c == '\'');
                    depth == 0
                })
                .ok_or("unterminated quoted name")?
                .0;
            out.push(Token::Quoted(tail[..end].into()));
            rest = &tail[end + 1..];
        } else if c.is_ascii_punctuation() {
            out.push(Token::Mark(c));
            rest = &rest[1..];
        } else {
            return Err(format!("unexpected character {c:?}"));
        }
    }
    Ok(out)
}

struct Parser {
    tokens: Vec<Token>,
    at: usize,
}

/// Parse one demangled function signature.
pub fn parse(text: &str) -> Result<Signature, String> {
    let mut p = Parser {
        tokens: tokens(text)?,
        at: 0,
    };
    let s = p.signature()?;
    if p.at != p.tokens.len() {
        return Err("unexpected text after the signature".into());
    }
    Ok(s)
}

impl Parser {
    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.at)
    }

    fn mark(&mut self, c: char) -> bool {
        let hit = self.peek() == Some(&Token::Mark(c));
        self.at += usize::from(hit);
        hit
    }

    fn word(&mut self, word: &str) -> bool {
        let hit = matches!(self.peek(), Some(Token::Word(w)) if w == word);
        self.at += usize::from(hit);
        hit
    }

    fn expect(&mut self, c: char) -> Result<(), String> {
        self.mark(c)
            .then_some(())
            .ok_or_else(|| format!("expected {c:?} at token {}", self.at))
    }

    fn convention(&mut self) -> Option<Convention> {
        let Some(Token::Word(w)) = self.peek() else {
            return None;
        };
        let c = match w.as_str() {
            "__cdecl" => Convention::Cdecl,
            "__stdcall" => Convention::Stdcall,
            "__thiscall" => Convention::Thiscall,
            "__fastcall" => Convention::Fastcall,
            _ => return None,
        };
        self.at += 1;
        Some(c)
    }

    fn signature(&mut self) -> Result<Signature, String> {
        let member = ["public", "protected", "private"]
            .into_iter()
            .any(|access| self.word(access));
        if member {
            self.expect(':')?;
        }
        let is_static = self.word("static");
        let is_virtual = self.word("virtual");
        let mut returns_function = false;
        let (result, convention) = match self.convention() {
            Some(c) => (None, c),
            None => {
                let ty = self.ty()?;
                if self.mark('(') {
                    self.convention();
                    self.expect('*')?;
                    returns_function = true;
                }
                let c = self.convention().ok_or("missing calling convention")?;
                (Some(ty), c)
            }
        };
        // The undecorator gives every member an access, and nothing else.
        let (class, namespace, name) = match self.declarator()? {
            (scope, name) if member || convention == Convention::Thiscall => (scope, None, name),
            (scope, name) => (None, scope, name),
        };
        self.expect('(')?;
        let (parameters, variadic) = self.parameters()?;
        let constant = self.word("const");
        let result = if returns_function {
            self.expect(')')?;
            self.expect('(')?;
            self.parameters()?;
            Some(Type::Pointer {
                to: Box::new(Type::Function),
                constant: false,
                reference: false,
            })
        } else {
            result
        };
        Ok(Signature {
            convention,
            result,
            class,
            namespace,
            name,
            parameters,
            variadic,
            constant,
            is_static,
            is_virtual,
        })
    }

    /// The opening parenthesis has been consumed.
    fn parameters(&mut self) -> Result<(Vec<Type>, bool), String> {
        let mut out = Vec::new();
        if self.mark(')') {
            return Ok((out, false));
        }
        loop {
            if self.peek() == Some(&Token::Dots) {
                self.at += 1;
                self.expect(')')?;
                return Ok((out, true));
            }
            let ty = self.ty()?;
            if ty == Type::Void {
                self.expect(')')?;
                return if out.is_empty() {
                    Ok((out, false))
                } else {
                    Err("void parameter".into())
                };
            }
            out.push(ty);
            if self.mark(')') {
                return Ok((out, false));
            }
            self.expect(',')?;
        }
    }

    /// Balanced template arguments, with spacing only where words would join.
    fn template(&mut self) -> Result<String, String> {
        let mut out = String::new();
        let mut depth = 0;
        while let Some(token) = self.peek().cloned() {
            self.at += 1;
            match token {
                Token::Mark(c) => {
                    out.push(c);
                    depth += i32::from(c == '<') - i32::from(c == '>');
                    if depth == 0 {
                        return Ok(out);
                    }
                }
                Token::Word(w) => {
                    if out.ends_with(|c: char| c == '_' || c.is_ascii_alphanumeric()) {
                        out.push(' ');
                    }
                    out.push_str(&w);
                }
                Token::Quoted(w) => out.push_str(&w),
                Token::Scope => out.push_str("::"),
                Token::Dots => out.push_str("..."),
            }
        }
        Err("unterminated template".into())
    }

    fn component(&mut self) -> Result<String, String> {
        let mut name = match self.peek() {
            Some(Token::Word(w) | Token::Quoted(w)) => w.clone(),
            _ => return Err(format!("expected a name at token {}", self.at)),
        };
        self.at += 1;
        if self.peek() == Some(&Token::Mark('<')) {
            name.push_str(&self.template()?);
        }
        Ok(name)
    }

    fn path(&mut self) -> Result<String, String> {
        let mut path = self.component()?;
        while self.peek() == Some(&Token::Scope) {
            self.at += 1;
            path.push_str("::");
            path.push_str(&self.component()?);
        }
        Ok(path)
    }

    fn declarator(&mut self) -> Result<(Option<String>, Name), String> {
        let mut scopes = Vec::<String>::new();
        let name = loop {
            if self.mark('~') {
                self.component()?;
                break Name::Destructor;
            }
            if self.word("operator") {
                break self.operator()?;
            }
            if let Some(Token::Quoted(name)) = self.peek().cloned()
                && self.tokens.get(self.at + 1) != Some(&Token::Scope)
            {
                self.at += 1;
                break Name::Helper(name);
            }
            let name = self.component()?;
            if self.peek() == Some(&Token::Scope) {
                self.at += 1;
                scopes.push(name);
                continue;
            }
            let constructor = scopes
                .last()
                .is_some_and(|s| *s == name || s.split('<').next() == Some(&name));
            break if constructor {
                Name::Constructor
            } else {
                Name::Plain(name)
            };
        };
        Ok(((!scopes.is_empty()).then(|| scopes.join("::")), name))
    }

    fn operator(&mut self) -> Result<Name, String> {
        // operator() is the only spelling containing a parenthesis.
        if self.mark('(') {
            self.expect(')')?;
            return Ok(Name::Operator("()".into()));
        }
        let mut text = String::new();
        while let Some(&Token::Mark(c)) = self.peek()
            && c != '('
        {
            text.push(c);
            self.at += 1;
        }
        if !text.is_empty() {
            return Ok(Name::Operator(text));
        }
        for word in ["new", "delete"] {
            if self.word(word) {
                text.push_str(word);
                if self.mark('[') {
                    self.expect(']')?;
                    text.push_str("[]");
                }
                return Ok(Name::Operator(text));
            }
        }
        self.ty().map(Name::Conversion)
    }

    fn ty(&mut self) -> Result<Type, String> {
        let mut constant = false;
        while self.word("const") || self.word("volatile") {
            constant = true;
        }
        let mut ty = self.base()?;
        loop {
            if self.word("const") {
                constant = true;
            } else if self.word("volatile") || self.word("__restrict") {
                continue;
            } else if self.peek() == Some(&Token::Mark('*'))
                || self.peek() == Some(&Token::Mark('&'))
            {
                let reference = self.mark('&');
                if !reference {
                    self.mark('*');
                }
                ty = Type::Pointer {
                    to: Box::new(ty),
                    constant,
                    reference,
                };
                constant = false;
            } else if self.nested_pointer() {
                ty = self.pointer_declarator(ty, constant)?;
                constant = false;
            } else {
                return Ok(ty);
            }
        }
    }

    // Distinguish `T (*)(...)` and `T (&)[n]` from the parameter list that
    // follows a conversion operator.
    fn nested_pointer(&self) -> bool {
        if self.peek() != Some(&Token::Mark('(')) {
            return false;
        }
        let mut at = self.at + 1;
        // A convention or, for member pointers, a class precedes the asterisk.
        while matches!(self.tokens.get(at), Some(Token::Word(_) | Token::Scope)) {
            at += 1;
        }
        let first = self.tokens.get(self.at + 1);
        let parameter = matches!(first, Some(Token::Word(w)) if
            matches!(w.as_str(), "struct" | "class" | "union" | "enum" | "void" | "char"));
        // `T (*__stdcall name(...))(...)` declares a function returning a pointer.
        let declares =
            matches!(self.tokens.get(at + 1), Some(Token::Word(w)) if w.starts_with("__"));
        !parameter && !declares && matches!(self.tokens.get(at), Some(Token::Mark('*' | '&')))
    }

    fn pointer_declarator(&mut self, element: Type, constant: bool) -> Result<Type, String> {
        self.expect('(')?;
        while matches!(self.peek(), Some(Token::Word(_) | Token::Scope)) {
            self.at += 1;
        }
        let reference = self.mark('&');
        if !reference {
            self.expect('*')?;
        }
        // Function pointers can themselves be passed by address.
        let mut extra = Vec::new();
        loop {
            if self.mark('*') {
                extra.push(false);
            } else if self.mark('&') {
                extra.push(true);
            } else if !self.word("const") {
                break;
            }
        }
        self.expect(')')?;
        let target = if self.mark('(') {
            self.parameters()?;
            self.word("const");
            Type::Function
        } else {
            let mut lengths = Vec::new();
            while self.mark('[') {
                let Some(Token::Word(n)) = self.peek() else {
                    return Err("missing array length".into());
                };
                lengths.push(n.parse().map_err(|_| "invalid array length")?);
                self.at += 1;
                self.expect(']')?;
            }
            if lengths.is_empty() {
                return Err("expected a function or array".into());
            }
            lengths
                .into_iter()
                .rev()
                .fold(element, |t, n| Type::Array(Box::new(t), n))
        };
        let target = Type::Pointer {
            to: Box::new(target),
            constant,
            reference,
        };
        Ok(extra
            .into_iter()
            .fold(target, |to, reference| Type::Pointer {
                to: Box::new(to),
                constant: false,
                reference,
            }))
    }

    fn base(&mut self) -> Result<Type, String> {
        for (word, kind) in [
            ("struct", Kind::Struct),
            ("union", Kind::Union),
            ("class", Kind::Class),
            ("enum", Kind::Enum),
        ] {
            if self.word(word) {
                return Ok(Type::Named(kind, self.path()?));
            }
        }
        for (word, ty) in [
            ("void", Type::Void),
            ("bool", Type::Bool),
            ("float", Type::Float),
            ("double", Type::Double),
        ] {
            if self.word(word) {
                return Ok(ty);
            }
        }
        if self.word("wchar_t") {
            return Ok(Type::Integer {
                bits: 16,
                signed: false,
                wide: true,
            });
        }
        let unsigned = self.word("unsigned");
        let signed = self.word("signed");
        let bits = if self.word("char") {
            8
        } else if self.word("short") {
            self.word("int");
            16
        } else if self.word("__int64") {
            64
        } else if self.word("long") {
            if self.word("double") {
                return Ok(Type::Double);
            }
            let long = self.word("long");
            self.word("int");
            if long { 64 } else { 32 }
        } else if self.word("int") || unsigned || signed {
            32
        } else {
            return Err(format!("unknown type at token {}", self.at));
        };
        Ok(Type::Integer {
            bits,
            signed: !unsigned,
            wide: false,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pointer(to: Type, constant: bool, reference: bool) -> Type {
        Type::Pointer {
            to: Box::new(to),
            constant,
            reference,
        }
    }

    fn int(bits: u8, signed: bool) -> Type {
        Type::Integer {
            bits,
            signed,
            wide: false,
        }
    }

    #[test]
    fn free_functions_keep_pointers_and_constness() {
        let s = parse("bool __stdcall label_matches(char const *, float, long *)").unwrap();
        assert_eq!(s.convention, Convention::Stdcall);
        assert_eq!(s.result, Some(Type::Bool));
        assert_eq!(s.name, Name::Plain("label_matches".into()));
        assert_eq!(
            s.parameters,
            [
                pointer(int(8, true), true, false),
                Type::Float,
                pointer(int(32, true), false, false)
            ]
        );
        assert!(s.class.is_none() && !s.variadic && !s.constant);
    }

    #[test]
    fn members_keep_class_access_and_qualifiers() {
        let s = parse(
            "public: virtual void __thiscall c_outer::c_shape::paint(struct s_point const &, union u_colour &, enum e_gloss) const",
        )
        .unwrap();
        assert_eq!(s.class.as_deref(), Some("c_outer::c_shape"));
        assert_eq!(s.convention, Convention::Thiscall);
        assert!(s.constant && s.is_virtual && !s.is_static);
        assert_eq!(
            s.parameters,
            [
                pointer(Type::Named(Kind::Struct, "s_point".into()), true, true),
                pointer(Type::Named(Kind::Union, "u_colour".into()), false, true),
                Type::Named(Kind::Enum, "e_gloss".into()),
            ]
        );
        assert!(
            parse("private: static int __cdecl c_shape::count(void)")
                .unwrap()
                .is_static
        );
    }

    #[test]
    fn special_members_and_operators() {
        let name = |text: &str| {
            let s = parse(text).unwrap();
            (s.name, s.result.is_some())
        };
        assert_eq!(
            name("public: __thiscall c_box::c_box(int)"),
            (Name::Constructor, false)
        );
        assert_eq!(
            name("public: __thiscall c_box<4>::c_box<4>(void)"),
            (Name::Constructor, false)
        );
        assert_eq!(
            name("public: virtual __thiscall c_box::~c_box(void)"),
            (Name::Destructor, false)
        );
        assert_eq!(
            name("public: struct a & __thiscall a::operator=(struct a const &)"),
            (Name::Operator("=".into()), true)
        );
        assert_eq!(
            name("public: static void __cdecl a::operator delete[](void *)"),
            (Name::Operator("delete[]".into()), true)
        );
        assert_eq!(
            name("public: int __thiscall a::operator()(int)"),
            (Name::Operator("()".into()), true)
        );
        assert_eq!(
            name("public: __thiscall a::operator bool(void) const"),
            (Name::Conversion(Type::Bool), false)
        );
        assert_eq!(
            name("public: void * __thiscall a::`scalar deleting dtor'(unsigned int)"),
            (Name::Helper("scalar deleting dtor".into()), true)
        );
    }

    #[test]
    fn templates_callbacks_arrays_and_variadics() {
        let s = parse(
            "public: char const * __cdecl c_text<128>::print(class list<struct a, unsigned int> &, char const *, ...)",
        )
        .unwrap();
        assert!(s.variadic);
        assert_eq!(s.class.as_deref(), Some("c_text<128>"));
        assert_eq!(
            s.parameters[0],
            pointer(
                Type::Named(Kind::Class, "list<struct a,unsigned int>".into()),
                false,
                true
            )
        );
        let s = parse(
            "void __stdcall each(void *, int, void * (__thiscall *)(void *, int), char (&)[256], struct a **)",
        )
        .unwrap();
        assert_eq!(s.parameters.len(), 5);
        assert_eq!(s.parameters[2], pointer(Type::Function, false, false));
        assert_eq!(
            s.parameters[3],
            pointer(Type::Array(Box::new(int(8, true)), 256), false, true)
        );
        let s =
            parse("public: virtual class a * (__stdcall * __thiscall b::loader(void))(struct c *)")
                .unwrap();
        assert_eq!(s.class.as_deref(), Some("b"));
        assert_eq!(s.result, Some(pointer(Type::Function, false, false)));
        assert_eq!(
            parse("unsigned __int64 __stdcall ticks(void)")
                .unwrap()
                .result,
            Some(int(64, false))
        );
    }

    #[test]
    fn malformed_signatures_are_rejected() {
        for text in [
            "",
            "void missing_convention(void)",
            "void __stdcall open(int",
            "void __stdcall odd(mystery)",
            "void __stdcall twice(void)(void)",
            "void __stdcall `lost(void)",
        ] {
            assert!(parse(text).is_err(), "{text}");
        }
    }
}

use super::{common, profiled};

#[test]
fn signed_and_unsigned_division_check_the_full_pair() {
    for (name, operand, tests) in [
        (
            "unsigned-div",
            0xf1,
            r#"
    assert_eq!(ROOT(7,3,0),Ok((2,1)));
    assert_eq!(ROOT(1,2,1),Ok((0x80000000,1)));
    assert_eq!(ROOT(u32::MAX,1,0),Ok((u32::MAX,0)));
    assert_eq!(ROOT(1,0,1),Err(DivideError::ZeroDivisor));
    assert_eq!(ROOT(0,2,2),Err(DivideError::QuotientOverflow));
"#,
        ),
        (
            "signed-div",
            0xf9,
            r#"
    assert_eq!(ROOT((-7i32) as u32,3,u32::MAX),Ok(((-2i32) as u32,u32::MAX)));
    assert_eq!(ROOT(7,(-3i32) as u32,0),Ok(((-2i32) as u32,1)));
    assert_eq!(ROOT(0x80000000,1,u32::MAX),Ok((0x80000000,0)));
    assert_eq!(ROOT(0x80000000,u32::MAX,u32::MAX),Err(DivideError::QuotientOverflow));
    assert_eq!(ROOT(0,u32::MAX,0x80000000),Err(DivideError::QuotientOverflow));
    assert_eq!(ROOT(0,0,0),Err(DivideError::ZeroDivisor));
"#,
        ),
    ] {
        let t = profiled("[target]\nresult='eax-edx'", &[0xf7, operand, 0xc3], &[]);
        let root = &t.graph.functions[&0x1000];
        assert_eq!(root.used_inputs, [0, 1, 2]);
        assert!(root.divides);
        assert!(!root.reads_memory && !root.writes_memory);
        let source = format!(
            "{}\nfn main() {{ {} }}",
            t.source(),
            tests.replace("ROOT", &root.symbol)
        );
        common::compile_and_run(name, &source);
    }
}

#[test]
fn memory_fault_precedes_divide_and_dead_results_still_trap() {
    // DIV [ecx]; xor eax,eax; ret. Neither result is used.
    let t = profiled("", &[0xf7, 0x31, 0x31, 0xc0, 0xc3], &[]);
    let root = &t.graph.functions[&0x1000];
    assert!(root.divides && root.reads_memory && !root.writes_memory);
    let test = r#"
#[derive(Debug,Eq,PartialEq)]
enum Fault { Read, Arithmetic(DivideError) }
impl From<DivideError> for Fault {
    fn from(e:DivideError)->Self { Self::Arithmetic(e) }
}
fn main(){
    let mut calls=0;
    for (input,expected) in [
        (Err(Fault::Read),Err(Fault::Read)),
        (Ok(0),Err(Fault::Arithmetic(DivideError::ZeroDivisor))),
        (Ok(1),Err(Fault::Arithmetic(DivideError::QuotientOverflow))),
        (Ok(2),Ok(0)),
    ] {
        let mut input=Some(input);
        let got=ROOT(0,21,1,|a,w| {
            assert_eq!((a,w),(21,4));
            calls+=1;
            input.take().unwrap()
        });
        assert_eq!(got,expected);
    }
    assert_eq!(calls,4);
}
"#;
    common::compile_and_run(
        "divide-memory",
        &(t.source() + &test.replace("ROOT", &root.symbol)),
    );
}

#[test]
fn linked_division_fault_stops_before_the_callers_store() {
    // call 1020; mov [ecx],eax; ret
    let t = profiled("", &[0xe8, 27, 0, 0, 0, 0x89, 1, 0xc3], &[0xf7, 0xf1, 0xc3]);
    let root = &t.graph.functions[&0x1000];
    assert_eq!(root.used_inputs, [0, 1, 2, 4]);
    assert!(root.divides && root.writes_memory);
    let test = r#"
struct Bus(Vec<(u32,u32)>);
impl Memory for Bus {
    type Error=();
    fn read(&mut self,_:u32,_:u8)->Result<u32,()> {unreachable!()}
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),()> {
        assert_eq!(w,4);
        self.0.push((a,x));
        Ok(())
    }
}
fn main(){
    let mut bus=Bus(vec![]);
    assert_eq!(ROOT(27,0,0,64,&mut bus),Err(()));
    assert_eq!(bus.0,[(60,0x1005)]);
    bus.0.clear();
    assert_eq!(ROOT(27,4,0,64,&mut bus),Ok(6));
    assert_eq!(bus.0,[(60,0x1005),(4,6)]);
}
"#;
    common::compile_and_run(
        "divide-linked",
        &(t.source() + &test.replace("ROOT", &root.symbol)),
    );
}

#[test]
fn reject_undefined_flags_other_widths_and_malformed_ir() {
    use oxidise::ir::{Block, Exit, Function, Op, Type, Value};
    for code in [
        &[0x39, 0xc0, 0xf7, 0xf1, 0x74, 0, 0xc3][..],
        &[0x66, 0xf7, 0xf1, 0xc3],
        &[0xf6, 0xf1, 0xc3],
    ] {
        assert!(profiled("", code, &[]).skipped.contains_key(&0x1000));
    }
    let f = Function {
        inputs: vec![],
        body: Block {
            ops: vec![Op::Divide {
                high: 0u32.into(),
                low: 0u32.into(),
                divisor: Value::Literal(Type::U8, 1),
                signed: false,
            }],
            exit: Exit::Return(Value::Slot(0)),
        },
    };
    assert!(f.compile().is_err());
}

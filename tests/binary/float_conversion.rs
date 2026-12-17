use super::{common, profiled};
use oxidise::ir::{Block, Exit, Function, Op, Type, Unary, Value};

#[test]
fn truncation_obeys_integer_indefinite_and_preserves_read_faults() {
    // cvttss2si eax,[ecx] or movss xmm2,[ecx]; cvttss2si eax,xmm2
    for (name, code, settings) in [
        ("direct", &[0xf3, 0x0f, 0x2c, 1, 0xc3][..], ""),
        (
            "lane",
            &[0xf3, 0x0f, 0x10, 0x11, 0xf3, 0x0f, 0x2c, 0xc2, 0xc3],
            "[target.sse]\nrounding='up'\ndenormals_are_zero=true",
        ),
    ] {
        let t = profiled(settings, code, &[]);
        assert!(t.skipped.is_empty(), "{:?}", t.skipped);
        let root = &t.graph.functions[&0x1000].symbol;
        common::compile_and_run(&format!("trunc-{name}"),&(t.source()+&r#"
fn main(){
    for (bits, expected) in [
        (1.99f32.to_bits(),1i32),((-1.99f32).to_bits(),-1),
        (0,0),(0x80000000,0),(1,0),(0x807fffff,0),
        (0x4effffff,2147483520),(0xceffffff,-2147483520),
        (0x4f000000,i32::MIN),(0xcf000000,i32::MIN),(0xcf000001,i32::MIN),
        (0x7f800000,i32::MIN),(0xff800000,i32::MIN),
        (0x7fc00123,i32::MIN),(0xff800123,i32::MIN)
    ] {
        let mut count=0;
        assert_eq!(ROOT(27, |a,w| {count+=1;assert_eq!((a,w),(27,4));Ok::<_,u8>(bits)}),Ok(expected as u32));
        assert_eq!(count,1);
    }
    assert_eq!(ROOT(27, |a,_| Err(a)),Err(27));
}"#.replace("ROOT",root)));
        for mode in ["unknown", "unmasked"] {
            let config = format!("[target.sse]\nexceptions='{mode}'");
            assert_eq!(
                profiled(&config, code, &[]).skipped[&0x1000],
                "unsupported SSE conversion mode"
            );
        }
    }
}

#[test]
fn truncation_requires_a_defined_binary32_lane() {
    assert_eq!(
        profiled(
            "[analysis]\nxmm_inputs=false",
            &[0xf3, 0x0f, 0x2c, 0xc1, 0xc3],
            &[]
        )
        .skipped[&0x1000],
        "unknown XMM input"
    );
    let f = Function {
        inputs: vec![("x".into(), Type::U16)],
        body: Block {
            ops: vec![Op::Unary(Unary::F32TruncToI32, Value::Slot(0))],
            exit: Exit::Return(Value::Slot(1)),
        },
    };
    assert!(f.compile().is_err());
}

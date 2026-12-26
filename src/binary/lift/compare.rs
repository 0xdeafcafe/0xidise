//! String comparisons leave the flags of the final element available to
//! the following code. With a zero repeat count there is no final element.
use super::*;

#[derive(Clone, Copy)]
pub(super) enum Compare {
    Strings(Type),
    Accumulator(Type),
}

pub(super) fn decode(i: &Instruction) -> Option<Compare> {
    // Checking the implicit operands excludes 16-bit addresses and the SSE
    // comparison with the same CMPSD mnemonic.
    if i.op1_kind() != OpKind::MemoryESEDI {
        return None;
    }
    use Compare::*;
    Some(match (i.op0_kind(), i.code()) {
        (OpKind::MemorySegESI, Code::Cmpsb_m8_m8) => Strings(Type::U8),
        (OpKind::MemorySegESI, Code::Cmpsw_m16_m16) => Strings(Type::U16),
        (OpKind::MemorySegESI, Code::Cmpsd_m32_m32) => Strings(Type::U32),
        (OpKind::Register, Code::Scasb_AL_m8) => Accumulator(Type::U8),
        (OpKind::Register, Code::Scasw_AX_m16) => Accumulator(Type::U16),
        (OpKind::Register, Code::Scasd_EAX_m32) => Accumulator(Type::U32),
        _ => return None,
    })
}

impl Builder {
    pub(super) fn compare_step(&mut self, op: Compare) {
        let source = match op {
            Compare::Strings(ty) => Place::Mem {
                address: self.state.regs[6],
                ty,
            },
            Compare::Accumulator(ty) => Place::Reg {
                index: 0,
                ty,
                shift: 0,
            },
        };
        let ty = source.ty();
        let left = self.read(source);
        let right = self.read(Place::Mem {
            address: self.state.regs[7],
            ty,
        });
        let result = self.bin(B::Sub, left, right);
        self.state.flags = Some(Flags::Integer(IntegerFlags {
            op: B::Sub,
            left,
            right,
            result,
            ty,
            preserves_carry: false,
        }));

        let advance = match self.state.direction {
            Direction::Forward => B::Add,
            Direction::Backward => B::Sub,
            Direction::Unknown => unreachable!("checked before lowering"),
        };
        let bytes = (ty.bits() / 8).into();
        if matches!(op, Compare::Strings(_)) {
            self.state.regs[6] = self.bin(advance, self.state.regs[6], bytes);
        }
        self.state.regs[7] = self.bin(advance, self.state.regs[7], bytes);
    }

    pub(super) fn compare_repeat(
        &mut self,
        op: Compare,
        i: &Instruction,
        code: &BTreeMap<u32, Instruction>,
        path: BTreeSet<u32>,
        depth: usize,
        cx: &mut Context<'_>,
    ) -> Result<Exit> {
        if self.state.region.is_some() {
            return Err("nested string comparison");
        }
        let resumed = cx.resumes();
        // Only the first iteration ignores ZF. A dynamic zero path keeps
        // all incoming flags, even when it must reject an undefined flag.
        let count = self.state.regs[1];
        let next = i.next_ip32();
        let guard = if resumed {
            None
        } else if matches!(count, Value::Literal(_, _)) {
            if count == 0u32.into() {
                let mut tail = self.state.block(code, next, path, depth + 1, cx)?;
                self.ops.append(&mut tail.ops);
                return Ok(tail.exit);
            }
            None
        } else {
            let condition = self.bin(B::Ne, count, 0u32.into());
            let mut empty = self.state;
            empty.regs[1] = 0u32.into();
            let skipped = empty.block(code, next, path.clone(), depth + 1, cx)?;
            Some((condition, skipped))
        };

        let regs: &[usize] = match op {
            Compare::Strings(_) => &[1, 6, 7],
            Compare::Accumulator(_) => &[1, 7],
        };
        let mut step = Builder {
            state: self.state,
            ops: vec![],
        };
        let initial = if cx.blocks {
            Vec::new()
        } else {
            step.state.parameters(regs)
        };
        step.compare_step(op);
        // Decrementing ECX here is implicit, so preserve the subtraction's flags.
        step.state.regs[1] = step.bin(B::Sub, step.state.regs[1], 1u32.into());
        let more = step.bin(B::Ne, step.state.regs[1], 0u32.into());
        let matches = step.condition(if i.has_repne_prefix() { C::ne } else { C::e })?;
        let condition = step.bin(B::And, more, matches);
        // Only the next iteration drops the flags of this element.
        let done = step.state;
        let again = Block {
            ops: vec![],
            exit: if cx.blocks {
                cx.enter_block(&mut step, code, (i.ip32(), true))?
            } else {
                Exit::Continue(regs.iter().map(|&r| step.state.regs[r]).collect())
            },
        };
        let tail = done.block(
            code,
            next,
            path,
            depth + 1 + usize::from(guard.is_some()),
            cx,
        )?;
        let body = Block {
            ops: step.ops,
            exit: Exit::Branch {
                condition,
                yes: Box::new(again),
                no: Box::new(tail),
            },
        };
        if cx.blocks {
            return Ok(match guard {
                Some((condition, skipped)) => Exit::Branch {
                    condition,
                    yes: Box::new(body),
                    no: Box::new(skipped),
                },
                None => {
                    self.ops.extend(body.ops);
                    body.exit
                }
            });
        }
        let exit = Exit::Loop {
            initial,
            body: Box::new(body),
        };
        Ok(match guard {
            Some((condition, skipped)) => Exit::Branch {
                condition,
                yes: Box::new(Block { ops: vec![], exit }),
                no: Box::new(skipped),
            },
            None => exit,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::StackLayout;
    use iced_x86::{Decoder, DecoderOptions};

    include!(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/common/mod.rs"));

    fn lower(bytes: &[u8]) -> Result<Function> {
        let code = Decoder::with_ip(32, bytes, 0x1000, DecoderOptions::NONE)
            .into_iter()
            .map(|i| (i.ip32(), i))
            .collect();
        lift(
            0x1000,
            &code,
            &mut Context::new(&BTreeMap::new(), PRIMARY, &Profile::default()),
        )
    }

    fn source(bytes: &[u8], name: &str) -> String {
        lower(bytes)
            .unwrap()
            .compile_with_stack(StackLayout {
                pointer: 4,
                first_argument: 4,
                argument_stride: 4,
            })
            .unwrap()
            .source
            .replacen("candidate", name, 1)
    }

    #[test]
    fn comparisons_stop_at_the_first_decisive_element() {
        let mut src = source(
            &[
                0xb8, 0, 0, 0, 0, 0x39, 0xc0, // mov eax,0; cmp eax,eax
                0xf3, 0xa6, // repe cmpsb
                0x0f, 0x92, 0xc0, 0x0f, 0x94, 0xc4, // setb al; sete ah
                0xc3,
            ],
            "compare_bytes",
        );
        src += &source(
            &[
                0xfd, 0xf2, 0x66, 0xaf, // std; repne scasw
                0x8d, 0x04, 0xcf, // lea eax,[edi + ecx*8]
                0xc3,
            ],
            "scan_back",
        );
        src += &source(
            &[
                0xb9, 2, 0, 0, 0, // mov ecx,2 (entry flags unknown)
                0xf3, 0xa7, // repe cmpsd
                0xb8, 0, 0, 0, 0, 0x83, 0xd0, 0, // mov eax,0; adc eax,0
                0xc3,
            ],
            "compare_words",
        );
        src += &source(
            &[
                0xae, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3, // scasb; setb al; movzx eax,al
            ],
            "scan_one",
        );
        src += r#"
fn main() {
    // ECX == 0 keeps the earlier ZF and never touches either pointer.
    assert_eq!(compare_bytes(0, 7, 9, |_, _| -> Result<u32, ()> { panic!() }), Ok(256));
    for stop in 0..=4 {
        let mut n = 0;
        let got = compare_bytes(9, u32::MAX, 10, |a, w| {
            let i = n;
            n += 1;
            assert_eq!((a, w), ([u32::MAX, 10, 0, 11][i], 1));
            if i == stop { return Err(i); }
            Ok([7, 7, 2, 3][i])
        });
        assert_eq!(got, if stop < 4 {Err(stop)} else {Ok(1)});
        assert_eq!(n, (stop+1).min(4));
    }
    let mut reads = 0;
    assert_eq!(compare_bytes(2, 0, 0, |_, _| {reads += 1; Ok::<_, ()>(1)}), Ok(256));
    assert_eq!(reads, 4);
    // Compare AX only. Each successful access moves EDI by -2, including the match.
    let mut reads = 0;
    assert_eq!(scan_back(0xaaaa_0012, 5, 0, |a, w| {
        assert_eq!((a, w), ([0, u32::MAX-1][reads], 2));
        reads += 1;
        Ok::<_, ()>(if reads == 1 {0x112} else {0x12})
    }), Ok(20));
    assert_eq!(reads, 2);
    assert_eq!(compare_words(8, 16, |a,w| {
        assert_eq!(w, 4);
        Ok::<_, ()>(match a { 8|16 => 7, 12 => 1, 20 => 0xffff_ffff, _ => panic!() })
    }), Ok(1));
    assert_eq!(scan_one(0x100, 19, |a,w| {
        assert_eq!((a,w), (19,1)); Ok::<_, ()>(1)
    }), Ok(1));
}
"#;
        compile_and_run("string-compares", &src);
    }

    #[test]
    fn rejects_unknown_zero_path_flags_and_address_overrides() {
        // With incoming ECX == 0 no comparison defines the flags for JE.
        assert!(lower(&[0xf3, 0xa6, 0x74, 0, 0xc3]).is_err());
        for bytes in [
            &[0x67, 0xa6][..],
            &[0x67, 0xaf],
            &[0xf2, 0x0f, 0xc2, 0xc1, 0],
        ] {
            let i = Decoder::new(32, bytes, DecoderOptions::NONE).decode();
            assert!(decode(&i).is_none());
        }
    }
}

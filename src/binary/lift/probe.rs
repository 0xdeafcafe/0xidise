//! Some x86 allocation helpers move the return address below a new frame.
//! Their RET deliberately changes ESP, so a normal callee ABI cannot describe
//! them. Specialize only the path selected by a known allocation size.
use super::{B, Builder, Code, CodeSize, Context, Instruction, Op, Register, Result, Type, Value};
use crate::binary::externals::{Slots, entry_at};
use std::collections::BTreeMap;

enum Probe {
    Empty,
    Plain,
    Touch,
    Paged { stride: u32 },
}

struct Path<'a> {
    code: &'a BTreeMap<u32, Instruction>,
    slots: Option<&'a Slots>,
    pc: u32,
    cost: usize,
}

impl<'a> Path<'a> {
    fn take(&mut self, code: Code, dst: Register, src: Register) -> Option<&'a Instruction> {
        if self.slots.and_then(|s| entry_at(s, self.pc)).is_some() {
            return None;
        }
        let i = self.code.get(&self.pc)?;
        if i.ip32() != self.pc
            || i.code_size() != CodeSize::Code32
            || i.code() != code
            || i.op0_register() != dst
            || i.op1_register() != src
            || i.has_segment_prefix()
            || i.has_lock_prefix()
            || i.has_rep_prefix()
            || i.has_repne_prefix()
        {
            return None;
        }
        self.pc = i.next_ip32();
        self.cost += 1;
        Some(i)
    }

    fn decode(&mut self, size: u32) -> Option<Probe> {
        use Code::*;
        use Register::{EAX, ECX, ESP, None as N};

        self.take(Test_rm32_r32, EAX, EAX)?;
        let ret = self.take(Je_rel8_32, N, N)?.near_branch32();
        // A zero-size branch alone could just be an unrelated early return.
        // Match the allocation path too, charging only executed instructions.
        let empty_cost = self.cost + 1;
        let probed = self.code.get(&self.pc)?.code() == Cmp_EAX_imm32;
        if probed {
            let stride = self.take(Cmp_EAX_imm32, EAX, N)?.immediate32();
            let slow = self.take(Jae_rel8_32, N, N)?.near_branch32();
            if size != 0 && size >= stride {
                self.pc = slow;
                self.take(Push_r32, ECX, N)?;
                memory(self.take(Lea_r32_m, ECX, N)?, ESP, 8)?;
                let start = self.pc;
                let step = self.take(Sub_rm32_imm32, ECX, N)?.immediate32();
                let decrement = self.take(Sub_EAX_imm32, EAX, N)?.immediate32();
                memory(self.take(Test_rm32_r32, N, EAX)?, ECX, 0)?;
                let bound = self.take(Cmp_EAX_imm32, EAX, N)?.immediate32();
                let back = self.take(Jae_rel8_32, N, N)?.near_branch32();
                if stride == 0
                    || step != stride
                    || decrement != stride
                    || bound != stride
                    || back != start
                {
                    return None;
                }
                self.take(Sub_r32_rm32, ECX, EAX)?;
                self.take(Mov_r32_rm32, EAX, ESP)?;
                memory(self.take(Test_rm32_r32, N, EAX)?, ECX, 0)?;
                self.take(Mov_r32_rm32, ESP, ECX)?;
                memory(self.take(Mov_r32_rm32, ECX, N)?, EAX, 0)?;
                memory(self.take(Mov_r32_rm32, EAX, N)?, EAX, 4)?;
                self.take(Push_r32, EAX, N)?;
                self.take(Retnd, N, N)?;
                // The first iteration was charged while matching the loop.
                let extra = (size / stride - 1) as usize;
                self.cost = self.cost.saturating_add(extra.saturating_mul(5));
                return Some(Probe::Paged { stride });
            }
        }

        self.take(Neg_rm32, EAX, N)?;
        self.take(Add_r32_rm32, EAX, ESP)?;
        if self.take(Add_rm32_imm8, EAX, N)?.immediate8to32() != 4 {
            return None;
        }
        if probed {
            memory(self.take(Test_rm32_r32, N, EAX)?, EAX, 0)?;
        }
        self.take(Xchg_r32_EAX, ESP, EAX)?;
        memory(self.take(Mov_r32_rm32, EAX, N)?, EAX, 0)?;
        self.take(Push_r32, EAX, N)?;
        self.take(Retnd, N, N)?;
        if size == 0 {
            self.pc = ret;
            self.take(Retnd, N, N)?;
            self.cost = empty_cost;
            return Some(Probe::Empty);
        }
        Some(if probed { Probe::Touch } else { Probe::Plain })
    }
}

fn memory(i: &Instruction, base: Register, offset: u32) -> Option<()> {
    (i.memory_base() == base
        && i.memory_index() == Register::None
        && i.memory_displacement32() == offset)
        .then_some(())
}

pub(super) fn inline(
    b: &mut Builder,
    i: &Instruction,
    code: &BTreeMap<u32, Instruction>,
    cx: &mut Context<'_>,
) -> Result<bool> {
    let Value::Literal(Type::U32, size) = b.state.regs[0] else {
        return Ok(false);
    };
    let Ok(size) = u32::try_from(size) else {
        return Ok(false);
    };
    let mut path = Path {
        code,
        slots: cx.slots,
        pc: i.near_branch32(),
        cost: 0,
    };
    let Some(probe) = path.decode(size) else {
        return Ok(false);
    };
    if cx.profile.analysis.max_call_depth == 0 {
        return Err("call depth limit");
    }
    cx.budget = cx
        .budget
        .checked_sub(path.cost)
        .ok_or("expanded instruction limit")?;
    cx.abi.depth = cx.abi.depth.max(1);
    let (sp, saved) = b.push_continuation(i);
    b.state.flags = None;
    let load = |address| Op::Load {
        address,
        ty: Type::U32,
    };
    let frame = if size == 0 {
        sp
    } else {
        b.bin(B::Sub, sp, size.into())
    };
    match probe {
        Probe::Empty => return Ok(true),
        Probe::Plain => {}
        Probe::Touch => {
            b.emit(load(frame));
        }
        Probe::Paged { stride } => {
            let spill = b.bin(B::Sub, saved, 4u32.into());
            b.ops.push(Op::Store {
                address: spill,
                value: b.state.regs[1],
            });
            for page in 1..=size / stride {
                let address = b.bin(B::Sub, sp, (page * stride).into());
                b.emit(load(address));
            }
            // The final TEST also runs when the remainder is zero.
            b.emit(load(frame));
            b.state.regs[1] = b.emit(load(spill));
        }
    }
    let actual = b.emit(load(saved));
    let moved = b.bin(B::Sub, frame, 4u32.into());
    b.ops.push(Op::Store {
        address: moved,
        value: actual,
    });
    b.ops.push(Op::CheckTarget {
        actual,
        expected: i.next_ip32(),
    });
    b.state.regs[0] = actual;
    b.state.regs[4] = frame;
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::super::{Context, Function, PRIMARY, Profile, Result, lift};
    use crate::{
        binary::STACK,
        ir::{MEMORY_SOURCE, Op},
    };
    use iced_x86::{Decoder, DecoderOptions};
    use std::collections::BTreeMap;

    include!(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/common/mod.rs"));

    const PLAIN: &[u8] = &[
        0x85, 0xc0, 0x74, 0x0b, // test eax,eax / je ret
        0xf7, 0xd8, 0x03, 0xc4, 0x83, 0xc0, 4, // neg eax / add eax,esp / add eax,4
        0x94, 0x8b, 0, 0x50, 0xc3, // xchg eax,esp / mov eax,[eax] / push eax / ret
    ];

    // An artificial 64-byte stride keeps the page size out of the recognizer.
    const PAGED: &[u8] = &[
        0x85, 0xc0, 0x74, 0x14, 0x3d, 64, 0, 0, 0, 0x73, 14, // test / je ret / cmp / jae slow
        0xf7, 0xd8, 0x03, 0xc4, 0x83, 0xc0, 4, 0x85, 0, 0x94, 0x8b, 0, 0x50, 0xc3, 0x51, 0x8d,
        0x4c, 0x24, 8, // push ecx / lea ecx,[esp+8]
        0x81, 0xe9, 64, 0, 0, 0, 0x2d, 64, 0, 0, 0, // sub ecx,64 / sub eax,64
        0x85, 1, 0x3d, 64, 0, 0, 0, 0x73, 0xec, // test [ecx],eax / cmp / jae back
        0x2b, 0xc8, 0x8b, 0xc4, 0x85, 1, 0x8b, 0xe1, // remainder, final test, switch stack
        0x8b, 8, 0x8b, 0x40, 4, 0x50, 0xc3, // reload ecx and eax / push eax / ret
    ];

    fn lower(helper: &[u8], size: u32, profile: &Profile) -> Result<Function> {
        let mut bytes = vec![0xb8]; // mov eax,size
        bytes.extend(size.to_le_bytes());
        bytes.extend([0xe8, 9, 0, 0, 0, 0x81, 0xc4]); // call helper / add esp,size
        bytes.extend(size.to_le_bytes());
        bytes.extend([0x03, 0xc1, 0xc3]); // add eax,ecx / ret
        bytes.extend(helper);
        let code = Decoder::with_ip(32, &bytes, 0x1000, DecoderOptions::NONE)
            .into_iter()
            .map(|i| (i.ip32(), i))
            .collect();
        lift(
            0x1000,
            &code,
            &mut Context::new(&BTreeMap::new(), PRIMARY, profile),
        )
    }

    #[test]
    fn only_charges_taken_path_and_rejects_changed_code() {
        let mut profile = Profile::default();
        for (helper, size, loads, cost) in [
            (PLAIN, 0, 0, 3),
            (PLAIN, 1024, 1, 9),
            (PAGED, 32, 2, 12),
            (PAGED, 64, 4, 19),
            (PAGED, 140, 5, 24),
        ] {
            profile.analysis.max_expanded_instructions = cost + 5;
            let f = lower(helper, size, &profile).unwrap();
            assert_eq!(
                f.body
                    .ops
                    .iter()
                    .filter(|op| matches!(op, Op::Load { .. }))
                    .count(),
                loads
            );
            let rust = f.compile_with_stack(STACK).unwrap();
            assert_eq!(rust.checks_target, size != 0);
            profile.analysis.max_expanded_instructions -= 1;
            assert_eq!(
                lower(helper, size, &profile).unwrap_err(),
                "expanded instruction limit"
            );
        }
        assert_eq!(
            lower(&[0x85, 0xc0, 0x74, 0, 0xc3], 0, &profile).unwrap_err(),
            "unavailable callee"
        );
        let mut bad = PAGED.to_vec();
        bad[32] = 65; // mismatched page stride
        assert_eq!(
            lower(&bad, 128, &profile).unwrap_err(),
            "unavailable callee"
        );
        assert_eq!(
            lower(PAGED, u32::MAX, &profile).unwrap_err(),
            "expanded instruction limit"
        );
        profile.analysis.max_call_depth = 0;
        assert_eq!(lower(PLAIN, 4, &profile).unwrap_err(), "call depth limit");
        profile.analysis.stack_helpers = false;
        assert_eq!(lower(PLAIN, 4, &profile).unwrap_err(), "unavailable callee");
    }

    #[test]
    fn probes_in_order_and_checks_the_moved_return_before_resuming() {
        let f = lower(PAGED, 128, &Profile::default())
            .unwrap()
            .compile_with_stack(STACK)
            .unwrap();
        assert_eq!(f.used_inputs, [1, 4]);
        let test = r#"
struct Bus { step: usize, fault: usize, saved: u32 }
impl From<TargetError> for usize {
    fn from(e: TargetError) -> Self {
        assert_eq!((e.expected,e.actual),(0x100a,0x2020));
        99
    }
}
impl Bus {
    fn access(&mut self, a: u32, w: u8, value: Option<u32>) -> Result<(), usize> {
        let expected = [
            (0xfc,Some(0x100a)), (0xf8,Some(7)), (0xc0,None), (0x80,None),
            (0x80,None), (0xf8,None), (0xfc,None), (0x7c,Some(self.saved)),
        ];
        assert_eq!((a,value),expected[self.step]);
        assert_eq!(w,4);
        self.step += 1;
        if self.step == self.fault { Err(self.step) } else { Ok(()) }
    }
}
impl Memory for Bus {
    type Error = usize;
    fn read(&mut self, a:u32, w:u8) -> Result<u32,usize> {
        self.access(a,w,None)?;
        Ok(if a==0xfc { self.saved } else { 23 })
    }
    fn write(&mut self, a:u32, w:u8, v:u32) -> Result<(),usize> {
        self.access(a,w,Some(v))
    }
}
fn main() {
    for fault in 0..=9 {
        let mut bus = Bus { step:0, fault, saved: if fault==9 {0x2020} else {0x100a} };
        let got = candidate(7,0x100,&mut bus);
        assert_eq!(got, match fault {0=>Ok(0x100a+23), 9=>Err(99), n=>Err(n)});
        assert_eq!(bus.step, if fault==0 {8} else {fault.min(8)});
    }
}
"#;
        compile_and_run(
            "stack-probe",
            &(MEMORY_SOURCE.to_owned() + &f.source + test),
        );
    }
}

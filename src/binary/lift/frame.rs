//! Optional frame-pointer contract for a guest call through WordHost.
use super::{RESULTS, State, Value};

const EBP: usize = 5;

/// The mask uses input register numbers, including ESP. WordHost must
/// reject a changed masked register before returning any successful result.
/// A linked guest call has its own ABI and never passes through this path.
pub(super) fn host_results(state: &mut State, arguments: &mut Vec<Value>, preserve_ebp: bool) {
    if preserve_ebp {
        arguments.push((1u32 << EBP).into());
    }
    for reg in RESULTS {
        if reg != EBP || !preserve_ebp {
            state.regs[reg] = Value::Slot(state.next);
        }
        // Every call still returns seven words, even when the frame uses
        // the earlier binding. ESI and EDI keep their original result slots.
        state.next += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::super::*;
    use crate::{binary::STACK, ir};
    use iced_x86::{Decoder, DecoderOptions};

    include!(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/common/mod.rs"));

    fn framed_call(contract: bool, linked: bool, drift: bool) -> Function {
        let tweak = if drift { 0x45 } else { 0x90 }; // inc ebp / nop
        let bytes = [
            0x55, 0x89, 0xe5, // push ebp; mov ebp,esp
            0x83, 0xe4, 0xf0, // and esp,-16
            0xe8, 21, 0, 0, 0, // call 1020
            0x01, 0xf0, 0x01, 0xf8, // add eax,esi; add eax,edi
            tweak, 0xc9, 0xc3, // leave; ret
        ];
        let code = Decoder::with_ip(32, &bytes, 0x1000, DecoderOptions::NONE)
            .into_iter()
            .map(|i| (i.ip32(), i))
            .collect();
        let mut profile = Profile::default();
        profile.analysis.bridge_calls = true;
        profile.target.preserve_host_ebp = contract;
        let mut abis = BTreeMap::new();
        let mut bridges = BTreeMap::new();
        if linked {
            // A linked guest definition writes EBP. Host promises cannot
            // turn that guest output back into the original frame pointer.
            let mut outputs = PRIMARY;
            outputs[4] = true;
            abis.insert(
                0x1020,
                Abi {
                    changed: outputs,
                    outputs,
                    cleanup: Some(0),
                    direction: Direction::Forward,
                    ..Abi::default()
                },
            );
        } else {
            bridges.insert(0x1020, 0);
        }
        let mut cx = Context::new(&abis, PRIMARY, &profile);
        cx.bridges = Some(&bridges);
        lift(0x1000, &code, &mut cx).unwrap()
    }

    #[test]
    fn only_a_checked_host_can_preserve_the_frame() {
        for f in [
            framed_call(false, false, false),
            framed_call(true, true, false),
            framed_call(true, false, true),
        ] {
            assert_eq!(
                ir::checked_inputs(&f, STACK).unwrap_err().message,
                "cannot establish entry stack pointer at return"
            );
        }
    }

    #[test]
    fn host_checks_ebp_before_the_epilogue_and_keeps_later_result_slots() {
        let f = framed_call(true, false, false);
        let rust = ir::Linker::default()
            .with_word_calls()
            .compile(&f, Some(STACK))
            .unwrap();
        let source = ir::MEMORY_SOURCE.to_owned() + ir::HOST_SOURCE + &rust.source;
        compile_and_run(
            "host-frame",
            &(source
                + r#"
struct Bus { step: usize, stop: usize, clobber: bool }
impl Bus {
    fn event(&mut self) -> Result<(), usize> {
        self.step += 1;
        if self.stop == self.step { Err(self.step) } else { Ok(()) }
    }
}
impl Memory for Bus {
    type Error = usize;
    fn read(&mut self, a: u32, w: u8) -> Result<u32, usize> {
        assert_eq!((self.step, a, w), (3, 0x100c, 4));
        self.event()?;
        Ok(6)
    }
    fn write(&mut self, a: u32, w: u8, v: u32) -> Result<(), usize> {
        assert_eq!((a, w, v), [(0x100c, 4, 6), (0xffc, 4, 0x100b)][self.step]);
        self.event()
    }
}
impl Host for Bus {
    fn dispatch(&mut self, _: Transfer, _: u32, _: &[u32]) -> Result<u32, usize> { unreachable!() }
}
impl WordHost for Bus {
    fn dispatch_words<const N: usize>(&mut self, target: u32, args: &[u32]) -> Result<[u32; N], usize> {
        assert_eq!(target, 0x1020);
        assert_eq!(args, [1,2,3,4,0xffc,0x100c,7,8,0x100b,0,0x20]);
        self.event()?;
        let guest_ebp = if self.clobber { 11 } else { 0x100c };
        if args[10] & 0x20 != 0 && guest_ebp != args[5] { return Err(99); }
        Ok([40,41,42,43,guest_ebp,47,51].as_slice().try_into().unwrap())
    }
}
fn main() {
    for stop in 0..=5 {
        let mut bus = Bus { step: 0, stop, clobber: stop == 5 };
        let got = candidate(1,2,3,4,0x1010,6,7,8,&mut bus);
        let expected = match stop { 0 => Ok(138), 5 => Err(99), n => Err(n) };
        assert_eq!(got, expected);
        assert_eq!(bus.step, match stop { 0 => 4, 5 => 3, n => n });
    }
}
"#),
        );
    }
}

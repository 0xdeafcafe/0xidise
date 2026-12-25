//! Fixed-width instruction statistics for a complete i386 function.
//! The first two channels are log instruction count and mean encoding length.
//! All others are fractions of instructions, including implicit accesses.
use iced_x86::{
    ConditionCode, CpuidFeature, Decoder, DecoderOptions, FlowControl as Flow,
    InstructionInfoFactory, Mnemonic as M, OpAccess, OpKind, Register,
};

pub const WIDTH: usize = 48;

pub fn extract(bytes: &[u8]) -> Option<[f32; WIDTH]> {
    if bytes.len() < 12 {
        return None;
    }
    let mut decoder = Decoder::new(32, bytes, DecoderOptions::NONE);
    let mut factory = InstructionInfoFactory::new();
    let mut starts = vec![false; bytes.len()];
    let mut count = 0usize;
    let mut totals = [0usize; WIDTH - 2];
    while decoder.can_decode() {
        let start = decoder.position();
        starts[start] = true;
        let i = decoder.decode();
        if i.is_invalid() {
            return None;
        }
        count += 1;
        let m = i.mnemonic();
        let flow = i.flow_control();
        let info = factory.info(&i);

        // Only short, local back edges. Never inspect a call target, an
        // absolute address, or a potentially relocated near displacement.
        let back_edge = (i.is_jcc_short()
            || i.is_jmp_short()
            || i.is_loop()
            || i.is_loopcc()
            || i.is_jcx_short())
            && i.op0_kind() == OpKind::NearBranch32
            && starts.get(i.near_branch_target() as usize) == Some(&true);
        let immediate = i.op_kinds().any(|k| {
            matches!(
                k,
                OpKind::Immediate8
                    | OpKind::Immediate8_2nd
                    | OpKind::Immediate16
                    | OpKind::Immediate32
                    | OpKind::Immediate8to16
                    | OpKind::Immediate8to32
            )
        });
        let mut x87 = i.cpuid_features().iter().any(|c| {
            matches!(
                c,
                CpuidFeature::FPU
                    | CpuidFeature::FPU287
                    | CpuidFeature::FPU287XL_ONLY
                    | CpuidFeature::FPU387
                    | CpuidFeature::FPU387SL_ONLY
            )
        });
        let (mut vector, mut mmx, mut narrow) = (false, false, false);
        for r in info.used_registers() {
            let r = r.register();
            x87 |= r.is_st();
            vector |= r.is_vector_register();
            mmx |= r.is_mm();
            narrow |= r.is_gpr8() || r.is_gpr16();
        }

        // A string instruction or a stack operation can touch multiple
        // locations. Count each property at most once per instruction.
        let (mut read, mut write, mut rmw) = (false, false, false);
        let (mut stack, mut absolute, mut indexed, mut scaled) = (false, false, false, false);
        let (mut byte, mut word, mut dword, mut wide, mut tls) =
            (false, false, false, false, false);
        for mem in info.used_memory() {
            match mem.access() {
                OpAccess::Read | OpAccess::CondRead => read = true,
                OpAccess::Write | OpAccess::CondWrite => write = true,
                OpAccess::ReadWrite | OpAccess::ReadCondWrite => {
                    read = true;
                    write = true;
                    rmw = true;
                }
                _ => continue,
            }
            stack |= matches!(mem.base(), Register::ESP | Register::EBP | Register::BP);
            absolute |= mem.base() == Register::None && mem.index() == Register::None;
            indexed |= mem.index() != Register::None;
            scaled |= mem.index() != Register::None && mem.scale() > 1;
            tls |= matches!(mem.segment(), Register::FS | Register::GS);
            match mem.memory_size().size() {
                1 => byte = true,
                2 => word = true,
                4 => dword = true,
                8.. => wide = true,
                _ => {}
            }
        }

        let flags: [bool; WIDTH - 2] = [
            // 2..=10: control flow and conditional operations
            flow == Flow::ConditionalBranch,
            flow == Flow::UnconditionalBranch,
            flow == Flow::IndirectBranch,
            flow == Flow::Call,
            flow == Flow::IndirectCall,
            flow == Flow::Return,
            back_edge,
            flow == Flow::Next && i.condition_code() != ConditionCode::None,
            matches!(flow, Flow::Interrupt | Flow::Exception)
                || matches!(m, M::Syscall | M::Sysenter),
            // 11..=17: data movement and comparison
            matches!(m, M::Push | M::Pusha | M::Pushad),
            matches!(m, M::Pop | M::Popa | M::Popad),
            m == M::Mov,
            m == M::Lea,
            matches!(m, M::Movzx | M::Movsx | M::Cbw | M::Cwd | M::Cwde | M::Cdq),
            m == M::Cmp,
            m == M::Test,
            // 18..=27: integer operations
            matches!(m, M::Add | M::Sub),
            matches!(m, M::Inc | M::Dec | M::Neg),
            matches!(m, M::Adc | M::Sbb),
            matches!(m, M::Mul | M::Imul | M::Mulx),
            matches!(m, M::Div | M::Idiv),
            matches!(m, M::And | M::Or | M::Not | M::Andn),
            m == M::Xor,
            matches!(
                m,
                M::Shl | M::Sal | M::Shr | M::Sar | M::Shld | M::Shrd | M::Shrx | M::Shlx | M::Sarx
            ),
            matches!(m, M::Rol | M::Ror | M::Rcl | M::Rcr),
            matches!(
                m,
                M::Bt
                    | M::Btc
                    | M::Btr
                    | M::Bts
                    | M::Bsf
                    | M::Bsr
                    | M::Bswap
                    | M::Lzcnt
                    | M::Tzcnt
                    | M::Popcnt
            ),
            // 28..=33: bulk, atomic, floating-point and vector operations
            i.is_string_instruction(),
            i.is_string_instruction() && (i.has_rep_prefix() || i.has_repne_prefix()),
            i.has_lock_prefix() || (m == M::Xchg && rmw),
            x87,
            vector,
            mmx,
            // 34..=47: access modes, widths and operand kinds
            read,
            write,
            rmw,
            stack,
            absolute,
            indexed,
            scaled,
            byte,
            word,
            dword,
            wide,
            tls,
            immediate,
            narrow,
        ];
        for (total, present) in totals.iter_mut().zip(flags) {
            *total += usize::from(present);
        }
    }
    if count < 12 {
        return None;
    }
    let n = count as f32;
    let mut features = [0.0; WIDTH];
    features[0] = (n.log2() / 12.0).min(1.0);
    features[1] = bytes.len() as f32 / (15.0 * n);
    for (feature, total) in features[2..].iter_mut().zip(totals) {
        *feature = total as f32 / n;
    }
    Some(features)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_short_invalid_and_truncated_bodies_even_after_twelve_instructions() {
        assert!(extract(&[0x90; 12]).is_some());
        assert!(extract(&[0x89, 0xd8].repeat(11)).is_none());
        for tail in [&[0xe8, 0, 0][..], &[0x66; 16]] {
            let mut bytes = vec![0x90; 12];
            bytes.extend_from_slice(tail);
            assert!(extract(&bytes).is_none());
        }
    }

    #[test]
    fn relocations_and_literal_values_do_not_identify_a_function() {
        fn body(value: u32) -> Vec<u8> {
            let mut bytes = vec![0x90; 6];
            for prefix in [
                &[0xb8][..],         // mov eax, imm32
                &[0xa1],             // mov eax, [abs32]
                &[0x8b, 0x84, 0x8b], // mov eax, [ebx+ecx*4+disp32]
                &[0xe8],             // call rel32
                &[0x0f, 0x85],       // jne rel32
                &[0xe9],             // jmp rel32
            ] {
                bytes.extend_from_slice(prefix);
                bytes.extend_from_slice(&value.to_le_bytes());
            }
            bytes
        }
        let reference = extract(&body(0)).unwrap();
        for other in [0x1234_5678, 0xffff_fffb, u32::MAX] {
            assert_eq!(extract(&body(other)).unwrap(), reference);
        }
        for channel in [38, 39, 40] {
            assert_eq!(reference[channel], 1.0 / 12.0);
        }
    }

    #[test]
    fn short_back_edges_have_to_land_on_a_decoded_instruction() {
        let mut bytes = vec![0xb8, 1, 2, 3, 4, 0x75, 0xf9];
        bytes.extend([0x90; 10]);
        let valid = extract(&bytes).unwrap();
        assert_eq!(valid[8], 1.0 / 12.0);
        bytes[6] = 0xfa; // inside the preceding immediate
        assert_eq!(extract(&bytes).unwrap()[8], 0.0);
    }

    #[test]
    fn implicit_memory_vector_and_float_counts_are_normalised() {
        let mut bytes = vec![
            0xf3, 0xa4, // rep movsb
            0xf0, 0x0f, 0xc1, 0x03, // lock xadd [ebx], eax
            0xd9, 0xe8, // fld1
            0x0f, 0x58, 0xc1, // addps xmm0, xmm1
        ];
        bytes.extend([0x90; 8]);
        let features = extract(&bytes).unwrap();
        assert!(features.iter().all(|v| (0.0..=1.0).contains(v)));
        for channel in [28, 29, 30, 31, 32, 36] {
            assert_eq!(features[channel], 1.0 / 12.0, "channel {channel}");
        }
        assert_eq!(features[34], 2.0 / 12.0);
        assert_eq!(features[35], 2.0 / 12.0);
    }
}

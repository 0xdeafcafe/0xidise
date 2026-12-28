//! Track exact offsets from an adapter-supplied entry stack pointer.
use super::{Binary, Block, Exit, Op, Type, Value};
use Value::{Literal, Slot};
use std::collections::BTreeMap;

/// A downward-growing stack with 32-bit wrapping addresses. Offsets and
/// argument spacing are in bytes. Naming describes locations, not ownership.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StackLayout {
    /// Index of the u32 input containing the entry stack pointer.
    pub pointer: usize,
    /// Offset of the first stack argument from the entry pointer.
    pub first_argument: u32,
    /// Distance between consecutive argument slots.
    pub argument_stride: u32,
}

#[derive(Clone)]
pub(crate) struct Frame {
    layout: StackLayout,
    offsets: Vec<Offset>,
}

// Keep at most one variable term. Slot identity is enough to cancel it
// even across calls. Two loads of the same address have different slots.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Offset {
    Unknown,
    Fixed(i32),
    Variable { bytes: i32, slot: usize, sub: bool },
}

impl Offset {
    fn adjust(self, term: Value, subtract: bool) -> Self {
        match (self, term) {
            (Self::Fixed(bytes), Slot(slot)) => Self::Variable {
                bytes,
                slot,
                sub: subtract,
            },
            (Self::Variable { bytes, slot, sub }, Slot(i)) if i == slot && sub != subtract => {
                Self::Fixed(bytes)
            }
            (_, Literal(Type::U32, n)) => {
                let delta = if subtract {
                    (n as i32).wrapping_neg()
                } else {
                    n as i32
                };
                match self {
                    Self::Fixed(bytes) => Self::Fixed(bytes.wrapping_add(delta)),
                    Self::Variable { bytes, slot, sub } => Self::Variable {
                        bytes: bytes.wrapping_add(delta),
                        slot,
                        sub,
                    },
                    Self::Unknown => Self::Unknown,
                }
            }
            _ => Self::Unknown,
        }
    }
}

impl Frame {
    pub fn new(layout: StackLayout, inputs: &[Type]) -> Result<Self, &'static str> {
        if inputs.get(layout.pointer) != Some(&Type::U32) {
            return Err("stack pointer must be a u32 input");
        }
        if layout.argument_stride == 0 || layout.first_argument > i32::MAX as u32 {
            return Err("invalid stack argument layout");
        }
        Ok(Self::at(layout, inputs.len()))
    }

    /// Start a new frame at a known stack slot in an enclosing IR block.
    pub(crate) fn at(layout: StackLayout, slots: usize) -> Self {
        let mut offsets = vec![Offset::Unknown; slots];
        offsets[layout.pointer] = Offset::Fixed(0);
        Self { layout, offsets }
    }

    fn expression(&self, v: Value) -> Offset {
        match v {
            Slot(i) => self.offsets[i],
            Literal(..) => Offset::Unknown,
        }
    }

    pub fn offset(&self, v: Value) -> Option<i32> {
        match self.expression(v) {
            Offset::Fixed(bytes) => Some(bytes),
            _ => None,
        }
    }

    pub fn push_unknown(&mut self) {
        self.offsets.push(Offset::Unknown);
    }

    // Called after type and scope validation. Only exact, fully cancelled
    // displacements can establish balance or produce a named address.
    pub fn push(&mut self, op: Op) {
        use Binary::{Add, Sub};
        let offset = match op {
            Op::Binary(Add, a, b) => match self.expression(a).adjust(b, false) {
                Offset::Unknown => self.expression(b).adjust(a, false),
                result => result,
            },
            Op::Binary(Sub, a, b) => self.expression(a).adjust(b, true),
            Op::Cast(_, v, Type::U32) => self.expression(v),
            Op::Select { yes, no, .. } if self.expression(yes) == self.expression(no) => {
                self.expression(yes)
            }
            _ => Offset::Unknown,
        };
        self.offsets.push(offset);
    }

    pub fn canonical(&self, slot: usize) -> Option<Op> {
        let offset = self.offset(Slot(slot))?;
        let op = if offset < 0 { Binary::Sub } else { Binary::Add };
        Some(Op::Binary(
            op,
            Slot(self.layout.pointer),
            offset.unsigned_abs().into(),
        ))
    }

    pub fn name(&self, address: Value, bytes: u32) -> Option<String> {
        let offset = self.offset(address)?;
        if offset < 0 {
            let depth = offset.unsigned_abs();
            return (depth >= bytes).then(|| format!("local_{depth}"));
        }
        self.argument(address, bytes).map(|n| format!("arg_{n}"))
    }

    /// Entry slot and one-based position for a four-byte stack read.
    /// Other layouts retain their adapter-specific byte addressing.
    pub(super) fn word_argument(&self, address: Value) -> Option<(usize, u32)> {
        if self.layout.first_argument != 4 || self.layout.argument_stride != 4 {
            return None;
        }
        Some((self.layout.pointer, self.argument(address, 4)?))
    }

    /// Entry slot and byte depth of a complete, aligned local word.
    pub(super) fn word_local(&self, address: Value) -> Option<(usize, u32)> {
        if self.layout.first_argument != 4 || self.layout.argument_stride != 4 {
            return None;
        }
        let offset = self.offset(address)?;
        (offset < 0 && offset % 4 == 0).then(|| (self.layout.pointer, offset.unsigned_abs()))
    }

    pub(super) fn argument(&self, address: Value, bytes: u32) -> Option<u32> {
        let offset = u32::try_from(self.offset(address)?).ok()?;
        let pos = offset.checked_sub(self.layout.first_argument)?;
        let stride = self.layout.argument_stride;
        (pos.is_multiple_of(stride) && bytes <= stride).then(|| pos / stride + 1)
    }
}

/// Collect the call sites on each path to a concrete return. A loop's
/// parameters have unknown offsets. A back edge is safe to omit only if
/// repeating it adds no unknown call cleanup to the return equation.
pub(crate) fn return_paths(
    f: &super::Function,
    layout: StackLayout,
    site: impl Fn(&[Value]) -> Option<u32>,
) -> Option<Vec<(Vec<u32>, i32)>> {
    let inputs = f.inputs.iter().map(|(_, t)| *t).collect::<Vec<_>>();
    let frame = Frame::new(layout, &inputs).ok()?;
    let mut work = vec![(&f.body, frame, Vec::new(), None)];
    let mut paths = Vec::new();
    let mut fuel = 65536usize;
    let mut forks = 255usize;
    while let Some((mut block, mut frame, mut sites, mut loop_start)) = work.pop() {
        loop {
            fuel = fuel.checked_sub(block.ops.len() + 1)?;
            for &op in &block.ops {
                if op.produces_value() {
                    frame.push(op);
                }
            }
            for _ in 0..block.exit.child_slots() {
                frame.push_unknown();
            }
            block = match &block.exit {
                Exit::Branch { yes, no, .. } => {
                    // Bound both the number of paths and the cost of cloning prefixes.
                    forks = forks.checked_sub(1)?;
                    fuel = fuel.checked_sub(frame.offsets.len() + sites.len())?;
                    work.push((no, frame.clone(), sites.clone(), loop_start));
                    yes
                }
                Exit::Loop { body, .. } => {
                    loop_start = Some(sites.len());
                    body
                }
                // Calls before the header execute once. A site reached
                // again on the latch needs the lifter's loop analysis.
                Exit::Continue(_) if loop_start == Some(sites.len()) => break,
                Exit::Call { next, .. } | Exit::Join { next, .. } => next,
                Exit::CallMany {
                    arguments, next, ..
                } => {
                    if let Some(pc) = site(arguments) {
                        sites.push(pc);
                    }
                    next
                }
                Exit::ReturnWithStack { pointer, .. }
                | Exit::ReturnMany {
                    pointer: Some(pointer),
                    ..
                } => {
                    paths.push((sites, frame.offset(*pointer)?));
                    break;
                }
                _ => return None,
            };
        }
    }
    Some(paths)
}

// The base is the entry pointer or an SSA slot (e.g. an aligned ESP).
// Only the saved value must be a fixed offset from the entry pointer.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Address {
    base: usize,
    bytes: i32,
}

type Saves = BTreeMap<Address, i32>;

#[derive(Clone)]
struct Trial {
    frame: Frame,
    saves: Saves,
    aliases: BTreeMap<usize, Address>,
}

impl Trial {
    fn address(&self, value: Value) -> Option<Address> {
        let Slot(slot) = value else { return None };
        Some(if let Some(bytes) = self.frame.offset(value) {
            Address {
                base: self.frame.layout.pointer,
                bytes,
            }
        } else {
            self.aliases.get(&slot).copied().unwrap_or(Address {
                base: slot,
                bytes: 0,
            })
        })
    }

    fn invalidate(&mut self, address: Value, width: u32) -> Option<Address> {
        let Some(at) = self.address(address) else {
            self.saves
                .retain(|a, _| a.base != self.frame.layout.pointer);
            return None;
        };
        // A different base may alias an aligned spill, just like a call.
        // Keep it only as a candidate for a checked reload. For a known
        // overlap drop the candidate, even across address wraparound.
        self.saves.retain(|start, _| {
            if start.base != at.base {
                return start.base != self.frame.layout.pointer;
            }
            start.bytes.wrapping_sub(at.bytes) as u32 >= width
                && at.bytes.wrapping_sub(start.bytes) as u32 >= 4
        });
        Some(at)
    }

    // A matching store only proposes a final ESP check. The original guest
    // load still runs, even if the spill and reload are in different blocks.
    fn observe_block(&mut self, ops: &[Op]) {
        for &op in ops {
            match op {
                Op::Store { address, value } => {
                    let delta = self.frame.offset(value);
                    if let Some(at) = self.invalidate(address, 4)
                        && let Some(delta) = delta
                    {
                        self.saves.insert(at, delta);
                    }
                }
                Op::Wide {
                    address,
                    width,
                    store: Some(_),
                    lane: 0,
                } => {
                    self.invalidate(address, width.words() as u32 * 4);
                }
                Op::Load {
                    address,
                    ty: Type::U32,
                } => {
                    let saved = self.address(address).and_then(|at| self.saves.get(&at));
                    self.frame
                        .offsets
                        .push(saved.copied().map_or(Offset::Unknown, Offset::Fixed));
                }
                _ if op.produces_value() => {
                    let slot = self.frame.offsets.len();
                    self.frame.push(op);
                    if self.frame.offset(Slot(slot)).is_some() {
                        continue;
                    }
                    let (base, delta) = match op {
                        Op::Binary(Binary::Add, v, Literal(Type::U32, n))
                        | Op::Binary(Binary::Add, Literal(Type::U32, n), v) => (v, n as i32),
                        Op::Binary(Binary::Sub, v, Literal(Type::U32, n)) => {
                            (v, (n as i32).wrapping_neg())
                        }
                        _ => continue,
                    };
                    if let Some(mut at) = self.address(base) {
                        at.bytes = at.bytes.wrapping_add(delta);
                        self.aliases.insert(slot, at);
                    }
                }
                _ => {}
            }
        }
    }

    fn arm(mut self, mut block: &Block) -> (Vec<Option<Address>>, Saves) {
        loop {
            self.observe_block(&block.ops);
            match &block.exit {
                Exit::Join { yes, no, next, .. } => {
                    self.join(yes, no);
                    block = next;
                }
                Exit::Yield(values) => {
                    return (
                        values.iter().map(|&v| self.address(v)).collect(),
                        self.saves,
                    );
                }
                _ => return Default::default(), // invalid arm, rejected by validation
            }
        }
    }

    fn join(&mut self, yes: &Block, no: &Block) {
        let (left, mut saves) = self.clone().arm(yes);
        let (right, other) = self.clone().arm(no);
        // Private slot numbers can be reused by the other arm and by
        // the join results. Only bases defined before the fork dominate.
        let start = self.frame.offsets.len();
        saves.retain(|at, delta| at.base < start && other.get(at) == Some(&*delta));
        self.saves = saves;
        for (i, value) in left.into_iter().enumerate() {
            self.frame.push_unknown();
            if let Some(at) = value
                && at.base < start
                && right.get(i) == Some(&Some(at))
            {
                if at.base == self.frame.layout.pointer {
                    self.frame.offsets[start + i] = Offset::Fixed(at.bytes);
                } else {
                    self.aliases.insert(start + i, at);
                }
            }
        }
    }
}

// A second, speculative frame only decides where to try a runtime check.
// Never use its offsets for code generation or for the stack validator.
pub(crate) fn guard_returns(
    f: &mut super::Function,
    layout: StackLayout,
    preserved: impl Fn(Value, &[Value], usize) -> Option<Value>,
) -> bool {
    // A loop may pass a saved frame through several calls. Accept only the
    // same input or its corresponding call result on every back edge.
    fn carried(
        block: &Block,
        mut next: usize,
        index: usize,
        mut aliases: Vec<Value>,
        preserved: &impl Fn(Value, &[Value], usize) -> Option<Value>,
    ) -> bool {
        next += block.ops.iter().filter(|op| op.produces_value()).count();
        match &block.exit {
            Exit::Branch { yes, no, .. } => {
                carried(yes, next, index, aliases.clone(), preserved)
                    && carried(no, next, index, aliases, preserved)
            }
            Exit::Join { next: child, .. } | Exit::Call { next: child, .. } => carried(
                child,
                next + block.exit.child_slots(),
                index,
                aliases,
                preserved,
            ),
            Exit::CallMany {
                target,
                arguments,
                next: child,
                results,
            } => {
                // Several result registers can carry the same saved frame.
                // Follow each through the loop and let the latch select it.
                for reg in 0..results.len() {
                    if let Some(before) = preserved(*target, arguments, reg)
                        && aliases.contains(&before)
                    {
                        aliases.push(Slot(next + reg));
                    }
                }
                carried(child, next + results.len(), index, aliases, preserved)
            }
            Exit::Continue(args) => args.get(index).is_some_and(|v| aliases.contains(v)),
            _ => true,
        }
    }

    fn walk(
        block: &mut Block,
        mut exact: Frame,
        mut trial: Trial,
        preserved: &impl Fn(Value, &[Value], usize) -> Option<Value>,
    ) -> bool {
        for &op in &block.ops {
            if op.produces_value() {
                exact.push(op);
            }
        }
        trial.observe_block(&block.ops);
        let start = exact.offsets.len();
        for _ in 0..block.exit.child_slots() {
            exact.push_unknown();
        }
        if let Exit::Join { yes, no, next, .. } = &mut block.exit {
            trial.join(yes, no);
            return walk(next, exact, trial, preserved);
        }
        trial
            .frame
            .offsets
            .resize(exact.offsets.len(), Offset::Unknown);
        match &mut block.exit {
            Exit::Branch { yes, no, .. } => {
                let left = walk(yes, exact.clone(), trial.clone(), preserved);
                let right = walk(no, exact, trial, preserved);
                left || right
            }
            Exit::Loop { body, initial } => {
                // A later iteration may have overwritten an outer spill.
                trial.saves.clear();
                for (i, &before) in initial.iter().enumerate() {
                    if let Some(offset) = trial.frame.offset(before)
                        && carried(
                            body,
                            start + initial.len(),
                            i,
                            vec![Slot(start + i)],
                            preserved,
                        )
                    {
                        trial.frame.offsets[start + i] = Offset::Fixed(offset);
                    }
                }
                walk(body, exact, trial, preserved)
            }
            // A call can modify saved words. Keep them as candidates only:
            // the actual reload and the final check still run after the call.
            Exit::Call { next, .. } => walk(next, exact, trial, preserved),
            Exit::CallMany {
                target,
                arguments,
                next,
                results,
            } => {
                for index in 0..results.len() {
                    if let Some(before) = preserved(*target, arguments, index)
                        && let Some(offset) = trial.frame.offset(before)
                    {
                        trial.frame.offsets[start + index] = Offset::Fixed(offset);
                    }
                }
                walk(next, exact, trial, preserved)
            }
            Exit::ReturnWithStack { pointer, .. }
            | Exit::ReturnMany {
                pointer: Some(pointer),
                ..
            } if exact.offset(*pointer).is_none() && trial.frame.offset(*pointer) == Some(0) => {
                block.ops.push(Op::CheckFrame {
                    actual: *pointer,
                    expected: Slot(exact.layout.pointer),
                });
                true
            }
            _ => false,
        }
    }
    let inputs = f.inputs.iter().map(|(_, ty)| *ty).collect::<Vec<_>>();
    let Ok(frame) = Frame::new(layout, &inputs) else {
        return false;
    };
    let trial = Trial {
        frame: frame.clone(),
        saves: Saves::new(),
        aliases: BTreeMap::new(),
    };
    walk(&mut f.body, frame, trial, &preserved)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::Function;
    use Binary::{Add, Sub};

    include!(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/common/mod.rs"));

    const LAYOUT: StackLayout = StackLayout {
        pointer: 0,
        first_argument: 4,
        argument_stride: 4,
    };

    fn load(address: Value) -> Op {
        Op::Load {
            address,
            ty: Type::U32,
        }
    }

    #[test]
    fn word_arguments_need_an_exact_aligned_entry_offset_and_standard_layout() {
        let mut frame = Frame::new(
            StackLayout {
                pointer: 1,
                ..LAYOUT
            },
            &[Type::U32; 2],
        )
        .unwrap();
        frame.push(Op::Binary(Add, Slot(1), 4u32.into()));
        frame.push(Op::Binary(Add, Slot(2), Slot(0)));
        frame.push(Op::Binary(Add, Slot(3), 8u32.into()));
        frame.push(Op::Binary(Sub, Slot(4), Slot(0)));
        assert_eq!(frame.word_argument(Slot(2)), Some((1, 1)));
        assert_eq!(frame.word_argument(Slot(4)), None);
        assert_eq!(frame.word_argument(Slot(5)), Some((1, 3)));
        assert_eq!(frame.word_argument(4u32.into()), None);
        for offset in [0u32, 2, 5, (-4i32) as u32, 0x8000_0000] {
            let mut f = Frame::new(LAYOUT, &[Type::U32]).unwrap();
            f.push(Op::Binary(Add, Slot(0), offset.into()));
            assert_eq!(f.word_argument(Slot(1)), None);
        }
        for layout in [
            StackLayout {
                first_argument: 8,
                ..LAYOUT
            },
            StackLayout {
                argument_stride: 8,
                ..LAYOUT
            },
        ] {
            let mut f = Frame::new(layout, &[Type::U32]).unwrap();
            f.push(Op::Binary(Add, Slot(0), layout.first_argument.into()));
            assert_eq!(f.argument(Slot(1), 4), Some(1));
            assert_eq!(f.word_argument(Slot(1)), None);
        }
    }

    #[test]
    fn reading_an_argument_wraps_and_forwards_each_access_including_faults() {
        use crate::ir::Memory;
        struct Port(u32);
        impl Memory for Port {
            type Error = u32;
            fn read(&mut self, address: u32, width: u8) -> Result<u32, u32> {
                assert_eq!((address, width), (4, 4));
                self.0 += 1;
                if self.0 == 1 { Ok(42) } else { Err(self.0) }
            }
            fn write(&mut self, _: u32, _: u8, _: u32) -> Result<(), u32> {
                unreachable!()
            }
        }
        let mut port = Port(0);
        assert_eq!(port.read_arg(0xffff_fff8, 3), Ok(42));
        assert_eq!(port.read_arg(0xffff_fff8, 3), Err(2));
        assert_eq!(port.read_arg(0, 0x4000_0001), Err(3));
    }

    fn spilled() -> Function {
        Function {
            inputs: vec![("sp".into(), Type::U32)],
            body: Block {
                ops: vec![
                    Op::Binary(Sub, Slot(0), 4u32.into()),
                    Op::Binary(Sub, Slot(0), 8u32.into()),
                    Op::Store {
                        address: Slot(2),
                        value: Slot(1),
                    },
                    load(Slot(2)),
                    load(Slot(3)),
                    Op::Binary(Add, Slot(3), 4u32.into()),
                ],
                exit: Exit::ReturnWithStack {
                    value: Slot(4),
                    pointer: Slot(5),
                },
            },
        }
    }

    #[test]
    fn a_spill_uses_the_actual_reload_and_faults_before_the_frame_check() {
        let mut f = spilled();
        assert!(f.compile_with_stack(LAYOUT).is_err());
        assert!(guard_returns(&mut f, LAYOUT, |_, _, _| None));
        let code = f.compile_with_stack(LAYOUT).unwrap();
        assert!(code.checks_frame);
        let source = crate::ir::MEMORY_SOURCE.to_owned() + &code.source;
        compile_and_run(
            "spilled-frame",
            &(source
                + r#"
#[derive(Debug, PartialEq)]
enum Fault { Access, Frame(FrameError) }
impl From<FrameError> for Fault {
    fn from(e: FrameError) -> Self { Self::Frame(e) }
}
struct Bus { step: u8, reload: u32, stop: u8 }
impl Memory for Bus {
    type Error = Fault;
    fn write(&mut self, a: u32, w: u8, v: u32) -> Result<(), Fault> {
        assert_eq!((self.step, a, w, v), (0, 92, 4, 96));
        self.step += 1;
        if self.stop == 1 { Err(Fault::Access) } else { Ok(()) }
    }
    fn read(&mut self, a: u32, w: u8) -> Result<u32, Fault> {
        assert_eq!((a, w), [(92, 4), (self.reload, 4)][self.step as usize - 1]);
        self.step += 1;
        if self.stop == self.step { return Err(Fault::Access); }
        Ok(if self.step == 2 { self.reload } else { 42 })
    }
}
fn main() {
    for (reload, stop, expected) in [
        (96, 0, Ok(42)),
        (12, 0, Err(Fault::Frame(FrameError { actual: 16, expected: 100 }))),
        (12, 1, Err(Fault::Access)), (12, 2, Err(Fault::Access)), (12, 3, Err(Fault::Access)),
    ] {
        let mut bus = Bus { step: 0, reload, stop };
        assert_eq!(candidate(100, &mut bus), expected);
        assert_eq!(bus.step, if stop == 0 { 3 } else { stop });
    }
}
"#),
        );
    }

    #[test]
    fn a_spill_requires_an_intact_word_and_a_balanced_return() {
        for (index, replacement) in [
            (2, Op::StoreFence),
            (
                2,
                Op::Store {
                    address: Slot(2),
                    value: 96u32.into(),
                },
            ),
            (3, load(Slot(1))),
            (5, Op::Binary(Add, Slot(3), 8u32.into())),
        ] {
            let mut f = spilled();
            f.body.ops[index] = replacement;
            assert!(!guard_returns(&mut f, LAYOUT, |_, _, _| None));
        }
        for address in [Slot(2), 92u32.into()] {
            let mut f = spilled();
            f.body.ops.insert(
                3,
                Op::Store {
                    address,
                    value: Literal(Type::U8, 0),
                },
            );
            assert!(!guard_returns(&mut f, LAYOUT, |_, _, _| None));
        }
    }

    #[test]
    fn wide_overwrites_include_the_last_byte_across_wrapping_offsets() {
        for (distance, expected) in [(7u32, None), (8, Some(0))] {
            let mut trial = Trial {
                frame: Frame::new(LAYOUT, &[Type::U32]).unwrap(),
                saves: Saves::new(),
                aliases: BTreeMap::new(),
            };
            trial.observe_block(&[Op::Binary(Add, Slot(0), (i32::MIN as u32).into())]);
            trial.observe_block(&[Op::Binary(Sub, Slot(1), distance.into())]);
            trial.observe_block(&[Op::Store {
                address: Slot(1),
                value: Slot(0),
            }]);
            for lane in 0..2 {
                trial.observe_block(&[Op::Wide {
                    address: Slot(2),
                    width: crate::ir::Wide::Pair,
                    lane,
                    store: Some(0u32.into()),
                }]);
            }
            trial.observe_block(&[load(Slot(1))]);
            assert_eq!(trial.frame.offset(Slot(3)), expected);
        }
    }

    #[test]
    fn joins_agree_on_both_the_saved_value_and_the_reload_location() {
        let arm = |value, depth: u32| {
            Box::new(Block {
                ops: vec![
                    Op::Store {
                        address: Slot(2),
                        value,
                    },
                    Op::Binary(Sub, Slot(0), depth.into()),
                ],
                exit: Exit::Yield(vec![Slot(4)]),
            })
        };
        for (value, depth, matches) in
            [(Slot(3), 8, true), (Slot(0), 8, false), (Slot(3), 4, false)]
        {
            let nested = Block {
                ops: vec![],
                exit: Exit::Join {
                    condition: Slot(1),
                    yes: arm(value, depth),
                    no: arm(Slot(3), 8),
                    next: Box::new(Block {
                        ops: vec![],
                        exit: Exit::Yield(vec![Slot(4)]),
                    }),
                },
            };
            let mut f = Function {
                inputs: vec![("sp".into(), Type::U32), ("flag".into(), Type::Bool)],
                body: Block {
                    ops: vec![
                        Op::Binary(Sub, Slot(0), 8u32.into()),
                        Op::Binary(Sub, Slot(0), 4u32.into()),
                    ],
                    exit: Exit::Join {
                        condition: Slot(1),
                        yes: Box::new(nested),
                        no: arm(Slot(3), 8),
                        next: Box::new(Block {
                            ops: vec![load(Slot(4)), Op::Binary(Add, Slot(5), 4u32.into())],
                            exit: Exit::ReturnWithStack {
                                value: Slot(5),
                                pointer: Slot(6),
                            },
                        }),
                    },
                },
            };
            assert_eq!(guard_returns(&mut f, LAYOUT, |_, _, _| None), matches);
            assert_eq!(f.compile_with_stack(LAYOUT).is_ok(), matches);
        }
    }

    #[test]
    fn aligned_spills_cross_joins_with_runtime_checks_unless_known_overwritten() {
        let aligned = |ops| Function {
            inputs: vec![("sp".into(), Type::U32), ("flag".into(), Type::Bool)],
            body: Block {
                ops: vec![
                    Op::Binary(Binary::And, Slot(0), (!15u32).into()),
                    Op::Binary(Sub, Slot(2), 4u32.into()),
                    Op::Store {
                        address: Slot(3),
                        value: Slot(0),
                    },
                ],
                exit: Exit::Join {
                    condition: Slot(1),
                    yes: Box::new(Block {
                        ops,
                        exit: Exit::Yield(vec![Slot(3)]),
                    }),
                    no: Box::new(Block {
                        ops: vec![Op::Binary(Sub, Slot(2), 4u32.into())],
                        exit: Exit::Yield(vec![Slot(4)]),
                    }),
                    next: Box::new(Block {
                        ops: vec![load(Slot(4))],
                        exit: Exit::ReturnWithStack {
                            value: 42u32.into(),
                            pointer: Slot(5),
                        },
                    }),
                },
            },
        };
        let write = |address| Op::Store {
            address,
            value: 1u32.into(),
        };
        for (ops, intact) in [
            (vec![], true),
            (
                vec![Op::Binary(Sub, Slot(3), 4u32.into()), write(Slot(4))],
                true,
            ),
            (
                vec![Op::Binary(Sub, Slot(3), 3u32.into()), write(Slot(4))],
                false,
            ),
            (vec![write(Slot(3))], false),
            // An unrelated base might alias. The actual reload must pass
            // the same runtime check as it does after a guest call.
            (vec![write(0x1000u32.into())], true),
            (vec![write(Slot(0))], true),
        ] {
            let mut f = aligned(ops);
            assert!(f.compile_with_stack(LAYOUT).is_err());
            assert_eq!(guard_returns(&mut f, LAYOUT, |_, _, _| None), intact);
            if intact {
                let code = f.compile_with_stack(LAYOUT).unwrap();
                assert!(code.reads_memory && code.checks_frame);
            } else {
                assert!(f.compile_with_stack(LAYOUT).is_err());
            }
        }
    }

    #[test]
    fn private_spills_cannot_alias_the_join_result_with_the_same_slot_number() {
        let arm = |mask: u32| {
            Box::new(Block {
                ops: vec![
                    Op::Binary(Binary::And, Slot(0), mask.into()),
                    Op::Store {
                        address: Slot(2),
                        value: Slot(0),
                    },
                ],
                exit: Exit::Yield(vec![0x1000u32.into()]),
            })
        };
        let mut f = Function {
            inputs: vec![("sp".into(), Type::U32), ("flag".into(), Type::Bool)],
            body: Block {
                ops: vec![],
                exit: Exit::Join {
                    condition: Slot(1),
                    yes: arm(!15),
                    no: arm(!31),
                    next: Box::new(Block {
                        ops: vec![load(Slot(2))],
                        exit: Exit::ReturnWithStack {
                            value: 0u32.into(),
                            pointer: Slot(3),
                        },
                    }),
                },
            },
        };
        assert!(!guard_returns(&mut f, LAYOUT, |_, _, _| None));
    }

    #[test]
    fn only_a_cancelled_size_restores_the_frame() {
        let mut f = Function {
            inputs: vec![("sp".into(), Type::U32), ("size".into(), Type::U32)],
            body: Block {
                ops: vec![
                    Op::Binary(Sub, Slot(0), Slot(1)),
                    Op::Binary(Sub, Slot(2), 4u32.into()),
                    Op::Load {
                        address: Slot(3),
                        ty: Type::U32,
                    },
                    Op::Binary(Add, Slot(1), Slot(3)),
                    Op::Binary(Add, Slot(5), 4u32.into()),
                ],
                exit: Exit::ReturnWithStack {
                    value: Slot(4),
                    pointer: Slot(6),
                },
            },
        };
        let code = f.compile_with_stack(LAYOUT).unwrap();
        assert_eq!(code.used_inputs, [0, 1]);
        assert!(code.reads_memory);
        assert!(!code.source.contains("local_4"));
        for bad in [
            Op::Binary(Add, Slot(4), Slot(3)), // unrelated value
            Op::Binary(Sub, Slot(3), Slot(1)), // same sign
            Op::Binary(Add, Slot(1), Slot(2)), // wrong displacement
        ] {
            f.body.ops[3] = bad;
            assert!(f.compile_with_stack(LAYOUT).is_err());
        }
    }

    #[test]
    fn only_a_final_check_of_the_return_pointer_against_entry_can_authorize_it() {
        let mut f = Function {
            inputs: vec![("sp".into(), Type::U32), ("restored".into(), Type::U32)],
            body: Block {
                ops: vec![Op::CheckFrame {
                    actual: Slot(1),
                    expected: Slot(0),
                }],
                exit: Exit::ReturnWithStack {
                    value: 0u32.into(),
                    pointer: Slot(1),
                },
            },
        };
        let code = f.compile_with_stack(LAYOUT).unwrap();
        assert!(code.checks_frame);
        assert_eq!(code.used_inputs, [0, 1]);
        assert!(code.source.contains("FrameError"));
        f.body.ops.push(Op::StoreFence);
        assert!(f.compile_with_stack(LAYOUT).is_err());
        f.body.ops.pop();
        for (actual, expected) in [
            (Slot(0), Slot(0)),
            (Slot(1), Slot(1)),
            (Slot(1), 4u32.into()),
        ] {
            f.body.ops[0] = Op::CheckFrame { actual, expected };
            assert!(f.compile_with_stack(LAYOUT).is_err());
        }
    }

    #[test]
    fn a_reloaded_size_does_not_cancel_even_at_the_same_address() {
        let mut frame = Frame::new(LAYOUT, &[Type::U32]).unwrap();
        let load = Op::Load {
            address: Slot(0),
            ty: Type::U32,
        };
        frame.push(load);
        frame.push(Op::Binary(Add, Slot(0), Slot(1)));
        frame.push(load);
        frame.push(Op::Binary(Sub, Slot(2), Slot(3)));
        assert_eq!(frame.offset(Slot(4)), None);
        frame.push(Op::Binary(Sub, Slot(2), Slot(1)));
        assert_eq!(frame.offset(Slot(5)), Some(0));
    }
}

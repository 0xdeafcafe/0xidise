/// Why a guest access or call gave up. Pass it on with `?`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    /// The original would have stopped here, or a limit was reached.
    Limit,
    Divide(DivideError),
    Frame(FrameError),
    Target(TargetError),
}
impl From<DivideError> for Stop {
    fn from(e: DivideError) -> Self {
        Self::Divide(e)
    }
}
impl From<FrameError> for Stop {
    fn from(e: FrameError) -> Self {
        Self::Frame(e)
    }
}
impl From<TargetError> for Stop {
    fn from(e: TargetError) -> Self {
        Self::Target(e)
    }
}

/// What a guest function left behind.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Returned {
    pub eax: u32,
    pub edx: u32,
    /// Top of the x87 stack, or zero if the callee returned none.
    pub st0: f64,
}

/// Guest memory and the original functions, owned by the tool.
pub struct Guest(());

impl Guest {
    fn ask(&mut self, request: std::fmt::Arguments) -> Result<[u64; 3], Stop> {
        use std::io::Write;
        let mut out = std::io::stdout().lock();
        writeln!(out, "\n\u{1}{request}").and_then(|()| out.flush()).expect("tool has gone");
        let mut line = String::new();
        std::io::stdin().read_line(&mut line).expect("tool has gone");
        let mut words = line.split_whitespace().map(|w| u64::from_str_radix(w, 16).unwrap());
        words.next().map_or(Err(Stop::Limit), |a| {
            Ok([a, words.next().unwrap_or(0), words.next().unwrap_or(0)])
        })
    }

    /// Run the original at `target`. Name each register it takes, such as
    /// `("ecx", this)`. Stack arguments come in declaration order.
    pub fn call(
        &mut self,
        target: u32,
        registers: &[(&str, u32)],
        stack: &[u32],
    ) -> Result<Returned, Stop> {
        let mut request = format!("c {target:x} {}", registers.len());
        for (name, value) in registers {
            request += &format!(" {name} {value:x}");
        }
        for value in stack {
            request += &format!(" {value:x}");
        }
        let [eax, edx, st0] = self.ask(format_args!("{request}"))?;
        let st0 = f64::from_bits(st0);
        Ok(Returned { eax: eax as u32, edx: edx as u32, st0 })
    }
}

impl Memory for Guest {
    type Error = Stop;
    fn read(&mut self, address: u32, width: u8) -> Result<u32, Stop> {
        Ok(self.ask(format_args!("r {address:x} {width:x}"))?[0] as u32)
    }
    fn write(&mut self, address: u32, width: u8, value: u32) -> Result<(), Stop> {
        self.ask(format_args!("w {address:x} {width:x} {value:x}")).map(drop)
    }
}

/// Every argument goes on the stack.
impl Host for Guest {
    fn dispatch(&mut self, _: Transfer, target: u32, arguments: &[u32]) -> Result<u32, Stop> {
        Ok(self.call(target, &[], arguments)?.eax)
    }
}

fn main() {
    let mut line = String::new();
    while std::io::stdin().read_line(&mut line).is_ok_and(|n| n != 0) {
        let words: Vec<u32> = line
            .split_whitespace()
            .map(|w| u32::from_str_radix(w, 16).unwrap())
            .collect();
        line.clear();
        let call = std::panic::AssertUnwindSafe(|| rewrite::replay_adapter::replay_entry(&mut Guest(()), &words));
        match std::panic::catch_unwind(call) {
            Ok(Some(answer)) => println!("\n\u{1}d {answer:x}"),
            Ok(None) => println!("\n\u{1}e"),
            Err(_) => println!("\n\u{1}p"),
        }
    }
}

// Wrap the generated client. Run examples/hooks/run.sh to build both halves.
include!("generated.rs");

#[derive(Default)]
struct Ram(std::collections::BTreeMap<u32, u32>);

impl Memory for Ram {
    type Error = u32;
    fn read(&mut self, address: u32, width: u8) -> Result<u32, u32> {
        if width != 4 {
            return Err(address);
        }
        self.0.get(&address).copied().ok_or(address)
    }
    fn write(&mut self, address: u32, width: u8, value: u32) -> Result<(), u32> {
        if width != 4 {
            return Err(address);
        }
        self.0.insert(address, value);
        Ok(())
    }
}

fn main() -> std::io::Result<()> {
    let mut hooks = Hooks::new(Ram::default());
    eprintln!("Enter strict, fallback <i32>, bind or quit. The client adds one to Query(32, -1).");
    for line in std::io::stdin().lines() {
        let line = line?;
        match line.split_whitespace().collect::<Vec<_>>().as_slice() {
            ["quit"] => break,
            ["strict"] => {
                hooks.on_query.unbind();
                hooks.on_query.fallback = None;
            }
            ["fallback", n] if let Ok(value) = n.parse() => {
                hooks.on_query.unbind();
                hooks.on_query.fallback = Some(value);
            }
            ["bind"] => hooks
                .on_query
                .bind(|_, (token, delta)| Ok((token as i32).wrapping_add(delta))),
            _ => {
                eprintln!("Expected strict, fallback <i32>, bind or quit");
                continue;
            }
        }
        println!("{:?}", sub_10001000(0x1000, &mut hooks));
    }
    Ok(())
}

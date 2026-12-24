// Wrap the generated client. Run examples/hooks/run.sh to build both halves.
include!("generated.rs");

include!("ram.rs");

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

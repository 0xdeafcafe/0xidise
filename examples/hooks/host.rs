// Wrap the generated client. Run examples/hooks/run.sh to build both halves.
include!("generated.rs");

include!("ram.rs");

fn main() -> std::io::Result<()> {
    let mut hooks = Hooks::new(Ram::default());
    let usage = "Enter strict, reload <path>, fallback <i32>, bind, unbind or quit.";
    eprintln!("{usage} The client adds one to Query(32, -1).");
    for line in std::io::stdin().lines() {
        let line = line?;
        match line.split_whitespace().collect::<Vec<_>>().as_slice() {
            ["quit"] => break,
            ["strict"] => {
                hooks.on_query.unbind();
                hooks.on_query.fallback = None;
                hooks.reload_fallbacks("").unwrap();
            }
            ["reload", path] => {
                let result = std::fs::read_to_string(path)
                    .map_err(|e| e.to_string())
                    .and_then(|text| hooks.reload_fallbacks(&text));
                if let Err(error) = result {
                    eprintln!("{path} — {error}");
                    continue;
                }
            }
            ["unbind"] => {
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
                eprintln!("{usage}");
                continue;
            }
        }
        println!("{:?}", sub_10001000(0x1000, &mut hooks));
    }
    Ok(())
}

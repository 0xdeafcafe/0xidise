use oxidise::synth::{Expr, Network, OPS, PROBES, Signature};
use std::hint::black_box;
use std::io::{self, BufRead};
use std::time::Instant;

fn main() -> Result<(), String> {
    match std::env::args().nth(1).as_deref() {
        Some("probes") => println!("{}", PROBES.map(|x| x.to_string()).join(" ")),
        Some("neural") => {
            let net = Network::train();
            batch(|s| net.propose(s))?;
        }
        Some("search") => batch(Signature::search)?,
        Some("bench") => benchmark(),
        _ => return Err("Usage: oxidise probes | neural | search | bench".into()),
    }
    Ok(())
}

fn batch(propose: impl Fn(&Signature) -> Option<Expr>) -> Result<(), String> {
    let mut count = 0;
    for line in io::stdin().lock().lines() {
        let line = line.map_err(|e| e.to_string())?;
        count += 1;
        let words = line
            .split_whitespace()
            .map(str::parse::<u32>)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| format!("line {count}: {e}"))?;
        let sig =
            Signature(words.try_into().map_err(|_| {
                format!("line {count}: expected {} decimal u32 values", PROBES.len())
            })?);
        match propose(&sig) {
            Some(expr) => println!("{}", expr.rust()),
            None => println!("unsupported"),
        }
    }
    if count == 0 {
        return Err("empty batch".into());
    }
    Ok(())
}

fn benchmark() {
    let start = Instant::now();
    let net = Network::train();
    println!("Training once per batch took {:?}", start.elapsed());
    let mut cases = vec![];
    for op in OPS {
        for k in (2..=256)
            .step_by(2)
            .chain((1..=128u32).map(|i| i.wrapping_mul(0x9e37_79ba)))
        {
            let target = Expr { op, k };
            cases.push((Signature::observe(|x| target.eval(x)), target));
        }
    }
    let measure = |name: &str, propose: &dyn Fn(&Signature) -> Option<Expr>| {
        let mut exact = 0;
        let mut missed = 0;
        for (sig, target) in &cases {
            match propose(sig) {
                Some(e) if e == *target => exact += 1,
                None => missed += 1,
                Some(_) => (),
            }
        }
        let mut times = [0.; 7];
        for ns in &mut times {
            let start = Instant::now();
            for _ in 0..16 {
                for (sig, _) in &cases {
                    black_box(propose(black_box(sig)).map(Expr::rust));
                }
            }
            *ns = start.elapsed().as_nanos() as f64 / (16 * cases.len()) as f64;
        }
        times.sort_by(f64::total_cmp);
        println!(
            "{name}: {exact}/{} exact expressions, {missed} unsupported, {} other probe matches, median {:.1} ns/input",
            cases.len(),
            cases.len() - exact - missed,
            times[3]
        );
    };
    measure("neural", &|sig| net.propose(sig));
    measure("search", &Signature::search);
}

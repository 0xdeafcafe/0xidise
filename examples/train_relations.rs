//! One network, disjoint synthetic graph families for fitting, selection
//! and testing. Run offline. Only the selected parameters go to stdout.
#[path = "../src/ir/relations/features.rs"]
#[allow(dead_code)]
mod features;
#[path = "../src/mlp.rs"]
#[allow(dead_code)]
mod mlp;

use features::{Evidence, MIN_SCORE, Model, predict};
use std::io::{self, Write};

#[derive(Clone, Copy)]
enum Family {
    Pool,
    Service,
    Listener,
    Registry,
    Adapter,
    Plugin,
}

struct Node {
    owner: u32,
    slot: Option<u32>,
    order: u32,
    roots: u32,
    calls: u32,
    strings: u32,
}

struct Pair {
    input: [f32; 9],
    same: bool,
}

// A graph contains distinct owners of layout-compatible records. Resource
// nodes are bit positions. Bit 0 is shared infrastructure. Owner-specific
// neighbourhoods may be incomplete, just as in an incomplete lift.
fn graph(r: &mut impl FnMut() -> u32, kind: Family, out: &mut Vec<Pair>) {
    let count = if matches!(kind, Family::Plugin) {
        3 + r() % 7
    } else {
        2 + r() % 5
    };
    let peers = 3 + r() % 14;
    let fields = 1 + r() % 8;
    let topics = r() % (peers + 1);
    // Each family has a different mix of observable relationships.
    let (global, call, text, slot, common_root) = match kind {
        Family::Pool => (85, 15, 5, 95, 85),
        Family::Service => (45, 93, 30, 30, 15),
        Family::Listener => (10, 30, 97, 88, 30),
        Family::Registry => (4, 8, 8, 98, 97),
        Family::Adapter => (70, 60, 35, 75, 55),
        Family::Plugin => (36, 72, 48, 90, 86),
    };
    let shared_slot = r().is_multiple_of(10);
    let shared_order = r().is_multiple_of(20);
    let mut nodes = Vec::new();
    for _ in 0..peers {
        let owner = r() % count;
        let mut edges = |probability, noise| {
            let common = u32::from(r() % 100 < noise);
            let private = if r() % 100 < probability {
                let more = u32::from(r().is_multiple_of(3));
                (1 + more * 2) << (1 + 2 * owner)
            } else {
                0
            };
            common | private
        };
        let roots = edges(global, common_root);
        let calls = edges(call, 23);
        let strings = edges(text, 16);
        // Unrelated interfaces can reuse the same slot number. Small
        // layouts also have very few distinct access permutations.
        let slot = (r() % 100 < slot).then_some(if shared_slot { 0 } else { owner });
        let order = if shared_order || fields < 3 {
            0
        } else if r() % 100 < 90 {
            owner
        } else {
            count + r() % 4
        };
        let node = Node {
            owner,
            slot,
            order,
            roots,
            calls,
            strings,
        };
        for a in &nodes {
            out.push(pair(a, &node, fields, peers, topics));
        }
        nodes.push(node);
    }
}

fn pair(a: &Node, b: &Node, fields: u32, peers: u32, topics: u32) -> Pair {
    let roots = a.roots & b.roots;
    let e = Evidence {
        fields: fields as usize,
        peers: peers as usize,
        topics: topics as usize,
        shared_globals: roots.count_ones() as usize,
        shared_callees: (a.calls & b.calls).count_ones() as usize,
        same_slot: a.slot.is_some() && a.slot == b.slot,
        shared_strings: (a.strings & b.strings).count_ones() as usize,
        same_access: a.order == b.order,
        ubiquitous: roots == 1,
    };
    Pair {
        input: e.input(),
        same: a.owner == b.owner,
    }
}

fn corpus(seed: u32, kinds: &[Family], n: usize) -> Vec<Pair> {
    let mut r = mlp::generator(seed);
    let mut rows = vec![];
    for i in 0..n {
        graph(&mut r, kinds[i % kinds.len()], &mut rows);
    }
    rows
}

fn evaluate(net: &Model, rows: &[Pair], split: &str, step: usize) -> f64 {
    let (mut tp, mut fp, mut missed) = (0, 0, 0);
    for row in rows {
        match (predict(net, &row.input) >= MIN_SCORE, row.same) {
            (true, true) => tp += 1,
            (true, false) => fp += 1,
            (false, true) => missed += 1,
            _ => {}
        }
    }
    let precision = tp as f64 / (tp + fp).max(1) as f64;
    let recall = tp as f64 / (tp + missed).max(1) as f64;
    eprintln!(
        "{split} step={step} rows={} tp={tp} fp={fp} fn={missed} precision={precision:.5} recall={recall:.5}",
        rows.len()
    );
    // F0.5 selects a checkpoint. Only validation participates in selection.
    5. * tp as f64 / (5 * tp + 4 * fp + missed).max(1) as f64
}

fn main() -> io::Result<()> {
    use Family::*;
    let train = corpus(0x5aca_223a, &[Pool, Service, Listener, Registry], 2400);
    let valid = corpus(0x91bd_752d, &[Adapter], 400);
    let mut r = mlp::generator(0xa6e3_38e8);
    let mut net = Model::new(&mut r);
    let mut best = (-1., 0, Vec::new());
    eprintln!("training rows={} cutoff={MIN_SCORE}", train.len());
    for step in 1..=100_000 {
        let row = &train[r() as usize % train.len()];
        net.update_with_rate(
            &row.input,
            usize::from(row.same),
            0.02 / (1. + step as f32 / 40_000.),
        );
        if step % 5000 == 0 {
            let q = evaluate(&net, &valid, "validation", step);
            if q > best.0 {
                best = (q, step, net.parameters().map(|p| *p).collect());
            }
        }
    }
    for (p, w) in net.parameters().zip(best.2) {
        *p = w;
    }
    evaluate(
        &net,
        &corpus(0x81d0_a6bc, &[Plugin], 800),
        "held_out",
        best.1,
    );
    let mut output = io::stdout().lock();
    for p in net.parameters() {
        output.write_all(&p.to_le_bytes())?;
    }
    Ok(())
}

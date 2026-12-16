//! Learn which terms describe a subsystem from synthetic cross-references.
#[path = "../src/ir/topics/features.rs"]
#[allow(dead_code)] // Training uses only the inputs and the target token.
mod features;
#[path = "../src/mlp.rs"]
mod mlp;
use features::{Model, StringIndex};
use std::io::{self, Write};

fn main() -> io::Result<()> {
    let mut random = mlp::generator(0xa859_1337);
    let mut model = Model::new(&mut random);
    let topics = ["parcel", "orchard", "quartz", "teapot", "station", "carpet"];
    for _ in 0..1600 {
        let mut index = StringIndex::default();
        let n = 2 + random() % 5;
        let size = 2 + random() % 4;
        for i in 0..n {
            let topic = topics[i as usize];
            let style = random() % 4;
            for k in 0..size {
                let id = i * size + k;
                let action = ["begin", "advance", "draw", "stop", "prepare"][k as usize];
                let message = match style {
                    0 => format!("{topic}_{action}"),
                    1 => format!("src/{topic}/{action}.rs"),
                    2 => format!("[{topic}] {action} failed"),
                    _ => format!("failed to {action} {topic}"),
                };
                index.reference(id, &message);
                if random().is_multiple_of(3) {
                    index.reference(id, "runtime failure");
                }
                if random().is_multiple_of(2) {
                    index.reference(id, &format!("log/diagnostic_{id}.cpp"));
                }
                if random().is_multiple_of(4) {
                    index.reference(id, &format!("cannot open resource {k}"));
                }
                if !random().is_multiple_of(3) {
                    index.call(id, i * size + (k + 1) % size);
                }
                if random().is_multiple_of(5) {
                    index.call(id, (id + size) % (n * size));
                }
            }
        }
        for c in index.candidates() {
            let label = usize::from(c.token == topics[(c.id / size) as usize]);
            model.update(&c.input, label);
        }
    }
    // Randomise order, cross-module calls and the fraction of labelled
    // functions independently. Include an unlabelled shared utility.
    let mut context = features::ContextModel::new(&mut random);
    for _ in 0..1800 {
        let mut graph = StringIndex::default();
        let size = 5 + random() % 8;
        let end = 4 * size;
        let mut order: Vec<_> = (0..end).collect();
        let mut seeds = std::collections::BTreeMap::new();
        let shuffled = random() % 3;
        for id in 0..end {
            let group = id / size;
            if random() % 10 < 4 {
                seeds.insert(
                    id,
                    (
                        topics[group as usize],
                        if random().is_multiple_of(4) { 0.96 } else { 1. },
                    ),
                );
            }
            if !random().is_multiple_of(4) {
                graph.call(id, group * size + random() % size);
            }
            if random().is_multiple_of(4) {
                graph.call(id, random() % end);
            }
            if random().is_multiple_of(3) {
                graph.call(id, end);
            }
            if shuffled == 1 && random().is_multiple_of(3) {
                order.swap(id as usize, (random() % end) as usize);
            }
        }
        if shuffled != 2 {
            graph.function_order(order);
        }
        for c in graph.context(&seeds) {
            let correct = c.id != end && c.token == topics[(c.id / size) as usize];
            context.update(&c.input, usize::from(correct));
        }
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    for w in model.parameters().chain(context.parameters()) {
        out.write_all(&w.to_le_bytes())?;
    }
    out.flush()
}

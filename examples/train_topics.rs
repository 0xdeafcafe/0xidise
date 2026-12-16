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
    let mut direction = train_direction(&mut random, &topics);
    let mut out = io::BufWriter::new(io::stdout().lock());
    for w in model
        .parameters()
        .chain(context.parameters())
        .chain(direction.parameters())
    {
        out.write_all(&w.to_le_bytes())?;
    }
    out.flush()
}

// Give the same undirected star several meanings. A function inside a
// subsystem can be called from it and delegate work back into it. External
// clients, imported helpers and shared dispatchers supply counterexamples.
fn train_direction(random: &mut impl FnMut() -> u32, topics: &[&str]) -> features::DirectionModel {
    let mut model = features::DirectionModel::new(random);
    for _ in 0..6000 {
        let mut graph = StringIndex::default();
        let mut seeds = std::collections::BTreeMap::new();
        let groups = 2 + random() % 3;
        // A quarter have no owner. Randomise the owner independently of
        // topic order, number of functions and helper/client orientation.
        let owner = (!random().is_multiple_of(4)).then(|| random() % groups);
        let width = 2 + random() % 4;
        let balanced = random().is_multiple_of(2);
        let mut id = 0;
        for g in 0..groups {
            let size = if balanced { width } else { 2 + random() % 4 };
            let client = random().is_multiple_of(2);
            for n in 0..size {
                id += 1;
                seeds.insert(id, (topics[g as usize], 1.));
                let incoming = match (owner == Some(g), n) {
                    (false, _) | (true, 0) => client,
                    (true, 1) => !client,
                    _ => random().is_multiple_of(2),
                };
                if incoming {
                    graph.call(id, 0);
                } else {
                    graph.call(0, id);
                }
            }
        }
        for c in graph.context(&seeds) {
            let correct = owner.is_some_and(|g| c.token == topics[g as usize]);
            model.update(&c.direction.unwrap(), usize::from(correct));
        }
    }
    model
}

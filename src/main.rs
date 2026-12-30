use oxidise::hybrid::{CHECKS, Engine, Observations, benchmark_cases};
use oxidise::synth::{Expr, Network, OPS, PROBES, Signature};
use std::hint::black_box;
use std::io::{self, BufRead};
use std::path::Path;
use std::time::Instant;

fn main() -> Result<(), String> {
    let mode = std::env::args().nth(1).unwrap_or_default();
    match mode.as_str() {
        "binary" => binary()?,
        "replay" => replay()?,
        // Some lifted functions are nested deeply.
        "clean" if std::env::args().any(|a| a == "--all") => {
            let thread = std::thread::Builder::new().stack_size(512 << 20);
            let work = thread.spawn(clean).map_err(|e| e.to_string())?;
            work.join().map_err(|_| "the export panicked")??;
        }
        "clean" => clean()?,
        "check" => {
            let args: Vec<_> = std::env::args_os().skip(2).collect();
            let (dir, baseline) = match args.as_slice() {
                [dir] => (dir, None),
                [dir, flag, base] if flag == "--against" => (dir, Some(base)),
                _ => return Err("Usage: oxidise check DIR [--against BEFORE]".into()),
            };
            let check = |p: &std::ffi::OsString| {
                oxidise::ir::check_project(std::path::Path::new(p))
                    .map_err(|e| format!("{}: {e}", std::path::Path::new(p).display()))
            };
            let result = check(dir)?;
            oxidise::ir::check_lengths(std::path::Path::new(dir)).map_err(|e| e.to_string())?;
            if let Some(base) = baseline {
                result.compare(&check(base)?).map_err(|e| e.to_string())?;
                println!("Same definitions and direct call targets by guest address");
            }
            println!(
                "{} definitions, {} direct calls, {} cross-crate calls checked",
                result.functions, result.calls, result.cross_crate
            );
        }
        "facts" => {
            let usage = "Usage: oxidise facts FILE --source NAME";
            let args: Vec<_> = std::env::args().skip(2).collect();
            let [file, flag, source] = &args[..] else {
                return Err(usage.into());
            };
            if flag != "--source" || source.contains(char::is_whitespace) {
                return Err(usage.into());
            }
            let text = std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
            print!("{}", oxidise::facts::annotations(&text, source)?);
        }
        "trace" | "trace-guided" => trace(mode == "trace-guided")?,
        "probes" | "inputs" => {
            let mut xs = PROBES.to_vec();
            if mode == "inputs" {
                xs.extend(CHECKS);
            }
            println!(
                "{}",
                xs.iter().map(u32::to_string).collect::<Vec<_>>().join(" ")
            );
        }
        "neural" => {
            let net = Network::train();
            batch(false, |sig, _| net.propose(sig).map(Expr::rust))?;
        }
        "search" => batch(false, |sig, _| sig.search().map(Expr::rust))?,
        "hybrid" | "enumerate" => {
            let engine = Engine::default();
            batch(true, |sig, checks| {
                engine
                    .solve(
                        &Observations {
                            signature: *sig,
                            checks: checks.try_into().unwrap(),
                        },
                        mode == "hybrid",
                        |_| true,
                    )
                    .program
                    .map(|p| p.rust())
            })?;
        }
        "bench" => {
            benchmark();
            compare();
        }
        _ => {
            return Err(
                "Usage: oxidise binary IMAGE [--out DIR | --stdout] [--linux-runner] [--unwind-entries] [--entries FILE] [--match-reference ELF] [--profile FILE] [--externals FILE] [--signatures FILE] [--owners DIR] [--layout FILE] [--facts FILE]... [--native FILE] [--bridge-calls] [--frame-blocks] [--block-loops] [--stack-results] [--partial-cleanup] [--sites] [--replay-text [--existing DIR] [--only FILE] [--callees] [--machine-code]] [--recover-frames] [--drop-results] [--early-exits] [--name-by-rule] [--learned-reconstruction] [--learned-cleanup] [--recover-structure] [--hooks] [--stubs] [--report FILE] [--controls FILE]\n       oxidise replay IMAGE ENTRY REWRITE.rs [--function NAME] [--bind FILE.rs] [--root DIR] [--signatures FILE] [--profile FILE] [--cases N] [--inputs FILE] [--record FILE]\n       oxidise clean IMAGE --out DIR [--entries FILE] [--signatures FILE] [--names FILE] [--profile FILE]\n       oxidise facts FILE --source NAME\n       oxidise check DIR [--against BEFORE]\n       oxidise (trace | trace-guided) [--hint U32]... [--compact] [--refine FILE] [--limit N] | inputs | hybrid | enumerate | probes | neural | search | bench"
                    .into(),
            );
        }
    }
    Ok(())
}

fn binary() -> Result<(), String> {
    let mut args = std::env::args_os().skip(2);
    let usage = "Usage: oxidise binary IMAGE [--out DIR | --stdout] [--linux-runner] [--unwind-entries] [--entries FILE] [--match-reference ELF] [--profile FILE] [--externals FILE] [--signatures FILE] [--owners DIR] [--layout FILE] [--facts FILE]... [--native FILE] [--bridge-calls] [--frame-blocks] [--block-loops] [--stack-results] [--partial-cleanup] [--sites] [--replay-text [--existing DIR] [--only FILE] [--callees] [--machine-code]] [--recover-frames] [--drop-results] [--early-exits] [--name-by-rule] [--learned-reconstruction] [--learned-cleanup] [--recover-structure] [--hooks] [--stubs] [--report FILE] [--controls FILE]";
    let path = args.next().ok_or(usage)?;
    let (mut output, mut stdout) = (None, false);
    let (mut config, mut report, mut controls) = (None, None, None);
    let mut reference = None;
    let mut entries = None;
    let (mut existing, mut only) = (None, None);
    let (mut callees, mut machine_code) = (false, false);
    let mut stubs = false;
    let mut frames = false;
    let (mut block_loops, mut stack_results, mut partial) = (false, false, false);
    let (mut sites, mut recover, mut dropped) = (false, false, false);
    let (mut replay, mut by_rule, mut early) = (false, false, false);
    let mut learned = false;
    let mut cleanup = false;
    let mut structure = false;
    let mut linux_runner = false;
    let mut unwind = false;
    let mut facts = Vec::new();
    let mut signatures = None;
    let mut owners = None;
    let mut layout = None;
    let mut native = None;
    let (mut external, mut hooks, mut bridge) = (None, false, false);
    while let Some(flag) = args.next() {
        let slot = if flag == "--stdout" && !stdout {
            stdout = true;
            continue;
        } else if flag == "--linux-runner" && !linux_runner {
            linux_runner = true;
            continue;
        } else if flag == "--unwind-entries" && !unwind {
            unwind = true;
            continue;
        } else if flag == "--match-reference" {
            &mut reference
        } else if flag == "--entries" {
            &mut entries
        } else if flag == "--callees" && !callees {
            callees = true;
            continue;
        } else if flag == "--machine-code" && !machine_code {
            machine_code = true;
            continue;
        } else if flag == "--existing" {
            &mut existing
        } else if flag == "--only" {
            &mut only
        } else if flag == "--out" {
            &mut output
        } else if flag == "--learned-reconstruction" && !learned {
            learned = true;
            continue;
        } else if flag == "--recover-structure" && !structure {
            structure = true;
            continue;
        } else if flag == "--learned-cleanup" && !cleanup {
            cleanup = true;
            continue;
        } else if flag == "--frame-blocks" && !frames {
            frames = true;
            continue;
        } else if flag == "--block-loops" && !block_loops {
            block_loops = true;
            continue;
        } else if flag == "--stack-results" && !stack_results {
            stack_results = true;
            continue;
        } else if flag == "--sites" && !sites {
            sites = true;
            continue;
        } else if flag == "--replay-text" && !replay {
            replay = true;
            continue;
        } else if flag == "--recover-frames" && !recover {
            recover = true;
            continue;
        } else if flag == "--early-exits" && !early {
            early = true;
            continue;
        } else if flag == "--name-by-rule" && !by_rule {
            by_rule = true;
            continue;
        } else if flag == "--drop-results" && !dropped {
            dropped = true;
            continue;
        } else if flag == "--partial-cleanup" && !partial {
            partial = true;
            continue;
        } else if flag == "--bridge-calls" && !bridge {
            bridge = true;
            continue;
        } else if flag == "--stubs" && !stubs {
            stubs = true;
            continue;
        } else if flag == "--hooks" && !hooks {
            hooks = true;
            continue;
        } else if flag == "--facts" {
            facts.push(std::path::PathBuf::from(args.next().ok_or(usage)?));
            continue;
        } else if flag == "--signatures" {
            &mut signatures
        } else if flag == "--owners" {
            &mut owners
        } else if flag == "--native" {
            &mut native
        } else if flag == "--layout" {
            &mut layout
        } else if flag == "--externals" {
            &mut external
        } else if flag == "--profile" {
            &mut config
        } else if flag == "--report" {
            &mut report
        } else if flag == "--controls" {
            &mut controls
        } else {
            return Err(usage.into());
        };
        if slot.replace(args.next().ok_or(usage)?).is_some() {
            return Err(format!("duplicate option {}", flag.display()));
        }
    }
    if stdout && stubs {
        return Err("--stubs requires workspace output".into());
    }
    hooks |= stubs;
    bridge |= stubs;
    if stdout && linux_runner {
        return Err("--linux-runner requires workspace output".into());
    }
    if stdout && reference.is_some() {
        return Err("--match-reference requires workspace output".into());
    }
    if stdout && output.is_some() {
        return Err("choose --out DIR or --stdout".into());
    }
    if !replay && (callees || machine_code || existing.is_some() || only.is_some()) {
        return Err(
            "--existing, --only, --callees and --machine-code require --replay-text".into(),
        );
    }
    let only = match only {
        Some(file) => {
            let error = |e: String| format!("{}: {e}", std::path::Path::new(&file).display());
            let text = std::fs::read_to_string(&file).map_err(|e| error(e.to_string()))?;
            let ids = text.split_whitespace().map(|w| u32::from_str_radix(w, 16));
            let ids = ids.collect::<Result<std::collections::BTreeSet<_>, _>>();
            Some(ids.map_err(|e| error(e.to_string()))?)
        }
        None => None,
    };
    // Normal workspace exports use the readability passes. An explicit
    // profile remains authoritative, as does the raw stdout workflow.
    if !stdout && config.is_none() {
        structure = true;
        cleanup = true;
    }
    let mut profile = if let Some(file) = config {
        let text =
            std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        oxidise::binary::Profile::from_toml(&text)
            .map_err(|e| format!("{}: {e}", file.display()))?
    } else {
        oxidise::binary::Profile::default()
    };
    profile.analysis.bridge_calls |= bridge;
    profile.analysis.frame_blocks |= frames;
    profile.analysis.block_loops |= block_loops;
    profile.analysis.stack_results |= stack_results;
    profile.analysis.partial_cleanup |= partial;
    profile.analysis.access_sites |= sites;
    profile.analysis.replay_text |= replay;
    profile.analysis.recover_frames |= recover;
    profile.analysis.drop_results |= dropped;
    profile.analysis.early_exits |= early;
    profile.analysis.name_by_rule |= by_rule;
    profile.analysis.learned_reconstruction |= learned;
    profile.analysis.learned_cleanup |= cleanup;
    profile.analysis.structural_recovery |= structure;
    profile.analysis.unwind_entries |= unwind;
    let bytes = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut external = if let Some(file) = external {
        let text =
            std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        oxidise::binary::Externals::from_toml(&text)
            .map_err(|e| format!("{}: {e}", file.display()))?
    } else if hooks && !profile.analysis.bridge_calls {
        return Err("--hooks requires --externals FILE or bridge calls".into());
    } else {
        oxidise::binary::Externals::default()
    };
    if let Some(file) = entries {
        let text =
            std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        external
            .add_entries(&text)
            .map_err(|e| format!("{}: {e}", file.display()))?;
    }
    let matches = if let Some(file) = reference {
        let input = std::fs::read(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        let found = oxidise::retrieval::compare(&input, &bytes)
            .map_err(|e| format!("--match-reference: {e}"))?;
        eprintln!(
            "{} review suggestions from {} eligible reference functions",
            found.suggestions(),
            found.candidates()
        );
        Some(found)
    } else {
        None
    };
    if owners.is_some() && signatures.is_none() {
        return Err("--owners requires --signatures".into());
    }
    let mut known = oxidise::facts::Facts::default();
    for file in &facts {
        let error = |e: String| format!("{}: {e}", file.display());
        let text = std::fs::read_to_string(file).map_err(|e| error(e.to_string()))?;
        known.add(&text).map_err(error)?;
    }
    if linux_runner && !facts.is_empty() {
        return Err("--facts cannot be combined with --linux-runner".into());
    }
    if layout.is_some() && signatures.is_none() {
        return Err("--layout requires --signatures".into());
    }
    let native = if let Some(file) = native {
        let error = |e: String| format!("{}: {e}", file.display());
        let text = std::fs::read_to_string(&file).map_err(|e| error(e.to_string()))?;
        oxidise::native::Native::from_tsv(&text).map_err(error)?
    } else {
        Default::default()
    };
    let mut result = if let Some(file) = signatures {
        if linux_runner {
            return Err("--signatures cannot be combined with --linux-runner".into());
        }
        let text =
            std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        let mut table = oxidise::signatures::Table::from_tsv(&text)
            .map_err(|e| format!("{}: {e}", file.display()))?;
        if let Some(file) = layout {
            let text =
                std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
            table
                .lay_out(&text)
                .map_err(|e| format!("{}: {e}", file.display()))?;
        }
        let owners = (owners.as_deref())
            .map(|dir| oxidise::owners::Table::load(dir.as_ref()))
            .transpose()?;
        oxidise::binary::translate_with_knowledge(
            &bytes,
            &profile,
            &external,
            Some(table),
            owners,
            known,
        )?
    } else if linux_runner {
        oxidise::binary::translate_linux(&bytes, &profile, &external)?
    } else {
        oxidise::binary::translate_with_knowledge(&bytes, &profile, &external, None, None, known)?
    };
    result.native = native;
    if result.signatures.is_some() {
        eprintln!(
            "{} signatures applied, {} contradicted by the code",
            result.graph.contracts.len(),
            result.graph.conflicts.len()
        );
    }
    if let (Some(report), Some(dir)) = (&result.graph.owners, &owners) {
        let dir = std::path::Path::new(dir);
        for (name, text) in [
            ("rejects.tsv", report.rejects_tsv()),
            ("owner_sites.tsv", report.sites_tsv()),
            ("usage-fields.tsv", report.usage_tsv()),
            ("field-renames.tsv", report.renames_tsv()),
        ] {
            let path = dir.join(name);
            std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
        }
        let total =
            |f: fn(&oxidise::owners::Sites) -> u32| report.sites.values().map(f).sum::<u32>();
        eprintln!(
            "{} accesses through declared owners, {} refused, {} through owners without fields, {} untyped, {} unknown addresses. {} table rows matched nothing. See {}",
            total(|s| s.typed),
            total(|s| s.rejected),
            total(|s| s.undeclared),
            total(|s| s.untyped),
            total(|s| s.unknown),
            report.unmatched.len(),
            dir.join("rejects.tsv").display()
        );
    }
    if let Some(report) = &result.graph.owners {
        let mut rules = std::collections::BTreeMap::<_, usize>::new();
        for access in report.accesses.iter().filter(|a| a.ty.is_some()) {
            *rules.entry(access.rule).or_default() += 1;
        }
        let rules: Vec<_> = rules.iter().map(|(r, n)| format!("{r} {n}")).collect();
        eprintln!("typed accesses by rule: {}", rules.join(", "));
    }
    let count = result.graph.functions.len();
    eprintln!(
        "{} entry {:#x}, {} instructions, {count}/{} candidates emitted, {} views, {} skipped",
        result.format,
        result.entry,
        result.instructions,
        count + result.skipped.len(),
        result.graph.structs.len(),
        result.skipped.len()
    );
    let checks = result
        .graph
        .functions
        .values()
        .filter(|f| f.checks_frame)
        .count();
    if checks != 0 {
        eprintln!(
            "{checks} entries check the return stack at runtime, including checks in callees"
        );
    }
    let targets = result
        .graph
        .functions
        .values()
        .filter(|f| f.checks_target)
        .count();
    if targets != 0 {
        eprintln!("{targets} entries check control-flow targets, including checks in callees");
    }
    let blocks = result.frame_blocks.len();
    if blocks != 0 {
        eprintln!("{blocks} of these are continuations requiring a live frame");
    }
    let machine = result
        .graph
        .functions
        .values()
        .filter(|f| f.uses_machine)
        .count();
    if machine != 0 {
        eprintln!("{machine} entries use processor state through the Machine trait");
    }
    if !result.stack_results.is_empty() {
        eprintln!(
            "{} of these start inside a frame and return ESP explicitly",
            result.stack_results.len()
        );
    }
    let external = result
        .graph
        .functions
        .iter()
        .filter(|(id, f)| {
            !result.frame_blocks.contains_key(*id) && f.calls_host && !f.calls_word_host
        })
        .count();
    if profile.analysis.bridge_calls || external != 0 {
        let bridged = result
            .graph
            .functions
            .iter()
            .filter(|(id, f)| !result.frame_blocks.contains_key(*id) && f.calls_word_host)
            .count();
        eprintln!(
            "{} host-free, {external} require only Host, {bridged} require WordHost for {} direct targets and {} indirect sites",
            count - bridged - external - blocks,
            result.bridges.len(),
            result.indirect_sites.len()
        );
    }
    if !result.controls.is_empty() {
        eprintln!(
            "{} control writes discovered (--controls FILE for details)",
            result.controls.len()
        );
    }
    for (path, contents) in [
        report.map(|path| (path, result.report())),
        controls.map(|path| (path, result.control_report())),
    ]
    .into_iter()
    .flatten()
    {
        use std::io::Write;
        let mut file =
            std::fs::File::create_new(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        file.write_all(contents.as_bytes())
            .map_err(|e| e.to_string())?;
    }
    if count == 0 && !linux_runner {
        return Err("no supported functions".into());
    }
    if !stdout {
        let dir = output.map(std::path::PathBuf::from).unwrap_or_else(|| {
            let mut stem = std::path::Path::new(&path)
                .file_stem()
                .unwrap_or_default()
                .to_owned();
            stem.push("-rust");
            stem.into()
        });

        if let Some(from) = &existing {
            std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            eprintln!(
                "Reading the export in {}",
                std::path::Path::new(from).display()
            );
        } else {
            let project = result
                .write_project_with_matches(&dir, hooks, matches.as_ref())
                .map_err(|e| format!("{}: {e}", dir.display()))?;
            eprintln!(
                "{} implementation crates, {} cross-crate calls. Open {}",
                project.crates,
                project.cross_crate_calls,
                dir.join("README.md").display()
            );
            let names = project.names;
            eprintln!(
                "{} locals, {} named from evidence, {} still have a generated name, {} functions kept as written",
                names.locals, names.named, names.numbered, names.declined
            );
            if result.profile.analysis.name_by_rule {
                let rules = oxidise::ir::RULES.iter().zip(names.by_rule);
                let rules: Vec<_> = rules.map(|(rule, n)| format!("{rule} {n}")).collect();
                eprintln!("Names by rule: {}", rules.join(", "));
            }
        }
        if result.profile.analysis.replay_text {
            let from = existing.as_ref().map_or(&*dir, std::path::Path::new);
            let choice = oxidise::binary::spoken::Choice {
                only: only.clone(),
                callees,
                machine_code,
            };
            let report = result.replay_text(&bytes, from, &choice)?;
            if machine_code {
                std::fs::write(dir.join("machine_replay.tsv"), report.machine_tsv())
                    .map_err(|e| e.to_string())?;
            }
            std::fs::write(dir.join("text_replay.tsv"), report.tsv()).map_err(|e| e.to_string())?;
            let show = |what: &str, only: Option<&std::collections::BTreeSet<u32>>| {
                let [checked, equal, different, unfinished, unknown, endless] = report.counts(only);
                eprintln!(
                    "{what}: {checked} checked, {equal} equal, {different} different, {endless} endless, {unfinished} never reached an end, {unknown} not runnable"
                );
            };
            show("Text replay", None);
            if !result.requested().is_empty() {
                show("Of the listed entries", Some(result.requested()));
            }
            let (blocks, entered) = report
                .blocks
                .values()
                .fold((0, 0), |(a, b), (x, y)| (a + x, b + y));
            eprintln!(
                "{entered} of {blocks} blocks entered in {} runs, {} events compared",
                report.runs, report.events
            );
        }
        if hooks && !result.graph.boundaries.is_empty() {
            eprintln!(
                "Editable stubs in {}. See {}",
                dir.join("stubs.tsv").display(),
                dir.join("STUBS.md").display()
            );
        }
        if linux_runner {
            eprintln!(
                "Linux runner uses separate Rust blocks. Keep src/load_*.bin private. Set OX_CHECK=1 at runtime to check eligible library calls."
            );
        }
        return Ok(());
    }
    use std::io::Write;
    let source = if hooks {
        result.source_with_hooks()
    } else {
        result.source()
    };
    io::stdout()
        .lock()
        .write_all(source.as_bytes())
        .map_err(|e| e.to_string())
}

fn batch(
    extended: bool,
    propose: impl Fn(&Signature, &[u32]) -> Option<String>,
) -> Result<(), String> {
    let mut count = 0;
    let width = PROBES.len() + if extended { CHECKS.len() } else { 0 };
    for line in io::stdin().lock().lines() {
        let line = line.map_err(|e| e.to_string())?;
        count += 1;
        let words = line
            .split_whitespace()
            .map(str::parse::<u32>)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| format!("line {count}: {e}"))?;
        if words.len() != width {
            return Err(format!("line {count}: expected {width} decimal u32 values"));
        }
        let (samples, checks) = words.split_at(PROBES.len());
        let sig = Signature(samples.try_into().unwrap());
        println!(
            "{}",
            propose(&sig, checks).as_deref().unwrap_or("unsupported")
        );
    }
    if count == 0 {
        return Err("empty batch".into());
    }
    Ok(())
}

fn compare() {
    let cases: Vec<_> = benchmark_cases()
        .map(|p| (Observations::observe(|x| p.eval(x)), p))
        .collect();
    let validation: Vec<_> = (0..4096u32)
        .chain((1..=4096u32).map(|i| i.wrapping_mul(0x7925_394d)))
        .filter(|x| !PROBES.contains(x) && !CHECKS.contains(x))
        .collect();
    for guided in [false, true] {
        let engine = Engine::default();
        let solve = |obs: &Observations| engine.solve(obs, guided, |_| true);
        let mut prefixes = 0;
        let mut fast = 0;
        let mut wrong = 0;
        let mut declined = 0;
        let mut rejected = 0;
        for (obs, target) in &cases {
            let r = solve(obs);
            prefixes += r.prefixes_tried;
            rejected += r.rejected;
            if let Some(p) = r.program {
                fast += usize::from(p.first.is_none());
                // Never use these results for candidate selection.
                wrong += usize::from(validation.iter().any(|&x| p.eval(x) != target.eval(x)));
            } else {
                declined += 1;
            }
        }
        let mut times = [0.; 7];
        for ns in &mut times {
            let start = Instant::now();
            for (obs, _) in &cases {
                black_box(solve(black_box(obs)).program.map(|p| p.rust()));
            }
            *ns = start.elapsed().as_nanos() as f64 / cases.len() as f64;
        }
        times.sort_by(f64::total_cmp);
        let mode = if guided { "hybrid" } else { "enumerate" };
        println!(
            "{mode}: {}/{} matched validation, {wrong} failed validation, {declined} unsupported, {fast} single, {rejected} proposals rejected, {prefixes} prefixes, median {:.1} ns/input",
            cases.len() - wrong - declined,
            cases.len(),
            times[3]
        );
    }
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

fn trace(guided: bool) -> Result<(), String> {
    use oxidise::trace::Engine;
    let mut args = std::env::args().skip(2);
    let mut hints = Vec::new();
    let mut refine = None;
    let mut compact = false;
    let mut limit = None;
    while let Some(flag) = args.next() {
        if flag == "--compact" && !compact {
            compact = true;
            continue;
        }
        if flag == "--refine" && refine.is_none() {
            refine = Some(args.next().ok_or("missing challenge file")?);
            continue;
        }
        if flag == "--limit" && limit.is_none() {
            limit = Some(
                args.next()
                    .ok_or("missing retry limit")?
                    .parse::<usize>()
                    .map_err(|_| "invalid retry limit")?,
            );
            continue;
        }
        if flag != "--hint" {
            return Err(format!("unknown or repeated trace option {flag}"));
        }
        let word = args.next().ok_or("missing u32 after --hint")?;
        let literal = match word.strip_prefix("0x") {
            Some(hex) => u32::from_str_radix(hex, 16),
            None => word.parse::<u32>(),
        };
        hints.push(literal.map_err(|_| format!("invalid u32 hint {word}"))?);
    }
    if limit.is_some() && refine.is_none() {
        return Err("--limit requires --refine".into());
    }
    let traces = read_traces(io::stdin().lock())?;
    let engine = Engine::default();
    let candidate = if let Some(path) = refine {
        let file = std::fs::File::open(&path).map_err(|e| format!("{path}: {e}"))?;
        let checks = read_traces(io::BufReader::new(file)).map_err(|e| format!("{path}: {e}"))?;
        let result = engine.refine(&traces, &checks, guided, &hints, limit.unwrap_or(16));
        eprintln!("{} counterexamples added", result.counterexamples.len());
        if let Err(e) = &result.outcome {
            eprintln!("refinement stopped: {e:?}");
        }
        result.outcome.ok()
    } else {
        engine.solve_with_hints(&traces, guided, &hints)
    };
    match candidate {
        Some(p) if compact => println!("{}", p.compact_rust().source),
        Some(p) => println!("{}", p.rust()),
        None => println!("unsupported"),
    }
    Ok(())
}

fn read_traces(input: impl BufRead) -> Result<Vec<oxidise::trace::Trace>, String> {
    use oxidise::trace::{Read, Trace};
    let mut traces = Vec::new();
    for (n, line) in input.lines().enumerate() {
        let line = line.map_err(|e| e.to_string())?;
        let words = line
            .split_whitespace()
            .map(str::parse::<u32>)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| format!("line {}: {e}", n + 1))?;
        if !matches!(words.len(), 3 | 6 | 9) {
            return Err(format!(
                "line {}: expected x y output and at most two address width value triples",
                n + 1
            ));
        }
        let mut reads = Vec::new();
        for &[address, width, value] in words[3..].as_chunks::<3>().0 {
            let width =
                u8::try_from(width).map_err(|_| format!("line {}: invalid read width", n + 1))?;
            reads.push(Read {
                address,
                width,
                value,
            });
        }
        let t = Trace {
            inputs: [words[0], words[1]],
            output: words[2],
            reads,
        };
        if !t.valid() {
            return Err(format!("line {}: invalid read width or value", n + 1));
        }
        traces.push(t);
    }
    if traces.is_empty() {
        return Err("empty trace set".into());
    }
    Ok(traces)
}

/// Check one hand-written function against the original code.
fn replay() -> Result<(), String> {
    use oxidise::binary::oracle::{Options, Verdict, replay};
    let usage = "Usage: oxidise replay IMAGE ENTRY REWRITE.rs [--function NAME] [--bind FILE.rs] [--root DIR] [--signatures FILE] [--profile FILE] [--cases N] [--inputs FILE] [--record FILE]";
    let mut positional = Vec::new();
    let mut flags = std::collections::BTreeMap::new();
    let mut args = std::env::args().skip(2);
    while let Some(arg) = args.next() {
        if arg.starts_with("--") {
            let known = [
                "--function",
                "--bind",
                "--root",
                "--signatures",
                "--profile",
                "--cases",
                "--inputs",
                "--record",
            ];
            if !known.contains(&arg.as_str()) {
                return Err(usage.into());
            }
            let value = args.next().ok_or(usage)?;
            if flags.insert(arg, value).is_some() {
                return Err(usage.into());
            }
        } else {
            positional.push(arg);
        }
    }
    let [image, entry, rewrite] = positional.as_slice() else {
        return Err(usage.into());
    };
    let text = |flag: &str| {
        let read = |p: &String| std::fs::read_to_string(p).map_err(|e| format!("{p}: {e}"));
        flags.get(flag).map(read).transpose()
    };
    let entry = u32::from_str_radix(entry.trim_start_matches("0x"), 16)
        .map_err(|_| "ENTRY is a hexadecimal address")?;
    let profile = match text("--profile")? {
        Some(text) => oxidise::binary::Profile::from_toml(&text)?,
        None => {
            // Lift as much as possible. Nobody reads this output.
            let mut p = oxidise::binary::Profile::default();
            p.analysis.bridge_calls = true;
            p.analysis.block_loops = true;
            p.analysis.stack_results = true;
            p.analysis.partial_cleanup = true;
            p.analysis.learned_reconstruction = true;
            p.analysis.max_expanded_instructions = 65536;
            p.analysis.max_call_depth = 64;
            p
        }
    };
    let signatures = text("--signatures")?;
    let options = Options {
        entry,
        profile,
        signatures: signatures
            .map(|t| oxidise::signatures::Table::from_tsv(&t))
            .transpose()?,
        function: flags.get("--function").cloned(),
        bind: flags.get("--bind").map(Into::into),
        root: flags.get("--root").map(Into::into),
        cases: match flags.get("--cases") {
            Some(n) => n.parse().map_err(|_| "--cases takes a number")?,
            None => 64,
        },
        inputs: text("--inputs")?,
    };
    let bytes = std::fs::read(image).map_err(|e| format!("{image}: {e}"))?;
    let report = replay(&bytes, std::path::Path::new(rewrite), &options)?;
    print!("{}", report.text);
    if let Some(path) = flags.get("--record") {
        std::fs::write(path, &report.record).map_err(|e| format!("{path}: {e}"))?;
    }
    match report.verdict {
        Verdict::Equal => Ok(()),
        Verdict::Different => std::process::exit(1),
        Verdict::Undecided => std::process::exit(2),
    }
}

/// Export the functions that need no guest memory as an ordinary crate.
/// Copy an export and run the rules that need one function only on every file.
fn passes(from: &Path, out: &Path, word: &oxidise::binary::clean::pass::Word) -> Result<(), String> {
    use oxidise::binary::clean::pass;
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicUsize, Ordering};
    if out.exists() {
        return Err(format!("{} exists", out.display()));
    }
    let error = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    let (mut files, mut folders) = (Vec::new(), vec![from.to_owned()]);
    while let Some(folder) = folders.pop() {
        for entry in std::fs::read_dir(&folder).map_err(|e| error(&folder, e))? {
            let path = entry.map_err(|e| error(&folder, e))?.path();
            if !path.is_dir() {
                files.push(path);
            } else if path.file_name().is_none_or(|name| name != "target") {
                folders.push(path);
            }
        }
    }
    files.sort();
    let one = |path: &Path| -> Result<pass::Report, String> {
        let to = out.join(path.strip_prefix(from).unwrap());
        let folder = to.parent().unwrap();
        std::fs::create_dir_all(folder).map_err(|e| error(folder, e))?;
        let mut report = pass::Report::default();
        if path.extension().is_some_and(|e| e == "rs") {
            let source = std::fs::read_to_string(path).map_err(|e| error(path, e))?;
            let (new, found) =
                pass::file(&source, word, &format).map_err(|e| format!("{}: {e}", path.display()))?;
            report = found;
            if let Some(new) = new {
                std::fs::write(&to, new).map_err(|e| error(&to, e))?;
                return Ok(report);
            }
        }
        std::fs::copy(path, &to).map_err(|e| error(path, e))?;
        Ok(report)
    };
    let (next, all) = (AtomicUsize::new(0), Mutex::new((pass::Report::default(), Vec::new())));
    std::thread::scope(|s| {
        for _ in 0..4 {
            let work = || {
                while let Some(path) = files.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let done = one(path);
                    let mut all = all.lock().unwrap();
                    match done {
                        Ok(report) => all.0.add(&report),
                        Err(why) => all.1.push(why),
                    }
                }
            };
            // Some functions are nested deeply.
            let thread = std::thread::Builder::new().stack_size(512 << 20);
            thread.spawn_scoped(s, work).expect("a thread");
        }
    });
    let (report, errors) = all.into_inner().unwrap();
    if let Some(first) = errors.first() {
        return Err(format!("{} files failed, such as {first}", errors.len()));
    }
    for (name, text) in [("passes.tsv", report.rules()), ("left.tsv", report.left())] {
        print!("{text}");
        std::fs::write(out.join(name), text).map_err(|e| error(&out.join(name), e))?;
    }
    Ok(())
}

/// The text as rustfmt has it.
fn format(source: &str) -> Result<String, String> {
    use std::io::Write;
    use std::process::{Command, Stdio};
    let mut child = Command::new("rustfmt")
        .args(["--edition", "2024", "--config", "max_width=120"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("rustfmt: {e}"))?;
    let mut input = child.stdin.take().unwrap();
    let out = std::thread::scope(|s| {
        s.spawn(move || input.write_all(source.as_bytes()));
        child.wait_with_output()
    });
    let out = out.map_err(|e| format!("rustfmt: {e}"))?;
    if !out.status.success() {
        return Err("rustfmt could not read a function".into());
    }
    String::from_utf8(out.stdout).map_err(|e| e.to_string())
}

// before-save
fn clean() -> Result<(), String> {
    use std::collections::{BTreeMap, BTreeSet};
    let usage = "Usage: oxidise clean IMAGE (--out DIR | --plain 0xADDR) [--entries FILE] [--signatures FILE] [--names FILE] [--owners DIR [--crates yes] [--all yes]] [--profile FILE] [--survey yes [--library FILE] [--domains FILE]] | oxidise clean IMAGE --passes EXPORT --out DIR [--profile FILE]";
    let mut args = std::env::args().skip(2);
    let image = args.next().filter(|a| !a.starts_with("--")).ok_or(usage)?;
    let mut flags = BTreeMap::new();
    while let Some(flag) = args.next() {
        let known = [
            "--out",
            "--entries",
            "--signatures",
            "--names",
            "--owners",
            "--profile",
            "--crates",
            "--all",
            "--survey",
            "--library",
            "--domains",
            "--passes",
            "--plain",
        ];
        if !known.contains(&flag.as_str()) {
            return Err(usage.into());
        }
        if flags.insert(flag, args.next().ok_or(usage)?).is_some() {
            return Err(usage.into());
        }
    }
    let cache = oxidise::binary::clean::LiftCache::from_env();
    let text = |flag: &str| {
        let read = |p: &String| {
            let data = std::fs::read_to_string(p).map_err(|e| format!("{p}: {e}"))?;
            if let Some(cache) = &cache
                && matches!(flag, "--profile" | "--signatures" | "--names")
            {
                cache.input(flag, data.as_bytes());
            }
            Ok::<_, String>(data)
        };
        flags.get(flag).map(read).transpose()
    };
    let address = |s: &str| u32::from_str_radix(s.trim().trim_start_matches("0x"), 16).ok();
    let plain = flags
        .get("--plain")
        .map(|value| address(value).ok_or_else(|| format!("{value} is not a hexadecimal address")))
        .transpose()?;
    let mut profile = match text("--profile")? {
        Some(text) => oxidise::binary::Profile::from_toml(&text)?,
        None => oxidise::binary::Profile::default(),
    };
    profile.analysis.recover_frames = true;
    profile.analysis.bridge_calls = true;
    let entries: BTreeSet<u32> = text("--entries")?
        .iter()
        .flat_map(|t| t.split_whitespace())
        .map(|s| address(s).ok_or_else(|| format!("{s} is not a hexadecimal address")))
        .collect::<Result<_, _>>()?;
    let signatures = text("--signatures")?
        .map(|t| oxidise::signatures::Table::from_tsv(&t))
        .transpose()?;
    // Address first, name last, so a table with a column between them works.
    let names: BTreeMap<u32, String> = text("--names")?
        .iter()
        .flat_map(|t| t.lines())
        .filter_map(|l| {
            let mut fields = l.split('\t');
            Some((address(fields.next()?)?, fields.next_back()?.to_owned()))
        })
        .collect();
    let bytes = std::fs::read(&image).map_err(|e| format!("{image}: {e}"))?;
    if let Some(from) = flags.get("--passes") {
        if plain.is_some() {
            return Err("--plain needs a lift, not --passes".into());
        }
        let out = Path::new(flags.get("--out").ok_or(usage)?);
        return oxidise::binary::clean::constants(&bytes, &profile, |word| {
            passes(Path::new(from), out, word)
        })?;
    }
    let mut binding = flags
        .get("--owners")
        .map(|dir| oxidise::binary::clean::Binding::load_with_cache(Path::new(dir), cache.as_ref()))
        .transpose()?;
    let crates = flags.contains_key("--crates");
    if crates && binding.is_none() {
        return Err("--crates needs --owners".into());
    }
    let all = flags.contains_key("--all");
    if all {
        let binding = binding.as_mut().ok_or("--all needs --owners")?;
        if binding.tree.is_empty() {
            return Err("--all needs a places.tsv with the other tables".into());
        }
        binding.all = true;
    }
    if flags.contains_key("--survey") {
        let binding = binding.ok_or("--survey needs --owners")?;
        let library: BTreeSet<u32> = (text("--library")?.iter())
            .flat_map(|t| t.lines())
            .filter_map(|l| address(l.split('\t').next()?))
            .collect();
        let mut survey = oxidise::binary::clean::survey::Survey {
            wanted: entries.difference(&library).copied().collect(),
            domains: (text("--domains")?.iter())
                .flat_map(|t| t.lines())
                .filter_map(|l| l.split_once('\t'))
                .filter_map(|(id, domain)| Some((address(id)?, domain.to_owned())))
                .collect(),
            ..Default::default()
        };
        if let Some(id) = plain {
            let source = oxidise::binary::clean::plain(
                id,
                &bytes,
                &survey.wanted,
                &profile,
                signatures.as_ref(),
                &names,
                Some(&binding),
                true,
                cache.as_ref(),
            )?;
            print!("{source}");
            return Ok(());
        }
        oxidise::binary::clean::survey_with_cache(
            &bytes,
            &profile,
            signatures,
            &names,
            &binding,
            &mut survey,
            cache.as_ref(),
        )?;
        // end before-save
        let out = Path::new(flags.get("--out").ok_or(usage)?);
        std::fs::create_dir_all(out).map_err(|e| format!("{}: {e}", out.display()))?;
        for (name, text) in survey.report(&names) {
            let path = out.join(name);
            std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
        }
        return Ok(());
    }
    // before-save
    if let Some(id) = plain {
        let source = oxidise::binary::clean::plain(
            id,
            &bytes,
            &entries,
            &profile,
            signatures.as_ref(),
            &names,
            binding.as_ref(),
            false,
            cache.as_ref(),
        )?;
        print!("{source}");
        return Ok(());
    }
    let out = Path::new(flags.get("--out").ok_or(usage)?);
    let mut export = oxidise::binary::clean::Export::default();
    let result = export.clean_with_cache(
        &bytes,
        &entries,
        &profile,
        signatures,
        &names,
        binding.as_ref(),
        cache.as_ref(),
    );
    // end before-save
    if let (Some(binding), Some(inputs)) = (binding.as_mut(), export.inputs.take()) {
        binding.inputs = inputs;
    }
    // A count-only run (OXIDISE_COUNT_ONLY=yes) writes the reports (index,
    // refused, blockers, todo) but not the crates, replay or lifted sources:
    // measuring a change needs the counts, not the code (owner, 30 Dec).
    let count_only = std::env::var("OXIDISE_COUNT_ONLY").is_ok_and(|v| v == "yes");
    let timed = std::env::var_os("OXIDISE_TIMES").is_some();
    let started = std::time::Instant::now();
    let result = result.and_then(|()| {
        if let Some(binding) = binding.as_ref().filter(|_| crates && !count_only) {
            oxidise::binary::clean::crates::split(&mut export, binding)?;
        }
        Ok(())
    });
    if timed {
        eprintln!("{:>10.2?}  crate split", started.elapsed());
    }
    // The path of a function in a workspace has its crate already.
    let base = if crates { "" } else { "src/" };
    let started = std::time::Instant::now();
    let result = match count_only {
        // The report tables (blockers-all.tsv, todo.tsv, …) are still wanted.
        true => result.and_then(|()| {
            std::fs::create_dir_all(out).map_err(|e| e.to_string())?;
            for (path, text) in export.extra.iter().filter(|(p, _)| p.ends_with(".tsv")) {
                write_clean_file(&out.join(path), text)?;
            }
            Ok(())
        }),
        false => result
            .and_then(|()| write_clean_sources(out, &export, binding.as_ref(), crates, all, base)),
    };
    if timed {
        eprintln!("{:>10.2?}  write sources", started.elapsed());
    }
    write_clean_reports(&export, base, all, result, |name, text| {
        write_clean_file(&out.join(name), text)
    })?;
    let todo = (export.functions.iter())
        .filter(|f| export.todo.contains_key(&f.entry))
        .count();
    println!(
        "{} functions, {} refused functions, {} refused types",
        export.functions.iter().filter(|f| !export.supplied.contains_key(&f.entry)).count() - todo,
        export.refused.len(),
        export.refused_types.len()
    );
    if todo != 0 {
        println!("{todo} refused functions called through their declared signature (todo.tsv)");
        let waiting = (export.functions.iter())
            .filter(|f| export.unfinished.contains_key(&f.entry))
            .count();
        println!(
            "{} of their placeholders call the lifted code, {waiting} are left to do",
            todo - waiting
        );
    }
    if all {
        let missing = export.lifted.iter().filter(|f| f.file.is_empty()).count();
        let lifted = export.lifted.len() - missing;
        println!("{lifted} written with their lifted body, {missing} have none");
    }
    if let Some(found) = export.references {
        println!(
            "{} asked, {} linked, {} with a stand-alone reference, {} without a reference",
            found.asked,
            found.linked,
            found.alone,
            found.asked - found.linked - found.alone
        );
    }
    Ok(())
}

fn write_clean_bytes(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let dir = path.parent().unwrap();
    std::fs::create_dir_all(dir)
        .and_then(|()| std::fs::write(path, bytes))
        .map_err(|e| format!("{}: {e}", path.display()))
}

fn write_clean_file(path: &Path, text: &str) -> Result<(), String> {
    write_clean_bytes(path, text.as_bytes())
}

fn write_clean_reports(
    export: &oxidise::binary::clean::Export,
    base: &str,
    all: bool,
    result: Result<(), String>,
    mut write: impl FnMut(&str, &str) -> Result<(), String>,
) -> Result<(), String> {
    let lifted_all = export
        .extra
        .iter()
        .find(|(path, _)| path == "lifted-all.txt");
    if result.is_err()
        && lifted_all.is_none()
        && export.functions.is_empty()
        && export.lifted.is_empty()
        && export.refused.is_empty()
        && export.refused_types.is_empty()
    {
        return result;
    }

    let (head, state) = if all { ("\tstate", "\tclean") } else { ("", "") };
    let mut index = format!("entry\tname\tsignature\tfile{head}\n");
    let mut reasons = std::borrow::Cow::Borrowed(&export.refused);
    let lifted = export.lifted.iter().filter(|f| !f.file.is_empty());
    if let Err(why) = &result {
        let why = why.replace(['\n', '\r', '\t'], " ");
        let entries = export.functions.iter().map(|f| f.entry);
        let incomplete = format!("export incomplete: {why}");
        let reasons = reasons.to_mut();
        for id in lifted.map(|f| f.entry).chain(entries) {
            reasons
                .entry(id)
                .and_modify(|reason| reason.push_str(&format!(". {incomplete}")))
                .or_insert_with(|| incomplete.clone());
        }
    } else {
        for f in lifted {
            index.push_str(&format!(
                "{:08x}\t{}\t{}\t{base}{}\tlifted\n",
                f.entry, f.name, f.signature, f.file
            ));
        }
        if all {
            for (&id, (kind, signature)) in &export.supplied {
                index.push_str(&format!("{id:08x}\t\t{signature}\t\t{kind}\n"));
            }
        }
        for f in &export.functions {
            if export.supplied.contains_key(&f.entry) { continue; }
            let state = match export.todo.contains_key(&f.entry) && all {
                true => "\ttodo",
                false => state,
            };
            index.push_str(&format!(
                "{:08x}\t{}\t{}\t{base}{}{state}\n",
                f.entry, f.name, f.signature, f.file
            ));
        }
    }
    let mut refused = String::from("entry\treason\n");
    for (id, why) in reasons.as_ref() {
        refused.push_str(&format!("{id:08x}\t{why}\n"));
    }
    for (name, why) in &export.refused_types {
        refused.push_str(&format!("\ttype {name}: {why}\n"));
    }
    let refused = write("refused.tsv", &refused);
    let index = write("index.tsv", &index);
    let failed = result.is_err() || refused.is_err() || index.is_err();
    let lifted = lifted_all
        .map(|(_, text)| text.as_str())
        .or(failed.then_some(""));
    let lifted = lifted.map_or(Ok(()), |text| write("lifted-all.txt", text));
    let reports = refused.and(index).and(lifted);
    match (result, reports) {
        (Err(why), Err(report)) => Err(format!("{why}\n{report}")),
        (Err(why), _) | (_, Err(why)) => Err(why),
        (Ok(()), Ok(())) => Ok(()),
    }
}

#[cfg(test)]
mod clean_report_tests {
    use super::*;
    use oxidise::binary::clean::{Clean, Export};
    use std::collections::BTreeMap;

    #[test]
    fn reports_keep_what_was_known_before_a_late_error() {
        let export = Export {
            functions: vec![Clean {
                entry: 1,
                name: "weigh".into(),
                signature: "fn weigh()".into(),
                file: "oven/weigh.rs".into(),
                source: "pub fn weigh() {}".into(),
                adapter: None,
                idioms: Vec::new(),
                placed: false,
                owner: String::new(),
            }],
            refused: BTreeMap::from([(2, "needs refused declaration Flue".into())]),
            refused_types: BTreeMap::from([("Flue".into(), "unclosed bracket".into())]),
            extra: vec![("lifted-all.txt".into(), "fn lifted_weigh() {}\n".into())],
            ..Export::default()
        };
        let mut files = BTreeMap::new();
        let result = write_clean_reports(
            &export,
            "src/",
            true,
            Err("bad workspace".into()),
            |name, text| {
                files.insert(name.to_owned(), text.to_owned());
                Ok(())
            },
        );

        assert_eq!(result.unwrap_err(), "bad workspace");
        assert_eq!(
            files["refused.tsv"],
            "entry\treason\n00000001\texport incomplete: bad workspace\n00000002\tneeds refused declaration Flue\n\ttype Flue: unclosed bracket\n"
        );
        assert_eq!(files["lifted-all.txt"], "fn lifted_weigh() {}\n");
    }

    #[test]
    fn an_error_before_conversion_leaves_existing_reports_alone() {
        let result = write_clean_reports(
            &Export::default(),
            "src/",
            false,
            Err("invalid image".into()),
            |name, _| panic!("overwrote {name}"),
        );
        assert_eq!(result.unwrap_err(), "invalid image");
    }

    #[test]
    fn a_report_write_error_still_leaves_the_other_reports() {
        let mut files = BTreeMap::new();
        let result = write_clean_reports(
            &Export {
                extra: vec![("lifted-all.txt".into(), String::new())],
                ..Export::default()
            },
            "src/",
            false,
            Err("bad workspace".into()),
            |name, text| {
                if name == "refused.tsv" {
                    return Err("cannot write refused.tsv".into());
                }
                files.insert(name.to_owned(), text.to_owned());
                Ok(())
            },
        );

        assert_eq!(
            result.unwrap_err(),
            "bad workspace\ncannot write refused.tsv"
        );
        assert_eq!(files["index.tsv"], "entry\tname\tsignature\tfile\n");
        assert_eq!(files["lifted-all.txt"], "");
    }
}

fn write_clean_sources(
    out: &Path,
    export: &oxidise::binary::clean::Export,
    binding: Option<&oxidise::binary::clean::Binding>,
    crates: bool,
    all: bool,
    base: &str,
) -> Result<(), String> {
    use oxidise::binary::clean::layout;
    use std::collections::{BTreeMap, BTreeSet};
    use std::path::PathBuf;

    let write = write_clean_file;
    let mut modules = BTreeMap::<&str, Vec<&str>>::new();
    let mut sources = BTreeSet::new();
    for f in &export.functions {
        if f.placed {
            continue;
        }
        let (module, _) = f.file.split_once('/').unwrap();
        modules.entry(module).or_default().push(&f.name);
        let path = Path::new("src").join(&f.file);
        write(&out.join(&path), &layout::mark(&f.source))?;
        sources.insert(path);
        if let Some(adapter) = &f.adapter {
            write(&out.join(format!("binds/{:08x}.rs", f.entry)), adapter)?;
        }
    }
    let list = |names: &mut dyn Iterator<Item = &str>| {
        names.map(|n| format!("pub mod {n};\n")).collect::<String>()
    };
    let mut lib = list(&mut modules.keys().copied());
    // Every folder lists what is in it, however deep the file is.
    let mut below = BTreeMap::<String, std::collections::BTreeSet<String>>::new();
    let mut top = std::collections::BTreeSet::<String>::new();
    if !export.replay_image.is_empty() {
        write_clean_bytes(&out.join("replay/image.bin"), &export.replay_image)?;
    }
    for (path, text) in &export.extra {
        if path == "lifted-all.txt" {
            continue;
        }
        let file = (path.strip_prefix("src/")).and_then(|p| p.strip_suffix(".rs"));
        let Some(file) = file else {
            write(&out.join(path), text)?;
            // The lifted code is only there to be compared with.
            if path.ends_with(".rs") && !path.contains("/lifted/") {
                sources.insert(PathBuf::from(path));
            }
            continue;
        };
        write(&out.join(path), &layout::mark(text))?;
        sources.insert(PathBuf::from(path));
        let parts: Vec<&str> = file.split('/').collect();
        for (n, name) in parts.iter().enumerate() {
            match n {
                0 => _ = top.insert((*name).to_owned()),
                _ => _ = below.entry(parts[..n].join("/")).or_default().insert((*name).to_owned()),
            }
        }
    }
    for name in top {
        let line = format!("pub mod {name};\n");
        if !lib.contains(&line) {
            lib.push_str(&line);
        }
    }
    for (module, names) in below {
        let list: String = names.iter().map(|n| format!("pub mod {n};\n")).collect();
        let path = PathBuf::from(format!("src/{module}/mod.rs"));
        write(&out.join(&path), &list)?;
        sources.insert(path);
    }
    if !crates {
        write(&out.join("src/lib.rs"), &lib)?;
        sources.insert(PathBuf::from("src/lib.rs"));
    }
    for (module, mut names) in modules {
        names.sort_unstable();
        let uses: String = names
            .iter()
            .map(|n| format!("pub use {n}::{n};\n"))
            .collect();
        let text = names
            .iter()
            .map(|n| format!("mod {n};\n"))
            .collect::<String>();
        let path = PathBuf::from(format!("src/{module}/mod.rs"));
        write(&out.join(&path), &format!("{text}\n{uses}"))?;
        sources.insert(path);
    }
    if !crates {
        write(
            &out.join("Cargo.toml"),
            "[package]\nname = \"clean\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
        )?;
    }
    if let Some(binding) = binding.filter(|_| all) {
        let layout = oxidise::binary::clean::whole::layout(export, binding, base);
        write(&out.join("layout.tsv"), &layout)?;
    }
    let idioms = export.functions.iter().flat_map(|f| {
        let row = |what| {
            format!(
                "{:08x}\t{what}\tboth forms compared on all 2^32 values\n",
                f.entry
            )
        };
        f.idioms.iter().map(row).collect::<Vec<_>>()
    });
    write(
        &out.join("idioms.tsv"),
        &format!("entry\tidiom\tproof\n{}", idioms.collect::<String>()),
    )?;
    layout::format_sources(out, sources)
}

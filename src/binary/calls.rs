//! Close the direct call graph before handing it to the IR linker.
//! A skipped dependency cannot turn into a host stub in standalone Rust.
mod depths;
mod equations;
mod recover;
pub(super) mod replay;
mod results;
mod saves;
pub(super) mod switch;
pub(super) mod trail;
mod vectors;
use super::image::Image;
use super::{
    Profile, STACK,
    discover::Discovery,
    lift::{self, Abi, Context, PRIMARY},
    profile::ResultRegisters,
};
use crate::ir::{self, Function, Linker};
use std::collections::{BTreeMap, BTreeSet};

#[rustfmt::skip]
const XMM_LANES: [&str; 32] = ["xmm0_0", "xmm0_1", "xmm0_2", "xmm0_3", "xmm1_0", "xmm1_1", "xmm1_2", "xmm1_3", "xmm2_0", "xmm2_1", "xmm2_2", "xmm2_3", "xmm3_0", "xmm3_1", "xmm3_2", "xmm3_3", "xmm4_0", "xmm4_1", "xmm4_2", "xmm4_3", "xmm5_0", "xmm5_1", "xmm5_2", "xmm5_3", "xmm6_0", "xmm6_1", "xmm6_2", "xmm6_3", "xmm7_0", "xmm7_1", "xmm7_2", "xmm7_3"];

#[derive(Default)]
pub(super) struct Batch {
    /// With `access_sites`, whether each access stores, and its instruction.
    pub instructions: BTreeMap<u32, Vec<(bool, u32)>>,
    pub functions: BTreeMap<u32, Function>,
    pub proposals: BTreeMap<u32, super::Proposal>,
    pub frame_blocks: BTreeMap<u32, (u32, u32)>,
    pub bridges: BTreeMap<u32, u16>,
    pub indirect_sites: BTreeMap<(u32, u32), u16>,
    pub cleanup_sources: BTreeMap<(u32, u32), &'static str>,
    pub host_reasons: BTreeMap<(u32, u32), &'static str>,
    pub skipped: BTreeMap<u32, &'static str>,
    pub blocked_by: BTreeMap<u32, super::BlockedCall>,
    pub blocked_at: BTreeMap<u32, (u32, String)>,
    pub extra_registers: BTreeMap<u32, Vec<&'static str>>,
    pub stack_results: BTreeSet<u32>,
    /// Functions reached from code that is not converted. It may read any
    /// register they leave behind.
    pub outside: BTreeSet<u32>,
    /// What each register holds after a call, as a table with its proofs.
    pub results: String,
    /// The same for each vector lane.
    pub lanes: String,
}

// Full register file, continuation and cleanup. Distinct from the
// eight- or forty-two-word signatures of direct x86 calls.
pub(super) fn linker(
    profile: &Profile,
    reasons: &BTreeMap<(u32, u32), &'static str>,
    stack_results: &BTreeSet<u32>,
) -> Linker {
    let mut links = Linker::default();
    if profile.analysis.learned_cleanup {
        links = links.with_learned_cleanup();
    }
    if profile.analysis.early_exits {
        links = links.with_early_exits();
    }
    if profile.analysis.bridge_calls {
        links = links.with_word_calls();
        links.reserve_host_arity(12);
        // A caller cannot use an explicit ESP, so it still goes through the host.
        for &target in reasons
            .keys()
            .map(|(_, target)| target)
            .chain(stack_results)
        {
            links.host_signature(
                target,
                lift::INPUTS.len() + 2 + usize::from(profile.target.preserve_host_ebp),
            );
        }
    }
    links
}

pub(super) fn lower(
    d: &Discovery,
    profile: &Profile,
    slots: &super::externals::Slots,
    image: &Image<'_>,
) -> Result<Batch, String> {
    let mut recovery = recover::Recovery::default();
    let mut callers = BTreeMap::<u32, BTreeSet<u32>>::new();
    let mut settled = BTreeMap::<u32, BTreeMap<u32, lift::transfer::Site>>::new();
    let mut headers = BTreeMap::new();
    for i in d.code.values() {
        if lift::direct_branch(i) && i.near_branch32() <= i.ip32() {
            // Ordered by address, so the final insertion is the last possible latch.
            headers.insert(i.near_branch32(), i.ip32());
        }
    }
    let vectors = lift::xmm_input::consumed(&d.entries, &d.code);
    let mut batch = Batch::default();
    if profile.analysis.exclude_instruction_interiors {
        for (&entry, source) in &d.evidence {
            if source.call_site.is_none()
                && source.boundary.kind == super::BoundaryKind::InstructionInterior
            {
                batch.skipped.insert(entry, INTERIOR);
            }
        }
    }
    let mut bridges = BTreeMap::new();
    // Callees whose cleanup only their call sites can show.
    let mut open = BTreeSet::new();
    // The report keeps the first reason. This is what stopped the last lift.
    let mut last = BTreeMap::<u32, &str>::new();
    let mut checked = BTreeSet::new();
    let mut sites = BTreeMap::<u32, BTreeMap<u32, u16>>::new();
    let mut retry_sites = BTreeSet::new();
    let mut guarded = BTreeSet::new();
    let mut host_frames = BTreeSet::new();
    // Functions lowered as a loop over basic blocks, for want of a structured
    // form. The ones in `split` have one, but it repeats too much code.
    let mut blocks = BTreeSet::new();
    // Functions that end at a call which never returns, for want of a form
    // that goes on after it.
    let mut stops = BTreeSet::new();
    let mut split = BTreeSet::new();
    // Functions whose pushes need telling apart from register saves.
    let mut regroup = BTreeSet::new();
    // A longer search can choose different loop headers. Keep successful
    // short walks, and replay the same limits during signature compaction.
    let mut small = *profile;
    small.analysis.max_expanded_instructions = small.analysis.max_expanded_instructions.min(2048);
    small.analysis.max_branch_depth = small.analysis.max_branch_depth.min(24);
    let mut expanded = BTreeSet::new();
    let no_helpers = |mut p: Profile| {
        p.analysis.stack_helpers = false;
        p
    };
    let small_host = no_helpers(small);
    let large_host = no_helpers(*profile);
    let settings = |host_frame, large| match (host_frame, large) {
        (false, false) => &small,
        (true, false) => &small_host,
        (false, true) => profile,
        (true, true) => &large_host,
    };
    let mut abis = BTreeMap::<u32, Abi>::new();
    let mut order = Vec::new();
    let mut explicit_outputs = BTreeMap::new();
    // x87 values that functions returning their stack pointer take and leave.
    let mut explicit_fp = BTreeMap::<u32, (u8, u8)>::new();
    // Freeze the complete graph first. Exploring a previously blocked path
    // earlier can change which loop callees are available during discovery.
    for bridge in [false, true] {
        if bridge {
            if !profile.analysis.bridge_calls {
                break;
            }
            for id in batch.blocked_by.keys() {
                batch.skipped.remove(id);
            }
            for id in &retry_sites {
                batch.skipped.remove(id);
            }
            batch.blocked_by.clear();
            expanded.retain(|id| abis.contains_key(id));
        }
        // Suspend on the first unknown target and retry after resolving it.
        // Keep guest recursion off the compiler stack. Each retry resolves
        // one more dependency or rejects the caller.
        // A caller can ask a finished callee for more results. Lift only that
        // callee and its callers again. Bound the number of rounds and use
        // the host for any later request.
        let mut first = 0;
        for round in 0.. {
            recovery.frozen = round - first >= 32;
            let mut again = false;
            for &root in &d.entries {
                let mut work = vec![root];
                let mut active = BTreeSet::new();
                while let Some(&id) = work.last() {
                    if abis.contains_key(&id) || batch.skipped.contains_key(&id) {
                        work.pop();
                        active.remove(&id);
                        continue;
                    }
                    active.insert(id);
                    let states = recovery.states.get(&id).cloned();
                    let mut cx = Context::new(
                        &abis,
                        [true; 7],
                        settings(host_frames.contains(&id), expanded.contains(&id)),
                    );
                    cx.stops = stops.contains(&id);
                    cx.regroup = regroup.contains(&id);
                    cx.image = Some(image);
                    cx.states = states.as_ref();
                    cx.vectors = Some(&vectors);
                    cx.fp_contract = recovery.contracts.get(&id).copied().unwrap_or_default();
                    cx.xmm_outputs = recovery.lanes.get(&id).copied().unwrap_or(0);
                    cx.host_sites = sites.get(&id);
                    cx.indirect = bridge;
                    cx.blocks = blocks.contains(&id);
                    cx.slots = Some(slots);
                    cx.bridges = Some(&bridges);
                    cx.open = Some(&open);
                    cx.headers = Some(&headers);
                    let mut retry = None;
                    let mut result = lift::lift(id, &d.code, &mut cx).and_then(|mut f| {
                        match check_stack(&mut f, &abis, profile) {
                            Ok((uses, guard)) => {
                                if guard {
                                    guarded.insert(id);
                                }
                                cx.abi.record_inputs(&uses);
                                Ok(f)
                            }
                            Err(e) => {
                                // Every proposal requires a full relift, validation
                                // and a checked host return at each site.
                                if profile.target.abi == super::profile::Abi::Auto
                                    && !cx.indirect_sites.is_empty()
                                {
                                    retry = infer_cleanup(
                                        &f,
                                        &e,
                                        &cx,
                                        profile.analysis.multi_call_cleanup,
                                    );
                                }
                                Err(e.message)
                            }
                        }
                    });
                    if profile.analysis.learned_reconstruction
                        && matches!(
                            result,
                            Err("unknown x87 input" | "live x87 stack at boundary")
                        )
                        && cx.missing.is_none()
                    {
                        let proposal =
                            batch
                                .proposals
                                .entry(id)
                                .or_insert_with(|| super::Proposal {
                                    contract: super::proposals::propose(id, &d.code),
                                    verdict: "abstained",
                                });
                        if let Some(contract) = proposal.contract {
                            match lift::check_proposal(id, &d.code, &mut cx, contract) {
                                Ok(f) => {
                                    proposal.verdict = "accepted";
                                    result = Ok(f);
                                }
                                Err(reason) => proposal.verdict = reason,
                            }
                        }
                    }
                    if let Err(reason) = result
                        && cx.missing.is_none()
                        && cx.depth_boundary.is_none()
                        && retry.is_none()
                    {
                        match recovery.step(id, reason, &cx, &d.code) {
                            recover::Step::Retry => continue,
                            recover::Step::Later => {
                                // Lift the callee again before this body, and
                                // its other callers when the roots come round.
                                let stale = recovery.stale(&callers);
                                for id in &stale {
                                    abis.remove(id);
                                    settled.remove(id);
                                    guarded.remove(id);
                                    batch.functions.remove(id);
                                }
                                order.retain(|id| !stale.contains(id));
                                again = true;
                                continue;
                            }
                            recover::Step::Host { pc, target } if bridge => {
                                let cleanup = abis[&target].cleanup().unwrap_or(0);
                                sites.entry(id).or_default().insert(pc, cleanup);
                                batch
                                    .host_reasons
                                    .insert((id, target), "unavailable XMM result");
                                batch.bridges.insert(target, cleanup);
                                continue;
                            }
                            recover::Step::Host { .. } => {
                                retry_sites.insert(id);
                            }
                            recover::Step::Stuck => {}
                        }
                    }
                    if result.is_err()
                        && cx.missing.is_none()
                        && cx.missing_lanes.is_none()
                        && cx.depth_boundary.is_none()
                        && retry.is_none()
                    {
                        retry = cx
                            .loop_cleanup
                            .map(|(pc, n)| (BTreeMap::from([(pc, n)]), "loop"));
                    }
                    // The code after a call that never returns can belong to
                    // another function, with another frame.
                    if result.is_err() && cx.passed_stop && cx.missing.is_none() && stops.insert(id)
                    {
                        continue;
                    }
                    if result.is_err() && retry.is_none() && !cx.site_cleanups.is_empty() {
                        retry = Some((std::mem::take(&mut cx.site_cleanups), "paths"));
                    }
                    if let Some((contracts, source)) = retry {
                        for (pc, n) in contracts {
                            batch.cleanup_sources.insert((id, pc), source);
                            sites.entry(id).or_default().insert(pc, n);
                        }
                        continue;
                    }
                    if small != *profile
                        && matches!(
                            result,
                            Err("expanded instruction limit"
                                | "cycle"
                                | "branch nesting limit"
                                | "unknown XMM input")
                        )
                        && cx.missing_lanes.is_none()
                        && expanded.insert(id)
                    {
                        continue;
                    }
                    // An entry can reach a shared teardown without establishing
                    // its frame. Try the ordinary checked guest-call contract
                    // once, only in host mode. Reproduce that choice on relift.
                    if cx.inlined_leave
                        && matches!(
                            result,
                            Err("cannot establish entry stack pointer at return")
                        )
                    {
                        if bridge && host_frames.insert(id) {
                            continue;
                        }
                        retry_sites.insert(id);
                    }
                    if profile.analysis.block_loops
                        && cx.missing.is_none()
                        && cx.missing_lanes.is_none()
                        && cx.depth_boundary.is_none()
                        && result.as_ref().is_err_and(|reason| structural(reason))
                        && !blocks.contains(&id)
                    {
                        if bridge || !profile.analysis.bridge_calls {
                            blocks.insert(id);
                            expanded.insert(id);
                            // Contracts proposed for another shape of the same
                            // function are not evidence for this one.
                            sites.remove(&id);
                            recovery.restart(id);
                            batch.cleanup_sources.retain(|(caller, _), _| *caller != id);
                            continue;
                        }
                        retry_sites.insert(id);
                    }
                    if result.is_err()
                        && let Some(i) = d
                            .code
                            .get(&cx.pc)
                            .copied()
                            .or_else(|| switch::decode(image, cx.pc))
                    {
                        batch
                            .blocked_at
                            .insert(id, (cx.pc, format!("{:?}", i.code())));
                    }
                    // A newly linked chain can exceed the caller's depth limit.
                    // Keep the deeper definition available to other callers.
                    // Only this edge crosses the host boundary, with the cleanup
                    // already established by lifting every exit of the callee.
                    if let Some((target, cleanup)) = cx.depth_boundary {
                        if bridge {
                            let pc = cx.pc;
                            sites.entry(id).or_default().insert(pc, cleanup);
                            batch.host_reasons.insert((id, target), "call depth limit");
                            batch.bridges.insert(target, cleanup);
                            continue;
                        }
                        retry_sites.insert(id);
                    }
                    // A back edge or missing SIMD argument can make just this
                    // call impossible to link. Never demote all callers of the
                    // same function. The host must provide any missing state.
                    let boundary = cx
                        .missing
                        .filter(|t| active.contains(t))
                        .map(|t| (t, "recursive call"))
                        .or_else(|| cx.missing_lanes.map(|t| (t, "unavailable XMM argument")));
                    if let Some((target, reason)) = boundary {
                        if !bridge {
                            retry_sites.insert(id);
                        } else if let Some(n) = return_cleanup(d, target, profile, image) {
                            let pc = cx.pc;
                            sites.entry(id).or_default().insert(pc, n);
                            batch.host_reasons.insert((id, target), reason);
                            batch.bridges.insert(target, n);
                            continue;
                        }
                    }
                    if matches!(result, Err(lift::OPEN_CALLEE))
                        && let Some(target) = cx.linked_at(&d.code, cx.pc)
                    {
                        // Its own returns still agree on a cleanup, which the
                        // host checks. The body stays available as an export.
                        if !bridge {
                            retry_sites.insert(id);
                        } else if let Some(n) = return_cleanup(d, target, profile, image) {
                            let pc = cx.pc;
                            sites.entry(id).or_default().insert(pc, n);
                            batch
                                .host_reasons
                                .insert((id, target), "callee leaves through a host jump");
                            batch.bridges.insert(target, n);
                            continue;
                        } else if !open.contains(&target)
                            && leaves_elsewhere(d, target, profile, image)
                        {
                            open.insert(target);
                            continue;
                        }
                    }
                    if !bridge
                        && (cx.wants_host
                            || matches!(result, Err("indirect or unsupported call" | "cycle")))
                    {
                        retry_sites.insert(id);
                    }
                    if let Some(target) = cx.missing {
                        if active.contains(&target) {
                            batch.skipped.insert(id, "recursive call");
                        } else if !d.entries.contains(&target) {
                            // A privately decoded switch arm can call a real
                            // function outside the original discovery walk.
                            // Inspect its exits before offering a checked host
                            // contract. Never promote the arm to an entry point.
                            if !bridge {
                                retry_sites.insert(id);
                            } else if checked.insert(target)
                                && let Some(n) = return_cleanup(d, target, profile, image)
                            {
                                bridges.insert(target, n);
                                continue;
                            }
                            batch.skipped.insert(id, "missing call target");
                        } else if batch.skipped.contains_key(&target) {
                            if bridge && checked.insert(target) {
                                if let Some(n) = return_cleanup(d, target, profile, image) {
                                    bridges.insert(target, n);
                                    continue;
                                }
                                if leaves_elsewhere(d, target, profile, image) {
                                    open.insert(target);
                                    continue;
                                }
                            }
                            batch.skipped.insert(id, "unsupported callee");
                            // The target has already failed. Reuse its first blocker
                            // in constant space even for a very deep dependency chain.
                            let (root, depth) = batch
                                .blocked_by
                                .get(&target)
                                .map_or((target, 1), |cause| (cause.root, cause.depth + 1));
                            batch.blocked_by.insert(
                                id,
                                super::BlockedCall {
                                    target,
                                    root,
                                    depth,
                                },
                            );
                        } else {
                            work.push(target);
                        }
                        continue;
                    }
                    if profile.analysis.block_loops
                        && !blocks.contains(&id)
                        && let Ok(f) = &result
                        && f.body.size() > LARGE
                    {
                        // Paths split at every branch repeat their shared tails.
                        // Keep this form unless blocks say the same in half the code.
                        // Blocks merge paths that this form keeps apart, so they
                        // can need cleanups that it never had to know.
                        let mut given = cx.host_sites.cloned().unwrap_or_default();
                        let mut found = BTreeMap::new();
                        let mut stop = cx.stops;
                        let attempt = |given: &BTreeMap<u32, u16>, stop, blocks| {
                            let mut other = Context::new(
                                &abis,
                                [true; 7],
                                settings(
                                    host_frames.contains(&id),
                                    blocks || expanded.contains(&id),
                                ),
                            );
                            other.stops = stop;
                            other.regroup = cx.regroup;
                            other.image = cx.image;
                            other.states = cx.states;
                            other.vectors = cx.vectors;
                            other.fp_contract = cx.fp_contract;
                            other.xmm_outputs = cx.xmm_outputs;
                            other.host_sites = Some(given);
                            other.indirect = cx.indirect;
                            other.slots = cx.slots;
                            other.bridges = cx.bridges;
                            other.open = cx.open;
                            other.headers = cx.headers;
                            other.blocks = blocks;
                            let lifted = lift::lift(id, &d.code, &mut other).ok();
                            let size = lifted.and_then(|mut f| {
                                let size = f.body.size();
                                check_stack(&mut f, &abis, profile).is_ok().then_some(size)
                            });
                            (size, other.site_cleanups, other.passed_stop)
                        };
                        let mut size = None;
                        for _ in 0..16 {
                            let (lifted, more, passed) = attempt(&given, stop, true);
                            size = lifted;
                            if size.is_some() {
                                break;
                            }
                            if passed && !stop {
                                stop = true;
                            } else if more.is_empty() {
                                break;
                            } else {
                                given.extend(&more);
                                found.extend(more);
                            }
                        }
                        // Both forms share these facts, so this one has to lift
                        // with them as well.
                        let changed = !found.is_empty() || stop != cx.stops;
                        if size.is_some_and(|size| size <= f.body.size() / 2)
                            && (!changed || attempt(&given, stop, false).0.is_some())
                        {
                            for (pc, n) in found {
                                batch.cleanup_sources.insert((id, pc), "paths");
                                sites.entry(id).or_default().insert(pc, n);
                            }
                            if stop {
                                stops.insert(id);
                            }
                            blocks.insert(id);
                            split.insert(id);
                            expanded.insert(id);
                            guarded.remove(&id);
                            continue;
                        }
                    }
                    if result.as_ref().is_err_and(|reason| unbalanced(reason))
                        && !cx.indirect_sites.is_empty()
                        && cx.missing.is_none()
                        && blocks.contains(&id)
                        && regroup.insert(id)
                    {
                        // Some of the pushes were register saves. Count again.
                        let row = sites.entry(id).or_default();
                        row.retain(|&pc, _| batch.cleanup_sources.remove(&(id, pc)).is_none());
                        continue;
                    }
                    match result {
                        Ok(f) => {
                            batch.blocked_at.remove(&id);
                            if profile.analysis.frame_blocks {
                                // Include zero-byte contracts from accepted host
                                // calls, even when no inference was necessary.
                                batch.indirect_sites.extend(
                                    cx.indirect_sites.into_iter().map(|(pc, n)| ((id, pc), n)),
                                );
                            }
                            batch.functions.insert(id, f);
                            order.push(id);
                            for target in cx.linked {
                                callers.entry(target).or_default().insert(id);
                            }
                            let mut chosen = recovery.states.get(&id).cloned().unwrap_or_default();
                            chosen.extend(cx.sites);
                            settled.insert(id, chosen);
                            abis.insert(id, cx.abi);
                        }
                        Err(_) if recovery.withdraw(id) => {}
                        Err(reason) => {
                            last.insert(id, reason);
                            batch.skipped.insert(id, recovery.original(id, reason));
                        }
                    }
                }
            }
            if again {
                continue;
            }
            if !bridge || !profile.analysis.xmm_inputs || round > 256 {
                break;
            }
            // Unknown code may read any lane that a function leaves behind.
            // One that only the host changes is already in its register file.
            batch.outside = outside(d, &batch, Some(image));
            let written = vectors::written(d, image, &batch);
            let mut asked = false;
            for id in batch.outside.iter().filter(|id| abis.contains_key(id)) {
                asked |= recovery.vouch(*id, written[id].lanes);
            }
            if !asked {
                break;
            }
            first = round + 1;
            for id in recovery.stale(&callers) {
                abis.remove(&id);
                settled.remove(&id);
                guarded.remove(&id);
                batch.functions.remove(&id);
            }
            order.retain(|id| abis.contains_key(id));
        }
    }

    if profile.analysis.frame_blocks {
        // Freeze ordinary call signatures. A continuation must never become
        // a callee or change whether another candidate can be translated.
        let known_sites = sites
            .iter()
            .filter(|(id, _)| abis.contains_key(id))
            .flat_map(|(&id, row)| row.iter().map(move |(&pc, &bytes)| ((id, pc), bytes)))
            .chain(batch.indirect_sites.iter().map(|(&site, &n)| (site, n)))
            .collect();
        batch.indirect_sites.clear();
        let incoming = depths::incoming(d, &abis, &bridges, &known_sites);
        for (&id, evidence) in &d.evidence {
            if evidence.boundary.tier() != super::BoundaryTier::ControlFlow
                || evidence.call_site.is_some()
                || evidence.callback_site.is_some()
                || bridges.contains_key(&id)
                || batch.bridges.contains_key(&id)
                || batch.skipped.get(&id).copied()
                    != Some("cannot establish entry stack pointer at return")
            {
                continue;
            }
            let Some(&(owner, depth)) = incoming.get(&id) else {
                continue;
            };
            let mut cx = Context::new(
                &abis,
                [true; 7],
                settings(host_frames.contains(&id), expanded.contains(&id)),
            );
            cx.image = Some(image);
            cx.frame_bytes = depth;
            cx.indirect = profile.analysis.bridge_calls;
            cx.slots = Some(slots);
            cx.headers = Some(&headers);
            cx.bridges = Some(&bridges);
            cx.open = Some(&open);
            // Do not reuse cleanup inferred under the rejected entry ABI.
            let Ok(f) = lift::lift(id, &d.code, &mut cx) else {
                continue;
            };
            if ir::checked_inputs(&f, STACK).is_err() {
                continue;
            }
            sites.remove(&id);
            for &pc in cx.indirect_sites.keys() {
                batch.cleanup_sources.remove(&(id, pc));
            }
            guarded.remove(&id);
            batch.frame_blocks.insert(id, (owner, depth));
            batch.skipped.remove(&id);
            batch.blocked_at.remove(&id);
            batch.functions.insert(id, f);
            order.push(id);
        }
    }

    if profile.analysis.stack_results {
        let mut resolved = BTreeSet::new();
        recovery.frozen = true;
        for (&id, evidence) in &d.evidence {
            if !batch.skipped.contains_key(&id) {
                continue;
            }
            if !matches!(
                last.get(&id).or(batch.skipped.get(&id)),
                Some(
                    &("cannot establish entry stack pointer at return" | "unknown condition flags")
                )
            ) {
                continue;
            }
            expanded.insert(id);
            host_frames.remove(&id);
            let mut local = BTreeMap::new();
            let mut fresh = false;
            // Each retry resolves at least one more call.
            for _ in 0..64 {
                let states = recovery.states.get(&id).cloned();
                let mut cx = Context::new(&abis, [true; 7], profile);
                cx.stops = stops.contains(&id);
                cx.regroup = regroup.contains(&id);
                cx.states = states.as_ref();
                cx.image = Some(image);
                cx.host_sites = Some(&local);
                cx.indirect = profile.analysis.bridge_calls;
                cx.slots = Some(slots);
                cx.bridges = Some(&bridges);
                cx.open = Some(&open);
                cx.headers = Some(&headers);
                cx.vectors = Some(&vectors);
                cx.blocks = true;
                cx.explicit_stack = true;
                cx.fp_contract = recovery.contracts.get(&id).copied().unwrap_or_default();
                let result = lift::lift(id, &d.code, &mut cx).and_then(|f| {
                    ir::checked_inputs(&f, None)
                        .map(|_| f)
                        .map_err(|e| e.message)
                });
                let pc = cx.pc;
                match result {
                    // A called function that does not balance more likely has a
                    // wrong indirect contract than a deliberate stack effect.
                    Ok(_) if evidence.call_site.is_some() && !cx.indirect_sites.is_empty() => {}
                    Ok(f) => {
                        let mut outputs = cx.abi.changed;
                        outputs[0] = true;
                        batch.functions.insert(id, f);
                        batch.stack_results.insert(id);
                        explicit_fp.insert(id, cx.fp_contract);
                        batch.skipped.remove(&id);
                        batch.blocked_at.remove(&id);
                        batch.cleanup_sources.retain(|(caller, _), _| *caller != id);
                        for &pc in local.keys() {
                            batch.cleanup_sources.insert((id, pc), "pushes");
                        }
                        blocks.insert(id);
                        guarded.remove(&id);
                        let mut chosen = states.clone().unwrap_or_default();
                        chosen.extend(cx.sites);
                        settled.insert(id, chosen);
                        resolved.insert((id, outputs));
                        order.push(id);
                        sites.insert(id, local);
                    }
                    Err(_) if cx.passed_stop && stops.insert(id) => continue,
                    Err(_) if !cx.site_cleanups.is_empty() => {
                        let found = std::mem::take(&mut cx.site_cleanups);
                        local.extend(found);
                        continue;
                    }
                    Err(reason)
                        if unbalanced(reason)
                            && !cx.indirect_sites.is_empty()
                            && regroup.insert(id) =>
                    {
                        local.clear();
                        continue;
                    }
                    Err(reason) => {
                        let target = cx.missing.or(cx.missing_lanes);
                        if profile.analysis.bridge_calls
                            && let Some(target) = target
                            && let Some(n) = return_cleanup(d, target, profile, image)
                        {
                            local.insert(pc, n);
                            batch.bridges.insert(target, n);
                            batch
                                .host_reasons
                                .insert((id, target), "stack result caller");
                            continue;
                        }
                        match recovery.step(id, reason, &cx, &d.code) {
                            recover::Step::Retry => continue,
                            recover::Step::Host { pc, target } if profile.analysis.bridge_calls => {
                                let cleanup = abis[&target].cleanup().unwrap_or(0);
                                local.insert(pc, cleanup);
                                batch
                                    .host_reasons
                                    .insert((id, target), "unavailable XMM result");
                                batch.bridges.insert(target, cleanup);
                                continue;
                            }
                            _ => {}
                        }
                        // The x87 contracts tried before belong to another form.
                        if reason.contains("x87") && !std::mem::replace(&mut fresh, true) {
                            recovery.restart(id);
                            local.clear();
                            continue;
                        }
                        batch.skipped.insert(id, reason);
                    }
                }
                break;
            }
        }
        explicit_outputs.extend(resolved);
    }

    // Every entry exposes EAX. A caller may also consume a changed register,
    // including via another call's inputs. Grow demands until none are new.
    let mut entry_outputs = PRIMARY;
    entry_outputs[2] = profile.target.result == ResultRegisters::EaxEdx;
    let mut needed: BTreeMap<_, _> = order.iter().map(|&id| (id, entry_outputs)).collect();
    needed.extend(&explicit_outputs);
    if profile.analysis.bridge_calls {
        // A call by address goes through the host and takes every register
        // back. No table of direct callers shows what it reads.
        batch.outside = outside(d, &batch, Some(image));
        pinned_by(d, &batch, image); // MEASUREMENT ONLY
        for id in &batch.outside {
            if let (Some(outputs), Some(abi)) = (needed.get_mut(id), abis.get(id)) {
                for (output, changed) in outputs.iter_mut().zip(abi.changed) {
                    *output |= changed;
                }
            }
        }
    }
    loop {
        let mut links = linker(profile, &batch.host_reasons, &batch.stack_results);
        let mut changed = false;
        for &id in &order {
            let outputs = needed[&id];
            links
                .track_results(
                    id,
                    &batch.functions[&id],
                    (!explicit_outputs.contains_key(&id)).then_some(STACK),
                    &outputs,
                    |callee, index| {
                        if callee == u32::MAX { return; } // MEASUREMENT ONLY
                        // Extended outputs follow the ordinary registers and
                        // are always retained, including in compact signatures.
                        if index >= lift::RESULTS.len() {
                            return;
                        }
                        let slot = &mut needed.get_mut(&callee).unwrap()[index];
                        changed |= !*slot;
                        *slot = true;
                    },
                )
                .map_err(|e| format!("call analysis at {id:#x}: {e}"))?;
        }
        if !changed {
            break;
        }
    }

    // Rebuild with compact result slots. No dead register plumbing and no
    // assumption that a non-EAX register is preserved by a calling convention.
    for (&id, outputs) in &needed {
        if let Some(abi) = abis.get_mut(&id) {
            abi.outputs = if abi.diverges { PRIMARY } else { *outputs };
        }
        let mut extra: Vec<_> = lift::RESULTS
            .iter()
            .enumerate()
            .skip(1)
            .filter(|(i, _)| outputs[*i])
            .map(|(_, &r)| lift::INPUTS[r])
            .collect();
        if let Some(abi) = abis.get(&id) {
            extra.extend(
                XMM_LANES
                    .iter()
                    .enumerate()
                    .filter(|(n, _)| abi.xmm_outputs & (1 << n) != 0)
                    .map(|(_, name)| *name),
            );
            extra.extend_from_slice(&["st0", "st1"][..usize::from(abi.fp_contract.1)]);
        }
        if let Some(&(_, count)) = explicit_fp.get(&id) {
            extra.extend_from_slice(&["st0", "st1"][..usize::from(count)]);
        }
        if explicit_outputs.contains_key(&id) {
            extra.push("esp");
        }
        if !extra.is_empty() {
            batch.extra_registers.insert(id, extra);
        }
    }
    let mut bodies = BTreeMap::new();
    for (id, f) in &mut batch.functions {
        let context = |mark| {
            let mut cx = Context::new(
                &abis,
                needed[id],
                settings(host_frames.contains(id), expanded.contains(id)),
            );
            cx.stops = stops.contains(id);
            cx.regroup = regroup.contains(id);
            cx.blocks = blocks.contains(id);
            cx.explicit_stack = explicit_outputs.contains_key(id);
            cx.host_sites = sites.get(id);
            if let Some(&contract) = explicit_fp.get(id) {
                cx.fp_contract = contract;
            }
            if let Some(abi) = abis.get(id) {
                cx.fp_contract = abi.fp_contract;
                cx.xmm_outputs = abi.xmm_outputs;
            }
            if !batch.frame_blocks.contains_key(id) {
                cx.states = settled.get(id);
                cx.settled = true;
            }
            cx.frame_bytes = batch.frame_blocks.get(id).map_or(0, |&(_, depth)| depth);
            cx.image = Some(image);
            cx.indirect = profile.analysis.bridge_calls;
            cx.slots = Some(slots);
            cx.bridges = Some(&bridges);
            cx.open = Some(&open);
            cx.headers = Some(&headers);
            cx.mark = mark;
            cx
        };
        let mut cx = context(false);
        *f = lift::lift(*id, &d.code, &mut cx)
            .map_err(|e| format!("compact lift at {id:#x}: {e}"))?;
        let named = lift::RESULTS.into_iter().zip(cx.abi.changed);
        bodies.insert(
            *id,
            results::Body {
                changed: (named.filter(|(_, changed)| *changed))
                    .map(|(reg, _)| lift::INPUTS[reg])
                    .collect(),
                cleanup: cx.abi.cleanup(),
            },
        );
        if profile.analysis.access_sites
            && let Ok(marked) = lift::lift(*id, &d.code, &mut context(true))
        {
            batch
                .instructions
                .insert(*id, super::regions::instructions(&marked.body));
        }
        #[cfg(test)]
        if (!blocks.contains(id) || split.contains(id)) && replay::TALLY.lock().unwrap().is_some() {
            // Give the block form the same contracts, then compare the two.
            let mut other = Context::new(&abis, needed[id], profile);
            other.stops = cx.stops;
            other.regroup = cx.regroup;
            other.host_sites = cx.host_sites;
            other.fp_contract = cx.fp_contract;
            other.xmm_outputs = cx.xmm_outputs;
            other.states = cx.states;
            other.settled = cx.settled;
            other.image = cx.image;
            other.indirect = cx.indirect;
            other.slots = cx.slots;
            other.bridges = cx.bridges;
            other.open = cx.open;
            other.headers = cx.headers;
            other.blocks = true;
            let mut plain = f.clone();
            if split.contains(id) {
                other.blocks = false;
                plain = lift::lift(*id, &d.code, &mut other)
                    .map_err(|e| format!("structured lift at {id:#x}: {e}"))?;
                other.blocks = true;
            }
            guard_frame(&mut plain, &abis);
            let inlined = cx.abi.leaf_outputs;
            let mut block = lift::lift(*id, &d.code, &mut other);
            if block.is_ok() && other.abi.leaf_outputs != inlined {
                block = Err("only one form inlines a helper");
            }
            replay::check(*id, &plain, block, &|at| image_byte(image, at));
        }
        if guarded.contains(id) && !guard_frame(f, &abis) {
            return Err(format!("lost stack check at {id:#x}"));
        }
        for (site, cleanup) in cx.indirect_sites {
            batch.indirect_sites.insert((*id, site), cleanup);
        }
    }
    #[cfg(test)]
    replay::settle(&batch.functions, &batch.extra_registers, &|at| {
        image_byte(image, at)
    });
    batch.bridges.extend(bridges);
    let none = BTreeSet::new();
    if !profile.analysis.bridge_calls {
        batch.outside = outside(d, &batch, None);
        if profile.analysis.recover_frames {
            recover_frames(&mut batch, profile, &none, false)?;
        } else if profile.analysis.drop_results {
            drop_results(&mut batch, profile, &none, false, &BTreeMap::new())?;
        }
        return Ok(batch);
    }
    let same = restored(&batch);
    saves::reuse(&mut batch.functions, &same);
    let mut same: Restored = (same.into_iter())
        .map(|(id, same)| {
            let names = (batch.extra_registers[&id].iter()).zip(same.iter().skip(1));
            let names = names.filter(|(_, same)| same.is_some());
            (id, names.map(|(name, _)| *name).collect())
        })
        .collect();
    if profile.analysis.recover_frames {
        recover_frames(&mut batch, profile, &none, false)?;
    }
    // Without either option only the proven registers go.
    let trim = profile.analysis.drop_results || profile.analysis.recover_frames;
    let every = batch.functions.keys().copied().collect();
    let pinned = if trim { &none } else { &every };
    // A register that comes back unchanged is no result, whoever calls.
    lane_uses(&batch);
    sites_that_read(&batch, profile, &same)?;
    drop_results(&mut batch, profile, pinned, false, &same)?;
    batch.results = results::report(d, image, &batch, &bodies, &same);
    batch.lanes = vectors::report(&batch, &vectors::written(d, image, &batch));
    Ok(batch)
}

/// Take private slots out of guest memory, then drop the registers that no
/// caller needs back. The `pinned` ones keep every result. In a `closed` batch
/// every caller is present, so vector lanes can go too.
pub(super) fn recover_frames(
    batch: &mut Batch,
    profile: &Profile,
    pinned: &BTreeSet<u32>,
    closed: bool,
) -> Result<(), String> {
    // These run inside another function's frame.
    let mut fixed = batch.stack_results.clone();
    fixed.extend(batch.frame_blocks.keys());
    let mut kept = BTreeMap::new();
    let stuck = super::frames::run(
        &mut batch.functions,
        &fixed,
        &batch.stack_results,
        &batch.extra_registers,
        &mut kept,
    );
    if cfg!(test) {
        println!("{stuck} frames never settled");
    }
    for (id, kept) in kept {
        if let Some(all) = batch.instructions.get_mut(&id) {
            let site = |at: Option<usize>| at.and_then(|at| all.get(at)).copied();
            // Zero marks the read of an argument for a callee.
            *all = kept
                .into_iter()
                .map(|at| site(at).unwrap_or_default())
                .collect();
        }
    }
    drop_results(batch, profile, pinned, closed, &BTreeMap::new())
}

/// Results that always equal the same register at the entry, by the rules for
/// private stack slots in [super::frames] or by [saves].
fn restored(batch: &Batch) -> saves::Same {
    let mut fixed = batch.stack_results.clone();
    fixed.extend(batch.frame_blocks.keys());
    let mut functions = batch.functions.clone();
    super::frames::run(
        &mut functions,
        &fixed,
        &batch.stack_results,
        &batch.extra_registers,
        &mut BTreeMap::new(),
    );
    let mut out = saves::find(&batch.functions, &fixed);
    for (id, names) in &batch.extra_registers {
        if fixed.contains(id) {
            continue;
        }
        let private = super::frames::unchanged_results(&functions[id].body);
        let same = out.entry(*id).or_default();
        same.resize(same.len().max(private.len()), None);
        for (n, same) in same.iter_mut().enumerate() {
            let own = n.checked_sub(1).and_then(|n| names.get(n));
            let own = own.and_then(|name| lift::INPUTS.iter().position(|n| n == name));
            let found = [*same, private.get(n).copied().flatten()];
            *same = own.filter(|_| found.contains(&own));
        }
    }
    out.retain(|id, _| batch.extra_registers.contains_key(id));
    out
}

type Restored = BTreeMap<u32, BTreeSet<&'static str>>;

/// MEASUREMENT ONLY. One row per function: why it counts as reached from outside.
fn pinned_by(d: &Discovery, batch: &Batch, image: &Image<'_>) {
    use std::fmt::Write;
    let Ok(dir) = std::env::var("OX_CAUSES") else { return };
    let host: BTreeSet<u32> = batch.host_reasons.keys().map(|&(_, t)| t).collect();
    let unknown = results::called_from_unknown_code(d, image, batch);
    let mentioned = image.mentioned(batch.functions.keys().copied());
    let mut immediate = BTreeSet::new();
    for i in d.code.values() {
        for n in 0..i.op_count() {
            if matches!(i.op_kind(n), iced_x86::OpKind::Immediate32) {
                immediate.insert(i.immediate32());
            }
        }
        immediate.insert(i.memory_displacement32());
    }
    let (mut data, mut code) = (BTreeSet::new(), BTreeSet::new());
    for s in &image.sections {
        for (n, w) in s.bytes.windows(4).enumerate() {
            if (s.base + n as u32) % 4 == 0 {
                let word = u32::from_le_bytes([w[0], w[1], w[2], w[3]]);
                if s.code { code.insert(word); } else { data.insert(word); }
            }
        }
    }
    let mut rows = String::from("entry\toutside\thost_call\tunknown_code\trefused_code\timmediate\tdata_word\tcode_word\tmentioned\n");
    // Refused code alone: walk with nothing else that pins a function.
    let refused = refused(d, batch);
    for id in batch.functions.keys() {
        let f = |s: &BTreeSet<u32>| u8::from(s.contains(id));
        writeln!(rows, "{id:08x}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}", f(&batch.outside), f(&host), f(&unknown), f(&refused), f(&immediate), f(&data), f(&code), f(&mentioned)).unwrap();
    }
    std::fs::write(format!("{dir}/causes.tsv"), rows).unwrap();
    std::process::exit(0);
}

/// MEASUREMENT ONLY. The walk of `outside` by itself.
fn refused(d: &Discovery, batch: &Batch) -> BTreeSet<u32> {
    use iced_x86::FlowControl;
    let mut out = BTreeSet::new();
    let mut work: Vec<u32> = batch.skipped.keys().copied().collect();
    let mut seen = BTreeSet::new();
    while let Some(at) = work.pop() {
        if !seen.insert(at) {
            continue;
        }
        // A converted function reached by a jump goes on for the refused one.
        if batch.functions.contains_key(&at) {
            out.insert(at);
            continue;
        }
        let Some(i) = d.code.get(&at) else { continue };
        if lift::direct_branch(i) || i.is_call_near() {
            work.push(i.near_branch32());
        }
        if !matches!(
            i.flow_control(),
            FlowControl::UnconditionalBranch | FlowControl::IndirectBranch | FlowControl::Return
        ) {
            work.push(i.next_ip32());
        }
    }
    out
}

/// Functions that a host call or the code of a refused function leads to, and
/// those whose address the program can store or pass on. The last need the
/// `image`. They matter where calls by address convert.
pub(super) fn outside(d: &Discovery, batch: &Batch, image: Option<&Image<'_>>) -> BTreeSet<u32> {
    use iced_x86::FlowControl;
    let mut out: BTreeSet<u32> = (batch.host_reasons.keys())
        .map(|&(_, target)| target)
        .collect();
    if let Some(image) = image {
        out.extend(results::called_from_unknown_code(d, image, batch));
        out.extend(image.mentioned(batch.functions.keys().copied()));
    }
    // No code starts inside an instruction, so nothing is called from there.
    let refused = batch.skipped.iter().filter(|&(_, &why)| why != INTERIOR);
    let mut work: Vec<u32> = refused.map(|(&id, _)| id).collect();
    let mut seen = BTreeSet::new();
    while let Some(at) = work.pop() {
        if !seen.insert(at) {
            continue;
        }
        // A converted function reached by a jump goes on for the refused one.
        if batch.functions.contains_key(&at) {
            out.insert(at);
            continue;
        }
        let Some(i) = d.code.get(&at) else { continue };
        if lift::direct_branch(i) || i.is_call_near() {
            work.push(i.near_branch32());
        }
        if !matches!(
            i.flow_control(),
            FlowControl::UnconditionalBranch | FlowControl::IndirectBranch | FlowControl::Return
        ) {
            work.push(i.next_ip32());
        }
    }
    out
}


/// MEASUREMENT ONLY. What becomes of each lane that a call hands back.
fn lane_uses(batch: &Batch) {
    use crate::ir::Exit;
    const OP: u8 = 1;
    const CALL: u8 = 2;
    const HOST: u8 = 4;
    const LOOP: u8 = 8;
    const JOIN: u8 = 16;
    const RETURN: u8 = 32;
    struct Scan<'a> {
        batch: &'a Batch,
        uses: Vec<(usize, u8)>,
    }
    type Env = Vec<Option<usize>>;
    impl Scan<'_> {
        fn mark(&mut self, env: &Env, v: ir::Value, how: u8) {
            if let ir::Value::Slot(n) = v
                && let Some(id) = env[n]
            {
                self.uses[id].1 |= how;
            }
        }
        fn block(&mut self, mut b: &ir::Block, env: &mut Env) {
            let outer = env.len();
            loop {
                for &op in &b.ops {
                    let mut copy = op;
                    copy.map_values(&mut |v| {
                        self.mark(env, v, OP);
                        v
                    });
                    if op.produces_value() {
                        env.push(None);
                    }
                }
                let added = b.exit.child_slots();
                let all = |s: &mut Self, env: &Env, vs: &[ir::Value], how| {
                    vs.iter().for_each(|&v| s.mark(env, v, how));
                };
                match &b.exit {
                    Exit::Branch { condition, yes, no } => {
                        self.mark(env, *condition, OP);
                        self.block(yes, env);
                        b = no;
                    }
                    Exit::Join { condition, yes, no, next } => {
                        self.mark(env, *condition, OP);
                        self.block(yes, env);
                        self.block(no, env);
                        env.extend((0..added).map(|_| None));
                        b = next;
                    }
                    Exit::Loop { initial, body } => {
                        all(self, env, initial, LOOP);
                        env.extend((0..added).map(|_| None));
                        b = body;
                    }
                    Exit::Continue(vs) => {
                        all(self, env, vs, LOOP);
                        break;
                    }
                    Exit::Yield(vs) => {
                        all(self, env, vs, JOIN);
                        break;
                    }
                    Exit::Return(v) | Exit::ReturnWithStack { value: v, .. } => {
                        self.mark(env, *v, RETURN);
                        break;
                    }
                    Exit::ReturnMany { values, .. } => {
                        all(self, env, values, RETURN);
                        break;
                    }
                    Exit::TailCall { arguments, .. } => {
                        all(self, env, arguments, HOST);
                        break;
                    }
                    Exit::Call { target, arguments, next } | Exit::CallMany { target, arguments, next, .. } => {
                        let callee = match target {
                            ir::Value::Literal(_, id) => Some(*id as u32),
                            ir::Value::Slot(_) => None,
                        };
                        let callee = callee.filter(|id| {
                            (self.batch.functions.get(id)).is_some_and(|f| f.inputs.len() == arguments.len())
                        });
                        all(self, env, arguments, if callee.is_some() { CALL } else { HOST });
                        for n in 0..added {
                            let lane = match callee {
                                Some(id) => (self.batch.extra_registers.get(&id))
                                    .and_then(|names| names.get(n.checked_sub(1)?))
                                    .is_some_and(|name| XMM_LANES.contains(name)),
                                None => added >= 39 && n >= added - 32,
                            };
                            env.push(lane.then(|| {
                                self.uses.push((usize::from(callee.is_none()), 0));
                                self.uses.len() - 1
                            }));
                        }
                        b = next;
                    }
                }
            }
            env.truncate(outer);
        }
    }
    let mut scan = Scan { batch, uses: vec![] };
    for f in batch.functions.values() {
        scan.block(&f.body, &mut vec![None; f.inputs.len()]);
    }
    for kind in 0..2 {
        let mut counts = BTreeMap::<&str, usize>::new();
        for &(_, how) in scan.uses.iter().filter(|u| u.0 == kind) {
            let name = match how {
                0 => "never used",
                h if h & (OP | CALL) != 0 => "read by an instruction or a converted callee",
                HOST => "only passed to the next host call",
                RETURN => "only returned",
                LOOP => "only carried by a loop",
                _ => "only passed on, in several of these ways",
            };
            *counts.entry(name).or_default() += 1;
        }
        eprintln!("SITES lane uses, {}: {counts:?}", ["converted callee", "call by address or host"][kind]);
    }
}

/// MEASUREMENT ONLY. Suppose that no function called by address returns ECX,
/// EDX and the rest. Which results of calls by address are then still read?
fn sites_that_read(batch: &Batch, profile: &Profile, same: &Restored) -> Result<(), String> {
    let order = super::regions::callee_first(&batch.functions);
    let mut force = [true, false, false, false, false, false, false];
    let mut keep = BTreeMap::new();
    for (&id, f) in &batch.functions {
        let names = (batch.extra_registers.get(&id)).map_or(&[][..], Vec::as_slice);
        let odd = batch.stack_results.contains(&id)
            || batch.frame_blocks.contains_key(&id)
            || super::frames::results(&f.body) != Some(names.len() + 1);
        let mut flags = vec![true];
        let free = |n: &&str| lift::INPUTS.contains(n) || XMM_LANES.contains(n);
        flags.extend(names.iter().map(|n| odd || !free(n)));
        keep.insert(id, flags);
    }
    for round in 0.. {
        let mut links = linker(profile, &batch.host_reasons, &batch.stack_results);
        let mut changed = false;
        let mut readers = [0usize; 7];
        // Lanes handed back at each kind of call, and those read afterwards.
        let (mut back, mut read) = ([0usize; 2], [0usize; 2]);
        let lane = |callee: u32, index: usize| {
            let names = batch.extra_registers.get(&callee);
            names.is_some_and(|n| index > 0 && n.get(index - 1).is_some_and(|n| XMM_LANES.contains(n)))
        };
        let (mut sites, mut first) = (0usize, vec![Vec::new(); 7]);
        for id in &order {
            let outputs = keep[id].clone();
            links
                .track_results(
                    *id,
                    &batch.functions[id],
                    (!batch.stack_results.contains(id)).then_some(STACK),
                    &outputs,
                    |callee, index| {
                        if callee != u32::MAX && index == usize::MAX {
                            let names = batch.extra_registers.get(&callee);
                            back[0] += names.map_or(0, |n| n.iter().filter(|n| XMM_LANES.contains(n)).count());
                            return;
                        }
                        if callee != u32::MAX && lane(callee, index) {
                            read[0] += 1;
                        }
                        if callee == u32::MAX {
                            if index == usize::MAX {
                                sites += 1;
                            } else if index == usize::MAX - 1 {
                                back[1] += 32;
                            } else if index >= 100 {
                                read[1] += 1;
                            } else {
                                readers[index] += 1;
                                first[index].push(*id);
                            }
                        } else if let Some(slot) =
                            keep.get_mut(&callee).and_then(|f| f.get_mut(index))
                        {
                            changed |= !*slot;
                            *slot = true;
                        }
                    },
                )
                .map_err(|e| format!("measurement at {id:#x}: {e}"))?;
        }
        if changed {
            continue;
        }
        eprintln!("SITES round {round} calls by address {sites} readers {readers:?} forced {force:?}");
        eprintln!("SITES lanes back from converted callees {} read {}; from calls by address {} read {}", back[0], read[0], back[1], read[1]);
        for (n, list) in first.iter().enumerate().skip(1) {
            let list: BTreeSet<_> = list.iter().collect();
            eprintln!("SITES {} functions {} {:x?}", lift::INPUTS[lift::RESULTS[n]], list.len(), list.iter().take(12).collect::<Vec<_>>());
        }
        // A register that some site reads has to come back from every target.
        let mut grew = false;
        for n in 1..7 {
            if readers[n] != 0 && !force[n] {
                (force[n], grew) = (true, true);
            }
        }
        if !grew {
            break;
        }
        for id in &batch.outside {
            let names = (batch.extra_registers.get(id)).map_or(&[][..], Vec::as_slice);
            for (i, name) in names.iter().enumerate() {
                let n = lift::RESULTS.iter().position(|&r| lift::INPUTS[r] == *name);
                let proven = same.get(id).is_some_and(|s| s.contains(name));
                if n.is_some_and(|n| force[n]) && !proven {
                    keep.get_mut(id).unwrap()[i + 1] = true;
                }
            }
        }
    }
    Ok(())
}

/// Drop the integer registers and vector lanes that no caller needs back. The
/// `pinned` functions and those reached from outside keep every result, except
/// the ones listed as `restored`.
pub(super) fn drop_results(
    batch: &mut Batch,
    profile: &Profile,
    pinned: &BTreeSet<u32>,
    closed: bool,
    restored: &Restored,
) -> Result<(), String> {
    let order = super::regions::callee_first(&batch.functions);
    // These run inside another function's frame.
    let mut fixed = batch.stack_results.clone();
    fixed.extend(batch.frame_blocks.keys());
    let mut keep = BTreeMap::new();
    for (&id, f) in &batch.functions {
        let names = batch
            .extra_registers
            .get(&id)
            .map_or(&[][..], Vec::as_slice);
        let wide = profile.target.result == ResultRegisters::EaxEdx;
        let plain = |name: &str| {
            (closed && !name.starts_with("out_")
                || lift::INPUTS.contains(&name)
                || XMM_LANES.contains(&name))
                && !(wide && name == "edx")
        };
        let same = restored.get(&id);
        let same = |name: &str| same.is_some_and(|r| r.contains(name));
        let all = pinned.contains(&id) || !closed && batch.outside.contains(&id);
        let odd = fixed.contains(&id) || super::frames::results(&f.body) != Some(names.len() + 1);
        let mut flags = vec![true];
        flags.extend((names.iter()).map(|name| odd || (all || !plain(name)) && !same(name)));
        keep.insert(id, flags);
    }
    loop {
        let mut links = linker(profile, &batch.host_reasons, &batch.stack_results);
        let mut changed = false;
        for id in &order {
            let outputs = keep[id].clone();
            links
                .track_results(
                    *id,
                    &batch.functions[id],
                    (!batch.stack_results.contains(id)).then_some(STACK),
                    &outputs,
                    |callee, index| {
                        if let Some(slot) = keep.get_mut(&callee).and_then(|f| f.get_mut(index)) {
                            changed |= !*slot;
                            *slot = true;
                        }
                    },
                )
                .map_err(|e| format!("result analysis at {id:#x}: {e}"))?;
        }
        if !changed {
            break;
        }
    }
    keep.retain(|_, flags| flags.contains(&false));
    for (&id, f) in &mut batch.functions {
        super::frames::drop_results(f, id, &keep);
        if let Some(flags) = keep.get(&id)
            && let Some(names) = batch.extra_registers.get_mut(&id)
        {
            let mut flags = flags[1..].iter();
            names.retain(|_| *flags.next().unwrap());
            if names.is_empty() {
                batch.extra_registers.remove(&id);
            }
        }
    }
    Ok(())
}

#[cfg(test)]
fn image_byte(image: &Image<'_>, at: u32) -> Option<u8> {
    let s = image.section(at)?;
    s.bytes.get((at - s.base) as usize).copied()
}

// Refusal of a start that `exclude_instruction_interiors` leaves out.
const INTERIOR: &str = "data pointer inside a reachable instruction";

// Structured functions with more operations than this also try block form.
const LARGE: usize = 4096;

type Checked = std::result::Result<(Vec<usize>, bool), ir::Error>;

/// Prove the stack at every return, or check ESP there when it runs. Says
/// whether it added that check.
fn check_stack(f: &mut Function, abis: &BTreeMap<u32, Abi>, profile: &Profile) -> Checked {
    let e = match ir::checked_inputs(f, STACK) {
        Ok(uses) => return Ok((uses, false)),
        Err(e) => e,
    };
    if profile.analysis.runtime_stack_checks
        && e.message == "cannot establish entry stack pointer at return"
        && guard_frame(f, abis)
    {
        return ir::checked_inputs(f, STACK).map(|uses| (uses, true));
    }
    Err(e)
}

// Refusals that a different argument count at some call could cure.
fn unbalanced(reason: &str) -> bool {
    matches!(
        reason,
        "cannot establish entry stack pointer at return"
            | "ambiguous indirect cleanup"
            | "inconsistent callee cleanup"
    )
}

// Refusals that depend on how paths are split, not on what they execute.
fn structural(reason: &str) -> bool {
    matches!(
        reason,
        "cycle"
            | "expanded instruction limit"
            | "branch nesting limit"
            | "control flow nesting exceeds 64"
            | "cannot establish entry stack pointer at return"
            | "missing instruction"
            | "loop has no return path"
            | "loop changes string direction"
            | "nested string comparison"
            | "untracked repeat header"
            | "live x87 stack at boundary"
            | "unavailable x87 status at loop boundary"
            | "unknown XMM value at loop boundary"
            | "unknown XMM input"
            | "unknown condition flags"
            | "unknown x87 input"
            | "x87 depth changes in loop"
    )
}

// Some aligned frames keep the unaligned stack in a nonvolatile GPR.
// A call may still change that register. Follow its corresponding output
// only to propose a check of the actual ESP at return.
fn guard_frame(f: &mut Function, abis: &BTreeMap<u32, Abi>) -> bool {
    ir::guard_returns(f, STACK, |target, args, index| {
        let reg = match args.len() {
            n if (10..=12).contains(&n) || ir::state_arity(n) => {
                let reg = *lift::RESULTS.get(index)?;
                // A checked host preservation mask keeps the incoming
                // binding. The unused output must not replace it.
                if let Some(mask) = args.get(10) {
                    let ir::Value::Literal(ir::Type::U32, mask) = *mask else {
                        return None;
                    };
                    if mask & (1 << reg) != 0 {
                        return None;
                    }
                }
                reg
            }
            8 | 42..=44 => {
                let ir::Value::Literal(ir::Type::U32, id) = target else {
                    return None;
                };
                let abi = abis.get(&(id as u32))?;
                // Compact linked calls omit dead results. Unchanged
                // registers still use the original input binding.
                let slot = (0..lift::RESULTS.len())
                    .filter(|&n| abi.outputs[n])
                    .nth(index)?;
                if !abi.changed[slot] {
                    return None;
                }
                lift::RESULTS[slot]
            }
            _ => return None,
        };
        matches!(reg, 3 | 5 | 6 | 7).then_some(args[reg])
    })
}

// Prefer an isolated deficit on the failed path. If multiple calls
// contribute, use all return paths before consulting push groups.
fn infer_cleanup(
    f: &Function,
    e: &ir::Error,
    cx: &Context<'_>,
    mode: super::profile::MultiCallCleanup,
) -> Option<(BTreeMap<u32, u16>, &'static str)> {
    use super::profile::MultiCallCleanup;
    let site = |args: &[ir::Value]| {
        let Some(ir::Value::Literal(ir::Type::U32, pc)) = args.get(11) else {
            return None;
        };
        let pc = *pc as u32;
        ((args.len() == 12 || ir::state_arity(args.len()))
            && cx.indirect_sites.get(&pc) == Some(&0))
        .then_some(pc)
    };
    let mut unresolved = Vec::new();
    if let Some(delta) = ir::return_displacement(f, STACK, e, |args| unresolved.extend(site(args)))
    {
        if let [pc] = unresolved.as_slice() {
            let bytes = u16::try_from(delta.checked_neg()?).ok()?;
            return (bytes != 0).then_some((BTreeMap::from([(*pc, bytes)]), "return"));
        }
        if unresolved.is_empty() {
            return None;
        }
    }
    // The single-path walker stops at loops. Try the bounded all-exits
    // pass even if the failed return is beyond a loop such as REP MOVS.
    if mode == MultiCallCleanup::Off
        || e.message != "cannot establish entry stack pointer at return"
    {
        return None;
    }
    let mut rows = ir::return_paths(f, STACK, site)?;
    for (_, offset) in &mut rows {
        *offset = offset.checked_neg()?;
    }
    let (mut contracts, source) = if let Some(solution) = equations::solve(&rows) {
        (solution, "paths")
    } else {
        if mode != MultiCallCleanup::Pushes {
            return None;
        }
        (equations::grouped(&rows, cx)?, "pushes")
    };
    contracts.retain(|_, bytes| *bytes != 0);
    (!contracts.is_empty()).then_some((contracts, source))
}

// A skipped callee has no validated IR frame. Inspect reachable returns
// independently of arithmetic support. An unresolved exit, differing cleanup
// or exhausted budget rules the bridge out. This is a contract for the host
// to check on return, not proof that the callee actually balances its stack.
pub(super) fn return_cleanup(
    d: &Discovery,
    target: u32,
    profile: &Profile,
    image: &Image<'_>,
) -> Option<u16> {
    match exits(d, target, profile, image)? {
        Exits::Returns(bytes) => Some(bytes),
        Exits::Never => Some(0),
        Exits::Elsewhere => None,
    }
}

fn leaves_elsewhere(d: &Discovery, target: u32, profile: &Profile, image: &Image<'_>) -> bool {
    matches!(exits(d, target, profile, image), Some(Exits::Elsewhere))
}

/// How control leaves a callee that has no validated frame.
enum Exits {
    /// Every return seen removes this many argument bytes.
    Returns(u16),
    /// Every path ends at a trap, so no caller sees the stack again.
    Never,
    /// Only jumps to targets nobody can follow, such as kernel imports. Each
    /// call site has to show how many bytes were removed.
    Elsewhere,
}

fn exits(d: &Discovery, target: u32, profile: &Profile, image: &Image<'_>) -> Option<Exits> {
    use iced_x86::{Code, FlowControl};
    let mut seen = BTreeSet::new();
    let mut work = vec![target];
    let mut budget = profile.analysis.max_expanded_instructions;
    let mut result = None;
    let mut elsewhere = false;
    while let Some(pc) = work.pop() {
        if !seen.insert(pc) {
            continue;
        }
        budget = budget.checked_sub(1)?;
        let decoded;
        let i = match d.code.get(&pc) {
            Some(i) => i,
            None => {
                decoded = switch::decode(image, pc)?;
                &decoded
            }
        };
        if let Some(table) = switch::table(image, i, &mut budget) {
            work.push(table.guard.near_branch32());
            work.extend(table.cases);
        } else if lift::direct_branch(i) {
            work.push(i.near_branch32());
            if !i.is_jmp_short_or_near() {
                work.push(i.next_ip32());
            }
        } else if matches!(i.code(), Code::Retnd | Code::Retnd_imm16) {
            let n = if i.code() == Code::Retnd {
                0
            } else {
                i.immediate16()
            };
            if (n != 0 && profile.target.abi == super::profile::Abi::Cdecl)
                || *result.get_or_insert(n) != n
            {
                return None;
            }
        } else if i.code() == Code::Int_imm8 && i.immediate8() == 0x2d {
            // The kernel resumes after the INT3 that follows.
            let trap = switch::decode(image, i.next_ip32())?;
            let skip = trap.code() == Code::Int3;
            work.push(if skip { trap.next_ip32() } else { trap.ip32() });
        } else if profile.analysis.partial_cleanup
            && i.code() == Code::Int3
            && (d.entries.contains(&i.next_ip32()) || !d.code.contains_key(&i.next_ip32()))
        {
            // Another function starts here, or nothing does. No path goes on.
        } else if matches!(
            i.flow_control(),
            FlowControl::Next
                | FlowControl::Call
                | FlowControl::IndirectCall
                | FlowControl::Interrupt
        ) {
            work.push(i.next_ip32());
        } else if profile.analysis.partial_cleanup
            && (i.flow_control() == FlowControl::Exception || i.code() == Code::Hlt)
        {
            // This path never returns, so it needs no cleanup.
        } else if i.code() == Code::Jmp_ptr1632 {
            // Code reloads CS this way. The segments of the image are flat.
            work.push(i.far_branch32());
        } else if profile.analysis.partial_cleanup && i.code() == Code::Jmp_rm32 {
            // A tail jump must keep the cleanup of the other returns, so it adds
            // no evidence.
            let base = i.memory_displacement32();
            if i.op0_kind() == iced_x86::OpKind::Memory
                && i.memory_base() == iced_x86::Register::None
                && i.memory_index_scale() == 4
                && let Some(cases) = switch::private_cases(image, target, base, &mut budget)
            {
                work.extend(cases);
            } else {
                elsewhere = true;
            }
        } else {
            return None;
        }
    }
    Some(match result {
        Some(bytes) => Exits::Returns(bytes),
        None if elsewhere => Exits::Elsewhere,
        None if profile.analysis.partial_cleanup => Exits::Never,
        None => return None,
    })
}

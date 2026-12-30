//! Close the direct call graph before handing it to the IR linker.
//! A skipped dependency cannot turn into a host stub in standalone Rust.
pub(super) mod bounds;
mod depths;
mod equations;
mod recover;
pub(super) mod replay;
pub(super) mod results;
mod starts;
pub(super) mod switch;
pub(super) mod trail;
mod vectors;
use super::image::Image;
use super::{
    Profile, STACK,
    discover::Discovery,
    externals::{Slots, entry_at},
    lift::{self, Abi, Context, PRIMARY},
    profile::ResultRegisters,
    workers,
};
use crate::ir::{self, Function, Linker, ResultBodies};
use std::collections::{BTreeMap, BTreeSet};

#[rustfmt::skip]
const XMM_LANES: [&str; 32] = ["xmm0_0", "xmm0_1", "xmm0_2", "xmm0_3", "xmm1_0", "xmm1_1", "xmm1_2", "xmm1_3", "xmm2_0", "xmm2_1", "xmm2_2", "xmm2_3", "xmm3_0", "xmm3_1", "xmm3_2", "xmm3_3", "xmm4_0", "xmm4_1", "xmm4_2", "xmm4_3", "xmm5_0", "xmm5_1", "xmm5_2", "xmm5_3", "xmm6_0", "xmm6_1", "xmm6_2", "xmm6_3", "xmm7_0", "xmm7_1", "xmm7_2", "xmm7_3"];

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(super) struct CleanResults {
    /// Methods with a known slot in a bound table.
    pub table_targets: BTreeSet<u32>,
    pub declared: BTreeSet<u32>,
    pub wide: BTreeSet<u32>,
    pub floats: BTreeSet<u32>,
    /// C decorations give the bridge a word result. They say nothing
    /// about which integer registers the body changes.
    pub word_abi: BTreeSet<u32>,
    pub trim_x87: bool,
}

#[derive(Default, serde::Serialize, serde::Deserialize)]
pub(super) struct Batch {
    /// With `access_sites`, whether each access stores, and its instruction.
    pub instructions: BTreeMap<u32, Vec<(bool, u32)>>,
    pub functions: BTreeMap<u32, Function>,
    pub proposals: BTreeMap<u32, super::Proposal>,
    pub frame_blocks: BTreeMap<u32, (u32, u32)>,
    pub bridges: BTreeMap<u32, u16>,
    pub indirect_sites: BTreeMap<(u32, u32), u16>,
    #[serde(deserialize_with = "super::cache_strings::map")]
    pub cleanup_sources: BTreeMap<(u32, u32), &'static str>,
    #[serde(deserialize_with = "super::cache_strings::map")]
    pub host_reasons: BTreeMap<(u32, u32), &'static str>,
    #[serde(deserialize_with = "super::cache_strings::map")]
    pub skipped: BTreeMap<u32, &'static str>,
    pub blocked_by: BTreeMap<u32, super::BlockedCall>,
    pub blocked_at: BTreeMap<u32, (u32, String)>,
    #[serde(deserialize_with = "super::cache_strings::lists")]
    pub extra_registers: BTreeMap<u32, Vec<&'static str>>,
    pub stack_results: BTreeSet<u32>,
    /// Functions reached from code that is not converted. It may read any
    /// register they leave behind.
    pub outside: BTreeSet<u32>,
    /// What each register holds after a call, as a table with its proofs.
    pub results: String,
    /// The same for each vector lane.
    pub lanes: String,
    /// With `tolerant`, functions whose results cannot be followed, and why.
    pub failed: BTreeMap<u32, String>,
    pub tolerant: bool,
    /// The size of what an input points to, where a table says so.
    pub extents: super::frames::Extents,
    /// Return registers observed when checking declared external bodies.
    pub abi_results: BTreeMap<u32, ExternalResults>,
    pub clean: Option<CleanResults>,
    /// Possible pointer targets in a clean run, including bound table entries.
    pub address_taken: BTreeSet<u32>,
    /// Possible EDX:EAX results of address-taken functions without a declaration.
    pub unproven_integer_pairs: BTreeSet<u32>,
    /// Vector lanes that recovery could not supply on every return.
    pub(super) unproven_lanes: BTreeMap<u32, u32>,
    /// Callers that need each register in the last result analysis.
    #[serde(deserialize_with = "super::cache_strings::register_keys")]
    pub result_readers: BTreeMap<(u32, &'static str), BTreeSet<u32>>,
    /// A caller outside clean's export tree that needs this register.
    #[serde(deserialize_with = "super::cache_strings::register_keys")]
    pub external_readers: BTreeMap<(u32, &'static str), u32>,
}

impl Batch {
    pub(super) fn unproven_lanes(&self, id: u32) -> impl Iterator<Item = &'static str> {
        let mask = self.unproven_lanes.get(&id).copied().unwrap_or(0);
        XMM_LANES
            .into_iter()
            .enumerate()
            .filter_map(move |(n, name)| (mask & (1 << n) != 0).then_some(name))
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct ExternalResults {
    pub locations: String,
    pub writes_edx: bool,
    #[serde(deserialize_with = "super::cache_strings::list")]
    pub clobbers: Vec<&'static str>,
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
    slots: &Slots,
    image: &Image<'_>,
) -> Result<Batch, String> {
    lower_with(d, profile, slots, image, Purpose::Translate)
}

pub(super) fn lower_clean(
    d: &Discovery,
    profile: &Profile,
    slots: &Slots,
    image: &Image<'_>,
    clean: &CleanResults,
) -> Result<Batch, String> {
    lower_with(d, profile, slots, image, Purpose::Clean(clean))
}

pub(super) fn lower_for(
    d: &Discovery,
    profile: &Profile,
    slots: &Slots,
    image: &Image<'_>,
    entries: &BTreeSet<u32>,
) -> Result<Batch, String> {
    lower_with(d, profile, slots, image, Purpose::Verify(entries))
}

#[derive(Clone, Copy)]
enum Purpose<'a> {
    Translate,
    Clean(&'a CleanResults),
    Verify(&'a BTreeSet<u32>),
}

fn lower_with(
    d: &Discovery,
    profile: &Profile,
    slots: &Slots,
    image: &Image<'_>,
    purpose: Purpose<'_>,
) -> Result<Batch, String> {
    let mut rejected = BTreeSet::new();
    let mut starts = starts::Starts::new(d, profile, slots, image);
    loop {
        if let Some(batch) =
            lower_batch(d, profile, slots, image, &mut rejected, &mut starts, purpose)?
        {
            return Ok(batch);
        }
    }
}

fn lower_batch(
    d: &Discovery,
    profile: &Profile,
    slots: &Slots,
    image: &Image<'_>,
    rejected: &mut BTreeSet<(u32, u32)>,
    starts: &mut starts::Starts<'_, '_>,
    purpose: Purpose<'_>,
) -> Result<Option<Batch>, String> {
    let mut entries: BTreeSet<_> = d
        .entries
        .iter()
        .copied()
        .filter(|&id| entry_at(slots, id).is_none())
        .collect();
    let mut roots = match purpose {
        Purpose::Verify(wanted) => entries.intersection(wanted).copied().collect(),
        _ => entries.clone(),
    };
    let mut deferred = BTreeSet::new();
    let mut new_roots = BTreeSet::new();
    let mut initial = true;
    let mut recursive = BTreeMap::<u32, BTreeMap<u32, Abi>>::new();
    let threads = workers::count();
    let mut recovery = recover::Recovery::default();
    let mut callers = BTreeMap::<u32, BTreeSet<u32>>::new();
    let mut settled = BTreeMap::<u32, BTreeMap<u32, lift::transfer::Site>>::new();
    let mut headers = BTreeMap::new();
    for i in d.code.values() {
        if lift::direct_branch(i)
            && i.near_branch32() <= i.ip32()
            && entry_at(slots, i.near_branch32()).is_none()
        {
            // Ordered by address, so the final insertion is the last possible latch.
            headers.insert(i.near_branch32(), i.ip32());
        }
    }
    let vectors = lift::xmm_input::consumed(&entries, &d.code, slots);
    let mut batch = Batch::default();
    let mut scanned_entries = entries.len();
    if let Purpose::Clean(clean) = purpose {
        batch.address_taken = image.mentioned(entries.iter().copied());
        batch.address_taken.extend(entries.intersection(&clean.table_targets));
        batch.clean = Some(clean.clone());
    }
    if profile.analysis.exclude_instruction_interiors {
        for (&entry, source) in &d.evidence {
            if entry_at(slots, entry).is_none()
                && source.call_site.is_none()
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
    let mut bridge = false;
    loop {
        if bridge && initial {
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
            let pending: Vec<_> = roots.iter().copied().collect();
            for root in pending {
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
                    cx.private_entry = !d.entries.contains(&id);
                    cx.recursive = recursive.get(&id);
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
                    starts.record(std::mem::take(&mut cx.private_code));
                    if let Some((target, why)) = cx.external_failure {
                        let sig = &slots[&target];
                        let mut detail = format!("{why}: {} ({target:#010x})", sig.name);
                        if let Some(reason) = &sig.rejected {
                            detail.push_str(&format!(": {reason}"));
                        }
                        batch.failed.insert(id, detail);
                        batch.skipped.insert(id, why);
                        continue;
                    }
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
                                roots.extend(
                                    stale.iter().copied().filter(|id| abis.contains_key(id)),
                                );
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
                    if let Some(target) = cx.missing.filter(|t| active.contains(t))
                        && !rejected.contains(&(id, target))
                        && let Some(Exits::Returns(bytes)) = exits(d, target, profile, image, slots)
                    {
                        let abi = Abi::recursive(bytes, profile.target.direction);
                        recursive.entry(id).or_default().insert(target, abi);
                        continue;
                    }
                    // An unproven back edge or missing SIMD argument can make just this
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
                        } else if let Some(n) = return_cleanup(d, target, profile, image, slots) {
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
                        } else if let Some(n) = return_cleanup(d, target, profile, image, slots) {
                            let pc = cx.pc;
                            sites.entry(id).or_default().insert(pc, n);
                            batch
                                .host_reasons
                                .insert((id, target), "callee leaves through a host jump");
                            batch.bridges.insert(target, n);
                            continue;
                        } else if !open.contains(&target)
                            && leaves_elsewhere(d, target, profile, image, slots)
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
                        } else {
                            if !entries.contains(&target) {
                                match starts.admit(id, cx.pc, target) {
                                    Ok(()) => {
                                        entries.insert(target);
                                        roots.insert(target);
                                    }
                                    Err(why) => {
                                        batch.skipped.insert(target, why);
                                    }
                                }
                            }
                            let special = batch.frame_blocks.contains_key(&target)
                                || batch.stack_results.contains(&target);
                            if !special && !batch.skipped.contains_key(&target) {
                                work.push(target);
                                continue;
                            }
                            if bridge && entries.contains(&target) && checked.insert(target) {
                                if let Some(n) = return_cleanup(d, target, profile, image, slots) {
                                    bridges.insert(target, n);
                                    continue;
                                }
                                if leaves_elsewhere(d, target, profile, image, slots) {
                                    open.insert(target);
                                    continue;
                                }
                            }
                            let why = if entries.contains(&target) {
                                "unsupported callee"
                            } else {
                                "missing call target"
                            };
                            batch.skipped.insert(id, why);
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
                            other.private_entry = cx.private_entry;
                            other.recursive = cx.recursive;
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
            let last_pass = bridge || batch.clean.is_some() && !profile.analysis.bridge_calls;
            let exhausted = round > 256;
            if batch.clean.is_some() && scanned_entries != entries.len() {
                batch
                    .address_taken
                    .extend(image.mentioned(entries.iter().copied()));
                scanned_entries = entries.len();
            }
            if !last_pass || !profile.analysis.xmm_inputs || exhausted && batch.clean.is_none() {
                break;
            }
            // Unknown code may read any lane that a function leaves behind.
            // One that only the host changes is already in its register file.
            batch.outside = outside(d, &batch, slots, Some(image));
            let written = vectors::written(d, image, &batch);
            let mut asked = false;
            for (&id, words) in &written {
                let Some(abi) = abis.get(&id) else { continue };
                // A decorated word result does not promise any XMM lanes.
                // Direct reads already ask for their lanes through Recovery.
                let declared = batch
                    .clean
                    .as_ref()
                    .is_some_and(|c| c.declared.contains(&id) || c.word_abi.contains(&id));
                let float = batch.clean.as_ref().is_some_and(|c| c.floats.contains(&id));
                let lanes = if float && abi.fp_contract.1 == 0 {
                    words.lanes & 1
                } else if !declared
                    && (batch.outside.contains(&id) || batch.address_taken.contains(&id))
                {
                    words.lanes
                } else {
                    0
                };
                if exhausted {
                    let missing = lanes & !abi.xmm_outputs;
                    if missing != 0 {
                        *recovery.unproven.entry(id).or_default() |= missing;
                    }
                } else {
                    asked |= recovery.vouch(id, lanes);
                }
            }
            if !asked {
                break;
            }
            first = round + 1;
            for id in recovery.stale(&callers) {
                if abis.remove(&id).is_some() {
                    roots.insert(id);
                }
                settled.remove(&id);
                guarded.remove(&id);
                batch.functions.remove(&id);
            }
            order.retain(|id| abis.contains_key(id));
        }
        if !bridge && profile.analysis.bridge_calls {
            bridge = true;
            roots.extend(&entries);
            continue;
        }

        // No accepted body may depend on a guessed ABI. Retry with the existing
        // host fallback for back edges whose definition could not confirm it.
        let before = rejected.len();
        for (&caller, targets) in &recursive {
            for (&target, assumed) in targets {
                if !abis.contains_key(&caller)
                    || !abis
                        .get(&target)
                        .is_some_and(|abi| abi.accepts_recursion(assumed))
                {
                    rejected.insert((caller, target));
                }
            }
        }
        if rejected.len() != before {
            return Ok(None);
        }

        if initial && profile.analysis.frame_blocks {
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
            let candidates = d.evidence.iter().filter_map(|(&id, evidence)| {
                if evidence.boundary.tier() != super::BoundaryTier::ControlFlow
                    || evidence.call_site.is_some()
                    || evidence.callback_site.is_some()
                    || bridges.contains_key(&id)
                    || batch.bridges.contains_key(&id)
                    || batch.skipped.get(&id).copied()
                        != Some("cannot establish entry stack pointer at return")
                {
                    return None;
                }
                let &(owner, depth) = incoming.get(&id)?;
                Some((id, owner, depth))
            });
            let candidates: Vec<_> = candidates.collect();
            let continuation = |&(id, owner, depth): &(u32, u32, u32)| {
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
                let f = lift::lift(id, &d.code, &mut cx).ok()?;
                ir::checked_inputs(&f, STACK).ok()?;
                Some((id, owner, depth, f, cx.indirect_sites))
            };
            let parts = workers::chunks(&candidates, threads, |chunk| {
                chunk.iter().filter_map(continuation).collect::<Vec<_>>()
            });
            for (id, owner, depth, f, indirect_sites) in parts.into_iter().flatten() {
                sites.remove(&id);
                for pc in indirect_sites.into_keys() {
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
            let candidates = if initial {
                d.evidence.keys().copied().collect()
            } else {
                let mut candidates = std::mem::take(&mut deferred);
                candidates.extend(&roots);
                candidates
            };
            for id in candidates {
                let called = d
                    .evidence
                    .get(&id)
                    .map_or(!d.entries.contains(&id), |e| e.call_site.is_some());
                if !batch.skipped.contains_key(&id) {
                    continue;
                }
                if !matches!(
                    last.get(&id).or(batch.skipped.get(&id)),
                    Some(
                        &("cannot establish entry stack pointer at return"
                            | "unknown condition flags")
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
                    cx.private_entry = !d.entries.contains(&id);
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
                    starts.record(std::mem::take(&mut cx.private_code));
                    let pc = cx.pc;
                    match result {
                        // A called function that does not balance more likely has a
                        // wrong indirect contract than a deliberate stack effect.
                        Ok(_) if called && !cx.indirect_sites.is_empty() => {}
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
                            if let Some(target) = cx.missing {
                                if !entries.contains(&target)
                                    && !batch.skipped.contains_key(&target)
                                {
                                    match starts.admit(id, pc, target) {
                                        Ok(()) => {
                                            entries.insert(target);
                                            new_roots.insert(target);
                                        }
                                        Err(why) => {
                                            batch.skipped.insert(target, why);
                                        }
                                    }
                                }
                                if new_roots.contains(&target) {
                                    deferred.insert(id);
                                    break;
                                }
                                if !entries.contains(&target) {
                                    batch.skipped.insert(id, "missing call target");
                                    batch.blocked_by.insert(
                                        id,
                                        super::BlockedCall {
                                            target,
                                            root: target,
                                            depth: 1,
                                        },
                                    );
                                    break;
                                }
                            }
                            let target = cx.missing.or(cx.missing_lanes);
                            if profile.analysis.bridge_calls
                                && let Some(target) = target
                                && let Some(n) = return_cleanup(d, target, profile, image, slots)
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
                                recover::Step::Host { pc, target }
                                    if profile.analysis.bridge_calls =>
                                {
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

        if new_roots.is_empty() {
            break;
        }
        // The ordinary ABI pass runs only for the newly reached definitions.
        // Leave the completed bodies and all their contracts in place.
        roots = std::mem::take(&mut new_roots);
        initial = false;
    }

    // Every entry exposes EAX. A caller may also consume a changed register,
    // including via another call's inputs. Grow demands until none are new.
    let mut entry_outputs = PRIMARY;
    entry_outputs[2] = profile.target.result == ResultRegisters::EaxEdx;
    if matches!(purpose, Purpose::Verify(_)) {
        // Keep nonvolatile outputs so frame recovery can prove saves and
        // restores, including those performed by a linked helper.
        entry_outputs[3..].fill(true);
    }
    let mut needed: BTreeMap<_, _> = order.iter().map(|&id| (id, entry_outputs)).collect();
    needed.extend(&explicit_outputs);
    if let Some(clean) = &batch.clean && profile.target.result != ResultRegisters::EaxEdx {
        for &id in batch.address_taken.difference(&clean.declared) {
            if abis.get(&id).is_some_and(|abi| !abi.diverges && abi.changed[2])
                && let (Some(f), Some(outputs)) = (batch.functions.get(&id), needed.get_mut(&id))
                && super::clean::writes_integer_pair(f)
            {
                batch.unproven_integer_pairs.insert(id);
                outputs[2] = true;
            }
        }
    }
    if profile.analysis.bridge_calls || batch.clean.is_some() {
        // An opaque caller can observe every register the function changes.
        batch.outside = outside(d, &batch, slots, Some(image));
        for (&id, outputs) in &mut needed {
            let declared = batch
                .clean
                .as_ref()
                .is_some_and(|c| c.declared.contains(&id));
            let outside = batch.outside.contains(&id);
            let address_taken = batch.address_taken.contains(&id);
            if !declared
                && (outside || address_taken)
                && let Some(abi) = abis.get(&id)
            {
                for (index, (output, changed)) in outputs.iter_mut().zip(abi.changed).enumerate() {
                    if outside || !matches!(index, 1 | 2) {
                        *output |= changed;
                    }
                }
            }
        }
    }
    if let Some(clean) = &batch.clean {
        for id in &clean.wide {
            if let Some(outputs) = needed.get_mut(id) {
                outputs[2] = true;
            }
        }
    }
    let mut result_bodies = ResultBodies::default();
    let mut links = linker(profile, &batch.host_reasons, &batch.stack_results);
    let groups = links.result_groups(&batch.functions);
    let (positions, callers) = result_callers(&groups, &batch.functions);
    let layout = |id| (!explicit_outputs.contains_key(&id)).then_some(STACK);
    if threads > 1 {
        let ids: Vec<_> = batch.functions.keys().copied().collect();
        for bodies in workers::chunks(&ids, threads, |chunk| {
            let mut bodies = ResultBodies::default();
            for &id in chunk {
                bodies.prepare(id, &batch.functions[&id], layout(id));
            }
            bodies
        }) {
            result_bodies.extend(bodies);
        }
    }
    // Keep callee-first rounds. Within a round a changed signature reaches
    // its callers immediately, while a demand sent back waits for the next round.
    let mut work: BTreeSet<_> = (0..groups.len()).map(|i| (0, i)).collect();
    while let Some((round, i)) = work.pop_first() {
        let mut demands = Vec::new();
        let (changed, errors) = links.track_result_group(
            &groups[i],
            &batch.functions,
            &mut result_bodies,
            layout,
            |id| needed[&id].as_slice(),
            batch.clean.is_some(),
            |_, callee, index| {
                if index < lift::RESULTS.len() {
                    demands.push((callee, index));
                }
            },
        );
        if let Some((id, error)) = errors.into_iter().next() {
            return Err(format!("call analysis at {id:#x}: {error}"));
        }
        for (callee, index) in demands {
            let slot = &mut needed.get_mut(&callee).unwrap()[index];
            if !*slot {
                *slot = true;
                let j = positions[&callee];
                work.insert((round + usize::from(j <= i), j));
            }
        }
        if changed {
            work.extend(callers[i].iter().map(|&j| (round, j)));
        }
    }
    drop(result_bodies);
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
    for targets in recursive.values_mut() {
        for (id, abi) in targets {
            if let Some(callee) = abis.get(id) {
                abi.outputs = callee.outputs;
            }
        }
    }
    // Both the ABI table and the output demands are fixed. Each relift owns
    // its context and budget, and the image cache memoizes only fixed proofs.
    let entries: Vec<_> = std::mem::take(&mut batch.functions).into_keys().collect();
    let frame_blocks = &batch.frame_blocks;
    // Test replay records mismatches and queues comparisons in entry order.
    #[cfg(test)]
    let check_replay = replay::TALLY.lock().unwrap().is_some();
    #[cfg(test)]
    let threads = if check_replay { 1 } else { threads };
    let compact = |id: &u32| {
        let context = |mark| {
            let mut cx = Context::new(
                &abis,
                needed[id],
                settings(host_frames.contains(id), expanded.contains(id)),
            );
            cx.private_entry = !d.entries.contains(id);
            cx.recursive = recursive.get(id);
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
            if !frame_blocks.contains_key(id) {
                cx.states = settled.get(id);
                cx.settled = true;
            }
            cx.frame_bytes = frame_blocks.get(id).map_or(0, |&(_, depth)| depth);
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
        let mut f = lift::lift(*id, &d.code, &mut cx)
            .map_err(|e| format!("compact lift at {id:#x}: {e}"))?;
        let named = lift::RESULTS.into_iter().zip(cx.abi.changed);
        let body = results::Body {
            changed: (named.filter(|(_, changed)| *changed))
                .map(|(reg, _)| lift::INPUTS[reg])
                .collect(),
            cleanup: cx.abi.cleanup(),
        };
        let instructions = if profile.analysis.access_sites
            && let Ok(marked) = lift::lift(*id, &d.code, &mut context(true))
        {
            Some(super::regions::instructions(&marked.body))
        } else {
            None
        };
        #[cfg(test)]
        if check_replay && (!blocks.contains(id) || split.contains(id)) {
            // Give the block form the same contracts, then compare the two.
            let mut other = Context::new(&abis, needed[id], profile);
            other.private_entry = cx.private_entry;
            other.recursive = cx.recursive;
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
        if guarded.contains(id) && !guard_frame(&mut f, &abis) {
            return Err(format!("lost stack check at {id:#x}"));
        }
        let report_abi = matches!(purpose, Purpose::Verify(entries) if entries.contains(id));
        let result = report_abi.then(|| {
            let mut locations = vec![if cx.abi.diverges { "no return" } else { "eax" }];
            if cx.abi.fp_contract.1 != 0 {
                locations.push("st0");
            }
            if cx.abi.xmm0_result {
                locations.push("xmm0");
            }
            ExternalResults {
                locations: locations.join("+"),
                writes_edx: cx.abi.changed[2],
                clobbers: ["ebx", "ebp", "esi", "edi"].into_iter()
                    .zip(&cx.abi.changed[3..])
                    .filter_map(|(name, changed)| (*changed).then_some(name))
                    .collect(),
            }
        });
        Ok((*id, f, body, instructions, cx.indirect_sites, result))
    };
    let parts = workers::chunks(&entries, threads, |chunk| {
        chunk.iter().map(compact).collect::<Result<Vec<_>, _>>()
    });
    let mut bodies = BTreeMap::new();
    for part in parts {
        for (id, f, body, instructions, indirect_sites, result) in part? {
            batch.functions.insert(id, f);
            bodies.insert(id, body);
            batch.abi_results.extend(result.map(|result| (id, result)));
            if let Some(instructions) = instructions {
                batch.instructions.insert(id, instructions);
            }
            batch.indirect_sites.extend(
                indirect_sites
                    .into_iter()
                    .map(|(site, cleanup)| ((id, site), cleanup)),
            );
        }
    }
    #[cfg(test)]
    replay::settle(&batch.functions, &batch.extra_registers, &|at| {
        image_byte(image, at)
    });
    if batch.abi_results.values().any(|result| !result.clobbers.is_empty()) {
        let same = restored(&batch);
        for (id, result) in &mut batch.abi_results {
            if let Some(registers) = same.get(id) {
                result.clobbers.retain(|name| !registers.contains(name));
            }
        }
    }
    batch.bridges.extend(bridges);
    if let Some(clean) = &batch.clean {
        batch.unproven_lanes = recovery.unproven_results(clean);
    }
    let none = BTreeSet::new();
    let mut result_bodies = ResultBodies::default();
    if !profile.analysis.bridge_calls {
        if batch.clean.is_none() {
            batch.outside = outside(d, &batch, slots, None);
        }
        if profile.analysis.recover_frames {
            recover_frames(&mut batch, profile, false, &mut result_bodies)?;
        } else if profile.analysis.drop_results {
            drop_results(
                &mut batch,
                profile,
                &none,
                false,
                &BTreeMap::new(),
                &mut result_bodies,
            )?;
        }
        return Ok(Some(batch));
    }
    let mut same = restored(&batch);
    if profile.analysis.recover_frames {
        recover_frames(&mut batch, profile, false, &mut result_bodies)?;
    }
    // Without either option only the proven registers go.
    let trim = profile.analysis.drop_results || profile.analysis.recover_frames;
    let every = batch.functions.keys().copied().collect();
    let pinned = if trim { &none } else { &every };
    // A register that comes back unchanged is no result, whoever calls.
    same.retain(|id, _| batch.outside.contains(id) || batch.address_taken.contains(id));
    drop_results(&mut batch, profile, pinned, false, &same, &mut result_bodies)?;
    batch.results = results::report(d, image, &batch, &bodies, &same);
    batch.lanes = vectors::report(&batch, &vectors::written(d, image, &batch));
    Ok(Some(batch))
}

/// Take private slots out of guest memory, then drop the registers that no
/// caller needs back. Clean also drops unused x87 results.
pub(super) fn recover_frames(
    batch: &mut Batch,
    profile: &Profile,
    clean: bool,
    result_bodies: &mut ResultBodies,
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
        &batch.extents,
        &mut kept,
        |id, previous, next| result_bodies.replacing(id, previous, next),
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
    drop_results(batch, profile, &BTreeSet::new(), clean, &BTreeMap::new(), result_bodies)
}

/// Extra registers that always equal their input at the return, by the rules
/// for private stack slots in [super::frames].
fn restored(batch: &Batch) -> Restored {
    let mut fixed = batch.stack_results.clone();
    fixed.extend(batch.frame_blocks.keys());
    let mut functions = batch.functions.clone();
    super::frames::run(
        &mut functions,
        &fixed,
        &batch.stack_results,
        &batch.extra_registers,
        &batch.extents,
        &mut BTreeMap::new(),
        |_, _, _| {},
    );
    let mut out = Restored::new();
    for (id, names) in &batch.extra_registers {
        if fixed.contains(id) {
            continue;
        }
        let same = super::frames::unchanged_results(&functions[id].body);
        let input = |name: &str| lift::INPUTS.iter().position(|n| *n == name);
        let same: BTreeSet<_> = (names.iter().zip(same.iter().skip(1)))
            .filter(|&(name, slot)| slot.is_some() && input(name) == *slot)
            .map(|(name, _)| *name)
            .collect();
        if !same.is_empty() {
            out.insert(*id, same);
        }
    }
    out
}

type Restored = BTreeMap<u32, BTreeSet<&'static str>>;

/// Record readers from the whole image before clean selects its output group.
pub(super) fn clean_results(batch: &mut Batch, profile: &Profile) -> Result<(), String> {
    drop_results(
        batch,
        profile,
        &BTreeSet::new(),
        true,
        &BTreeMap::new(),
        &mut ResultBodies::default(),
    )
}

/// Functions with a caller whose register reads are unknown.
fn outside(d: &Discovery, batch: &Batch, slots: &Slots, image: Option<&Image<'_>>) -> BTreeSet<u32> {
    use iced_x86::FlowControl;
    let mut out: BTreeSet<u32> = (batch.host_reasons.keys())
        .map(|&(_, target)| target)
        .collect();
    if let Some(image) = image {
        out.extend(results::called_from_unknown_code(d, image, batch));
        if let Some(clean) = &batch.clean {
            out.extend(&image.original_seeds);
            let taken = image.pointer_slots(d, batch.functions.keys().copied());
            let callers = results::callers(batch);
            // Count inlined calls as well, but only on decoded paths from
            // accepted functions. Competing instruction decodes are not roots.
            let reached =
                super::regions::reach(image, &d.code, batch.functions.keys().copied().collect());
            let direct: BTreeSet<_> = reached
                .iter()
                .filter_map(|pc| {
                    let i = &d.code[pc];
                    let target = i.near_branch32();
                    (i.is_call_near() && target != i.next_ip32()).then_some(target)
                })
                .collect();
            // Known pointer slots keep the clean call conventions used for
            // callbacks and virtual methods. Other callerless entries are open.
            out.extend(batch.functions.keys().copied().filter(|id| {
                !direct.contains(id)
                    && !callers.contains_key(id)
                    && !taken.contains(id)
                    && !clean.table_targets.contains(id)
            }));
            // A tail jump can forward the register file without an IR call.
            out.extend(reached.iter().filter_map(|pc| {
                let i = &d.code[pc];
                let target = i.near_branch32();
                (lift::direct_branch(i) && batch.functions.contains_key(&target))
                .then_some(target)
            }));
        } else {
            out.extend(image.mentioned(batch.functions.keys().copied()));
        }
    }
    // No code starts inside an instruction, so nothing is called from there.
    let refused = batch.skipped.iter().filter(|&(_, &why)| why != INTERIOR);
    let mut work: Vec<u32> = refused.map(|(&id, _)| id).collect();
    if batch.clean.is_some() {
        // Platform entries have no guest lift in this run. Their original
        // bodies may still call a function whose results we are deciding.
        work.extend(slots.values().filter_map(|sig| sig.entry));
    }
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

/// Give a function that is reported as failed a body that says nothing, but
/// returns as many words, so that its callers still link.
fn blank(batch: &mut Batch, id: u32, result_bodies: &mut ResultBodies) {
    use crate::ir::{Block, Exit, Value};
    let Some(f) = batch.functions.get_mut(&id) else {
        return;
    };
    let more = batch.extra_registers.get(&id).map_or(0, Vec::len);
    let mut body = Block::returning(0u32.into());
    if more != 0 {
        body.exit = Exit::ReturnMany {
            values: vec![Value::from(0u32); 1 + more],
            pointer: None,
        };
    }
    if f.body != body {
        result_bodies.invalidate(id);
        f.body = body;
    }
}

fn result_callers(
    groups: &[ir::ResultGroup],
    functions: &BTreeMap<u32, Function>,
) -> (BTreeMap<u32, usize>, Vec<BTreeSet<usize>>) {
    let positions: BTreeMap<_, _> = groups
        .iter()
        .enumerate()
        .flat_map(|(i, group)| group.members.iter().map(move |&id| (id, i)))
        .collect();
    let mut callers = vec![BTreeSet::new(); groups.len()];
    for (&id, f) in functions {
        let i = positions[&id];
        for callee in super::regions::targets(&f.body) {
            if let Some(&j) = positions.get(&callee)
                && j < i
            {
                callers[j].insert(i);
            }
        }
    }
    (positions, callers)
}

/// Drop registers that no caller needs back. The `pinned` functions and those
/// reached from outside keep every result, except those listed as `restored`.
pub(super) fn drop_results(
    batch: &mut Batch,
    profile: &Profile,
    pinned: &BTreeSet<u32>,
    clean: bool,
    restored: &Restored,
    result_bodies: &mut ResultBodies,
) -> Result<(), String> {
    let failed: Vec<_> = batch.failed.keys().copied().collect();
    for id in failed {
        if clean && let Some(f) = batch.functions.get(&id) {
            batch.outside.extend(super::regions::targets(&f.body));
        }
        blank(batch, id, result_bodies);
    }
    // These run inside another function's frame.
    let mut fixed = batch.stack_results.clone();
    fixed.extend(batch.frame_blocks.keys());
    let mut keep = BTreeMap::new();
    for (&id, f) in &batch.functions {
        let names = batch
            .extra_registers
            .get(&id)
            .map_or(&[][..], Vec::as_slice);
        let contract = batch.clean.as_ref();
        let declared = contract.is_some_and(|c| c.declared.contains(&id));
        let wide = profile.target.result == ResultRegisters::EaxEdx
            || contract.is_some_and(|c| c.wide.contains(&id));
        let trim_x87 = clean && (declared || contract.is_some_and(|c| c.trim_x87));
        let plain = |name: &str| {
            (trim_x87 && matches!(name, "st0" | "st1")
                || lift::INPUTS.contains(&name)
                || XMM_LANES.contains(&name))
                && !(wide && name == "edx")
        };
        let same = restored.get(&id);
        let same = |name: &str| same.is_some_and(|r| r.contains(name));
        let outside = !declared && batch.outside.contains(&id);
        let address_taken = !declared && batch.address_taken.contains(&id);
        let odd = fixed.contains(&id) || super::frames::results(&f.body) != Some(names.len() + 1);
        let mut flags = vec![true];
        let float = if names.contains(&"st0") {
            "st0"
        } else {
            "xmm0_0"
        };
        let keeps = |name: &'static str| {
            // A linked reader can still need a lane, including one in a
            // different export tree. Only remove the speculative demand.
            let speculative = !(contract.is_some_and(|c| c.word_abi.contains(&id))
                && XMM_LANES.contains(&name));
            pinned.contains(&id)
                || !plain(name)
                || speculative && (outside || address_taken && !matches!(name, "ecx" | "edx"))
                || name == "edx" && batch.unproven_integer_pairs.contains(&id)
                || name == float && contract.is_some_and(|c| c.floats.contains(&id))
                || batch.external_readers.contains_key(&(id, name))
        };
        flags.extend(names.iter().map(|&name| odd || keeps(name) && !same(name)));
        keep.insert(id, flags);
    }
    let mut links = linker(profile, &batch.host_reasons, &batch.stack_results);
    let groups = links.result_groups(&batch.functions);
    let (positions, callers) = result_callers(&groups, &batch.functions);
    // Visit only groups whose output demands or callee signatures changed.
    // The members of a cycle settle together before other callers see them.
    let mut work: BTreeSet<_> = (0..groups.len()).map(|i| (0, i)).collect();
    let mut readers = vec![BTreeSet::new(); groups.len()];
    while let Some(&(round, _)) = work.first() {
        let mut errors = Vec::new();
        while let Some(&(next, i)) = work.first() {
            if next != round {
                break;
            }
            work.pop_first();
            let mut demands = Vec::new();
            let (changed, failed) = links.track_result_group(
                &groups[i],
                &batch.functions,
                result_bodies,
                |id| (!batch.stack_results.contains(&id)).then_some(STACK),
                |id| keep[&id].as_slice(),
                batch.clean.is_some(),
                |caller, callee, index| demands.push((caller, callee, index)),
            );
            if !batch.tolerant
                && let Some((id, error)) = failed.first()
            {
                return Err(format!("result analysis at {id:#x}: {error}"));
            }
            errors.extend(failed);
            readers[i].clear();
            for (caller, callee, index) in demands {
                if clean
                    && let Some(n) = index.checked_sub(1)
                    && let Some(&name) = batch
                        .extra_registers
                        .get(&callee)
                        .and_then(|names| names.get(n))
                    && !name.starts_with("out_")
                {
                    readers[i].insert((caller, callee, name));
                }
                if let Some(slot) = keep.get_mut(&callee).and_then(|f| f.get_mut(index))
                    && !*slot
                {
                    *slot = true;
                    work.insert((round + 1, positions[&callee]));
                }
            }
            if changed {
                work.extend(callers[i].iter().map(|&j| (round, j)));
            }
        }
        // Keep the first reason and replace every newly failed body from
        // this pass. A repeat failure leaves the existing refusal in place.
        for (id, error) in errors {
            if let std::collections::btree_map::Entry::Vacant(slot) = batch.failed.entry(id) {
                slot.insert(format!("result analysis at {id:#x}: {error}"));
                if clean {
                    for target in super::regions::targets(&batch.functions[&id].body) {
                        batch.outside.insert(target);
                        let declared = batch
                            .clean
                            .as_ref()
                            .is_some_and(|c| c.declared.contains(&target));
                        if !declared
                            && let Some(flags) = keep.get_mut(&target)
                            && flags.contains(&false)
                        {
                            flags.fill(true);
                            work.insert((round + 1, positions[&target]));
                        }
                    }
                }
                blank(batch, id, result_bodies);
                work.insert((round + 1, positions[&id]));
            }
        }
    }
    batch.result_readers.clear();
    for (caller, callee, name) in readers.into_iter().flatten() {
        batch
            .result_readers
            .entry((callee, name))
            .or_default()
            .insert(caller);
    }
    keep.retain(|_, flags| flags.contains(&false));
    for (&id, f) in &mut batch.functions {
        if super::frames::drop_results(f, id, &keep) {
            result_bodies.invalidate(id);
        }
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
    slots: &Slots,
) -> Option<u16> {
    match exits(d, target, profile, image, slots)? {
        Exits::Returns(bytes) => Some(bytes),
        Exits::Never => Some(0),
        Exits::Elsewhere => None,
    }
}

fn leaves_elsewhere(
    d: &Discovery,
    target: u32,
    profile: &Profile,
    image: &Image<'_>,
    slots: &Slots,
) -> bool {
    matches!(exits(d, target, profile, image, slots), Some(Exits::Elsewhere))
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

fn exits(d: &Discovery, target: u32, profile: &Profile, image: &Image<'_>, slots: &Slots) -> Option<Exits> {
    exits_walk(d, target, profile, image, slots, false, |_| true)
}

fn exits_walk(
    d: &Discovery,
    target: u32,
    profile: &Profile,
    image: &Image<'_>,
    slots: &Slots,
    require_closed: bool,
    mut visit: impl FnMut(&iced_x86::Instruction) -> bool,
) -> Option<Exits> {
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
        if let Some(sig) = entry_at(slots, pc) {
            let n = sig.cleanup() as u16;
            if *result.get_or_insert(n) != n {
                return None;
            }
            continue;
        }
        let decoded;
        let i = match d.code.get(&pc) {
            Some(i) => i,
            None => {
                decoded = switch::decode(image, pc)?;
                &decoded
            }
        };
        if !visit(i) {
            return None;
        }
        if let Some(table) = switch::table(image, i, &mut budget) {
            if !table
                .before_guard
                .iter()
                .chain([&table.guard])
                .chain(&table.setup)
                .chain([&table.jump])
                .all(&mut visit)
            {
                return None;
            }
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
        } else if let Some(cases) = bounds::proven(image, target, i, &mut budget) {
            work.extend(cases);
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
    if require_closed && elsewhere {
        return None;
    }
    Some(match result {
        Some(bytes) => Exits::Returns(bytes),
        None if elsewhere => Exits::Elsewhere,
        None if profile.analysis.partial_cleanup => Exits::Never,
        None => return None,
    })
}

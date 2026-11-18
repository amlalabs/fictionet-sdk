# engine-ssh handoff (2026-11-18, end of round 3)

Branch rebuild/engine-ssh, on main 46552cffa1 (main has not moved since). Round 3 work follows
crm/ideas/rust-engines-review-fable-20261118.md, "## SSH", in its order. The old branch of the
same name (2026-11-15, engines/src/ssh.rs) is kept as rebuild/engine-ssh-20261115.

## Done in round 3
- ed050f94f5, approved decision 5 (spec + engine): Config.channelLimit (RFC 4254 5.1: a peer
  CHANNEL_OPEN without room fails with reason 4, a local open waits) and Config.bufferLimit
  (RFC 4254 5.2, 6.6: `process` waits while the oldest packet is data for a channel holding
  bufferLimit segments). Re-proved: SshCapacity.process_resume, SshTransportCapacity
  step_transport_bound and admitted_prefix, the Output/Ready/Notice capacity step bounds,
  SshSatisfiable.Session process_plain_step and step37. Rust: Settings.channel_limit and
  buffer_limit, channel_room, buffer_full; two tests.
- 57edac863b, brief items 1 and 2:
  - StepRefines has both sides: `none -> s' = s ∧ ¬ ∃ t, EngineStep c a si t`. Helpers in
    SshRefines/Steps.lean: `taken`, `not_taken`, `refused` (application commands, through
    Transition.refused), `Rel.next`. The ten steps are re-proved with both sides:
    drainTransport, drainNotice, identify, invalidIdentification, transportError,
    transportLost, disconnect, rekey, transmitted, tick.
  - Rel = Wf + Agrees + Limits (trusted settings: each queue limit + 4 < Usize.max) +
    reach (`SshSpec.Capacity.Steps c (initial c) a`) + view. Reachability carries every
    SshSpec.Memory bound; SshRefines/Bounds.lean derives `Rel.fits` (output, notices) and
    `Rel.transportFits` from reachable_output_bound / reachable_notice_bound /
    reachable_transport_length. Fits, KexFits.transport and NamesFit are no longer
    hypotheses.
  - Laws.asRef is total (every byte value reads as a slice), which is the "buffer lengths fit
    in memory" law (`bytes_fit`).
  - Named hypotheses left, all on trusted or counted inputs and met by the witness runs:
    TickFits (clock), ReportFits (adapter's byte report), DrawFits (randomIndex + 1 < 2^64;
    the spec counts draws without bound, one per exchange), and Limits on new_starts /
    new_builds (trusted settings).
  - Run's stub world: as_ref total, the model reads at most Usize.max bytes. run_example and
    tick_example print only propext, Classical.choice, Quot.sound.
- Checks at 57edac863b: cargo test (20 pass), clippy -D warnings (--no-deps), fmt, cargo xtask
  aeneas --check, lake build --wfail of the whole package, and the gate (record
  engine-ssh-target/verify-runs/1795003721568498141.json, path this worktree).

## Next, in the brief's order
"Rust and relation first" (header rule 5: layout changes before any new proof):
1. (item 4) Channels in a preallocated slab indexed by id plus a small order array, viewed
   through it (cross-engine finding 4). Today `channels`/`openings` are `Ordered` with
   remove-by-shifting (ring.rs) and every lookup is a linear scan (engine.rs:1071-1110,
   connection.rs). The view's `channels` list order must stay the spec's (putChannel keeps
   position, eraseKey removes the first match); Wf needs a unique-local-id invariant.
   `allocate` (connection.rs:80) is quadratic on a peer-driven path; with a slab, a free list
   or a scan of the slab is linear.
2. (item 4) Fixed rings: Ring::push / push_front / Ordered::push grow the Vec when full
   (ring.rs:55-75, 99-115, 172-180). Most rings are sized to the spec's reachable bound
   (Start.lean: output limit+2, notices limit+2, transport limit+3, ready, inbox,
   channel buffered = bufferLimit), so with Rel.reach they never grow; make push refuse at
   capacity and prove success from Bounds (cross-engine finding 8: no hidden `let _ =`
   obligation). Lists the spec does not bound (local/remote forwards, created with 0 slots;
   global_in / global_out sized global_limit; per-channel requests) need a spec limit first;
   list each and raise it.
3. (item 4) Boxes: Msg::Kexinit, UserauthRequest, GlobalRequest, ChannelOpen, ChannelRequest,
   Notice variants and Input::{OpenLocal, GlobalRequest, ChannelRequest, ProgramExit} are
   boxed (types.rs, engine.rs, step.rs). Unboxing grows every Msg slot to the largest variant;
   measure slot sizes (size_of) before choosing.
4. (item 5) Byte handle: `Bytes: Clone + AsRef<[u8]>` (world.rs:16). Settle one owned-range
   handle with the other engines (cross-engine finding 6); not decided here.
5. (item 6) Process and the flushes drain until room runs out. This changes the theorem
   shape (one call = several spec steps); decide the statement first (a list of transitions,
   or a Run segment).
Then:
6. Simple sends: banner (needs success_waiting_loop, see round 2 notes below), sendGeneric,
   preamble (preamble_ok vs String.fromUTF8? / no CR LF / not "SSH-"), peerIdentification
   (is_version_2 like is_none_spec). Each with its refusal side.
7. Flushes: one sent_effects lemma per case, splitData, outputFailure,
   transportOutputFailure. See the spec gap below first: flushService cannot get its refusal
   side as the spec stands.
8. Receive (sequence mod 2^32, skip of a wrong guess, DISCONNECT/IGNORE/DEBUG, receive_kexinit
   vs Ssh.chooseFirst with reasons 2 and 3, receive_dh with e, f in [1, p-1], receive_newkeys).
9. Process (service request, authenticate, connection_message) with Ordered/slab lemmas and
   the unique-local-id invariant; then the fifteen application commands with refusal runs.
10. Closing shape: step_refines over every Input; Spec.ofTransitions; Refines, Starts, Holds,
    Room, Wake (core Stack.lean).
11. Adapter over protocols/ssh with Laws proved for the real codec; witness runs in that world
    (the list in the brief); benchmarks through it.

## Spec gaps found this round (not changed; not among the approved decisions)
- `EngineStep.splitData` has no premise that the whole data message does not fit
  (SshEngineSpec.lean, splitData; its own doc says "if the new framing cannot carry that whole
  data packet", RFC 4254 5.2), and it allows any cut n. The Rust splits only when the head
  does not fit, and only at length/2 (step.rs split_data). So when the head fits but output
  room is full, the engine returns None while the spec has splitData enabled, and when length/2
  does not fit but a smaller cut would, likewise. Either add `fits whole = false` and fix the
  cut (for example the largest prefix that fits) in the spec, or make the Rust search for a
  cut. Needed before flushService's refusal side can be proved.
- DNS decision 6 (draw slot) does not concern this engine.

## Rounds 1-2 notes still relevant
- banner: needs success_waiting_loop (induction on len - k, Ring.get_spec, 33-way match on
  the item; spec side userauthSuccess ∉ ready via msg x = .userauthSuccess iff x is
  UserauthSuccess). ready_room_spec, is_userauth_spec, sendable_spec, push_spec are proved.
- The payload adapter (protocols/ssh codec -> Input) is not written; the engine takes decoded
  messages, as SshSpec's Input does. Run's world is a stub computing the spec's functions.
- Benchmark: engines/ssh/benches/engine.rs and ../engine-ssh-scratch/measure.sh exist; rerun
  after the next Rust change (or move to divan once rebuild/benches is in main).

## Rules followed
Lean under systemd-run --slice=fictionet-lean.slice MemoryMax=20G; cargo MemoryMax=12G;
CARGO_TARGET_DIR=engine-ssh-target. Scripts in ../engine-ssh-scratch: lakeb.sh (one target),
lakeall.sh (whole package), gate.sh (main's gate), rustchecks.sh, measure.sh.

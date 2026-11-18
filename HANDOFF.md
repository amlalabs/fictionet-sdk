# engine-ssh handoff (2026-11-18, end of round 6)

Branch rebuild/engine-ssh, merged with main 3b1fbe3413 (c06828fbb9). Work follows
crm/ideas/rust-engines-review-fable-20261118.md, "## SSH", in its order. The old branch of the
same name (2026-11-15) is kept as rebuild/engine-ssh-20261115.

## Done in round 6
- e9e8bbf7a7, the three Astra findings (reviews-62b/findings/rebuild-engine-ssh.md). Verdicts:
  - SSH-1, confirmed and fixed. The application answers requests by position, so evicting the
    oldest shown request let an answer apply to one it never saw. Spec: `requestFull` and a
    `requests` premise on `EngineStep.process` (RFC 4254 4, 5.4): processing waits while the
    oldest packet is a request whose queue is full. The eviction branches of `queueGlobal` and
    `queueChannelRequest` are no longer reached by a step. Rust `request_full` mirrors it; tests
    for a full channel queue and a full global queue.
  - SSH-2, confirmed and fixed. `on_process` refused while a full buffer made `process` wait, even
    when the head data was past the window and `excessError` was enabled. The Rust now takes that
    disconnect. Witness `full_over_window` (SshSatisfiable/Limits.lean) next to `full_waits`.
  - SSH-3, confirmed and fixed. `Ssh::new` could panic in `Vec::with_capacity`. Every limit is at
    most `LIMIT_MAX` (2^20), checked by `Settings::addressable`; `Limits` states the same bound and
    `addressable_iff` proves they agree.
  - Re-proved for the new premise: process_resume, admitted_prefix, full_releases (new lemma
    requestFull_of_bufferFull), the capacity step lemmas, the session witness steps.
- channelLimit reconciliation with check5: already one definition since the round-5 merge
  (612e593040): check5's `Config.channelLimit` field, doc and `receiveOpen` branch, plus this
  branch's `0 < channelLimit` in `Valid`. Both theorem families are kept
  (`reachable_channel_bound` from check5, `reachable_channels` from the Inv here); they state the
  same bound.
- 1dbd8a8525, storage reuse: a retired channel's rings go to `Ssh::spare` (size channel_limit) and
  the next channel takes them, so a channel open allocates nothing once warm. Wf carries the pool
  (`spare`, `spareSlots`, `spares`: every spare is empty with setup sizes, `SpareReady`).
- Boxes: measured, kept. Unboxing ChanReq/ChanType/GlobalReq grew Msg 80 -> 112 bytes and cost
  840 -> 942 instructions per received data message, 678 -> 809 per sent one. Peer control
  messages are bounded by requestFull, channelLimit and globalLimit. The bench prints the boxed
  parts' sizes (ChanReq 104, ChanType 80, GlobalReq 72, AuthRequest 232, KexInit 280).
- 0e9881e675, `Ssh::process_all`: `Input::Process` until it waits (each pass one spec step). The
  flushes cannot drain in the engine: `flushTransport` and `flushService` need
  `unaccounted = none`, so each packet waits for the adapter's `transmitted` report. That loop
  belongs in the adapter. Bench `flood-<n>` (16 messages, one process_all).
- 5a2e7e3093, 03d3efe977, new whole-step proofs (SshRefines/Sends.lean), both sides:
  sendGeneric_refines, peerIdentification_refines, banner_refines (with success_waiting_spec,
  a loop induction). Rust helpers for proof shape: `is_generic`, `is_success`, `success_at`,
  `in_userauth(&self)` (the last stops Aeneas threading the borrowed `service` field back
  through every branch of `on_banner`).
- Steps proved now (13 of 33 spec inputs): identify, peerIdentification, invalidIdentification,
  transportError, transportLost, disconnect, transmitted, rekey, tick, sendGeneric, banner,
  drainTransport, drainNotice.
- Measured (perf instructions:u, R = 20000): receive-1/1460 862, flood-1/1460 825,
  send-1/1460 679 instructions per message. Ssh is 984 bytes.
- Checks at the last commit: cargo test (27 pass), clippy -D warnings, fmt, cargo xtask aeneas
  --check, lake build --wfail of the whole package (no sorry), gate record naming this worktree
  engine-ssh-target/verify-runs/1795012651957623088.json at 03d3efe977.

## Next, in the brief's order
1. preamble: `preamble_ok` against `String.fromUTF8?` (Lean core's `validateUTF8`), no CR LF, not
   "SSH-". The DFA in `preamble_ok` follows RFC 3629's table; the proof needs it equal to core's
   validator, or a spec-side lemma that `fromUTF8?` accepts exactly RFC 3629 sequences.
2. Flushes: one sent_effects lemma per case (RFC 4253 7.3), splitData, outputFailure,
   transportOutputFailure. See the splitData spec gap below first.
3. Receive (sequence wrap mod 2^32, wrong-guess skip, DISCONNECT/IGNORE/DEBUG, receive_kexinit vs
   Ssh.chooseFirst, receive_dh bounds, receive_newkeys).
4. Process: service request, authenticate, connection_message, with Ordered and Slab lemmas
   (insert/remove specs come here) and the unique-local-id invariant. `process_all` is then an
   induction over process_refines. The open and retire proofs use `SpareReady` and need the
   count `spare.len + channels.len <= channel_limit` added to Wf (the pool push fits).
5. The remaining application commands, each with its refusal run.
6. Closing shape: step_refines over every Input; Spec.ofTransitions; Refines, Starts, Holds,
   Room, Wake. The core SM shape takes several spec transitions per machine step, so
   `process_all` fits there.
7. Adapter over protocols/ssh with Laws proved for the real codec, the flush/transmitted loop,
   witness runs in that world.

## Decisions and spec gaps for Fable (not changed here)
- Spec limits for a channel's requestsOut, localForwards, remoteForwards: the spec bounds none of
  them (application-driven growth). requests_out uses Ring::push_growing, the forwards Ordered.
  Not among the approved decisions (RFC 4254 4, 5.4, 7.1).
- `EngineStep.splitData` has no premise that the whole data message does not fit and allows any
  cut n (RFC 4254 5.2 applies it only when the new framing cannot carry the packet). The Rust
  splits only an unsendable head, at length/2. flushService's refusal side cannot be proved as
  the spec stands: add `fits whole = false` and a fixed cut, or make the Rust search.
- Byte handle (cross-engine finding 6): core has `Piece<B>`. The SSH engine's `Bytes: Clone`
  clones only on control paths (session id, names, requests shown and queued); data moves
  without a clone. Settle the shared handle with the other engines.
- Boxed control messages: kept on the measurements above. KexInit and AuthRequest stay boxed
  regardless (one per exchange; auth attempts bounded by max_failures).
- DNS decision 6 (draw slot) does not concern this engine.

## Named hypotheses left
TickFits (clock), ReportFits (adapter's byte report), DrawFits (one random draw per exchange;
the spec counts draws without bound). Limits is part of SettingsValid and a hypothesis of
new_builds only.

## Rules followed
Lean under systemd-run --slice=fictionet-lean.slice MemoryMax=20G; cargo MemoryMax=12G;
CARGO_TARGET_DIR=engine-ssh-target. Scripts in ../engine-ssh-scratch: lakeb.sh (one target),
lakeall.sh (whole package), gate.sh (main's gate), rustchecks.sh, measure.sh, translate.sh
(cargo xtask aeneas --force engine-ssh).

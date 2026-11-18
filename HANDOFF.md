# TCP engine lane: handoff (2026-11-18, round 6)

Branch rebuild/engine-tcp (worktree .fictionet-comp-work/engine-tcp).
Target dir: .fictionet-comp-work/engine-tcp-target.
Lean builds (round 6 on): engine-tcp-target/lakep.sh [module] (lake build
--wfail, 20G scope) and engine-tcp-target/leanp.sh <file> (lake env lean
on one file). Both source cand6j-env.sh from inside the worktree and use
the worktree's private Aeneas library with no manifest swap. The older
lake.sh/lean-one.sh (lane copy, manifest swap) are not needed any more.
xtask.sh and cargo.sh now cd into the worktree before sourcing the env:
sourced from another directory, the env picked another worktree's
private library and the gate refused at startup ("expected the pinned
Aeneas Lean library").
Bench: engines/tcp/benches/engine.rs is a divan bench on bench-support:
engine-tcp-target/divan-bench.sh <worktree> <target dir> runs it. It prints
item sizes, the shared instructions-per-call table (driver included) and a
second table of the engines' own instructions (counter only inside engine
calls). Workloads: segment, stream, small_writes (200 one-octet writes,
Nagle off), held_runs (61 segments, B holds 30 runs, then the gaps fill).
The old perf-stat script bench.sh is obsolete.
The brief is crm/ideas/lane-briefs-fable-20261118/tcp.md (Fable, 2026-11-18); the
header rules of crm/ideas/rust-engines-review-fable-20261118.md still apply.
`cargo clippy -p fictionet-engine-tcp -- -D warnings` lints fictionet-core too
(not ours); use `--no-deps`.

## Done

Round 2: the whole TcpSpec.step in Rust, function by function (src/rules.rs);
translates with no axioms; leaf lemmas in TcpEngineRefines/* (min/max/sub0,
congestion helpers, ack_action, serial arithmetic, lift_seq, the two queue
drains, the bitmap primitives).

Round 3:
1. Deadlock fixed (b363f12c31). The retransmission queue is a spec setting,
   Tcb.sentCapacity (RFC 9293 3.8.1, 3.10.7.4): mayDispatch and finReady need a
   free place, a zero-window probe sends its empty form without one,
   retransmitHead keeps its entry whole when it cannot split it. Input room
   no longer looks at the queue. Regression runs: four-entry queue, one-octet
   writes with Nagle off, and 5000 octets over a lossy link. Every spec
   theorem rebuilt unchanged. (Decision 4, first half.)
2. Rust first, done: window octets and bitmap and the SACK scoreboard are
   vectors allocated once in new (item 4); branch-free trailing_zeros as
   64 - leading_zeros(!x & (x - 1)), proved (item 6; u64::leading_zeros and
   wrapping_sub translate to definitions, so no popcount is needed); the
   queue counts its text entries (any_text O(1)) and find_start/probe_at try
   oldest then newest (part of item 2); size test (item 7): with the test
   parameters Tcp 60432, Segment 232, IpOutput 288, Fx 232 octets, and the
   engine's size no longer depends on RECV or SACK_WORDS.
3. Spec side (TcpEngineSpec/Window.lean, no translation imported):
   Tcb.WindowFits (ready + honoredWindow <= receiveCapacity), Tcb.HeldWf
   (held keys distinct, inside [RCV.NXT, RCV.NXT + honoredWindow)), edge
   (the honored right edge). Proved: receiveText keeps both and the edge;
   receiveWindow never shrinks RCV.WND and opens only into free buffer;
   deliver and the holdWindow recomputation keep both and move the edge
   right only.

4. Whole-step window invariant, spec side (c336a536c8): Tcb.Wf (queue
   bound, sequence space, window and held text inside the buffer, phase) is
   kept by all 29 Event constructors (stepCore_wf), step, enqueue, timer
   advances and every EngineStep; initial_wf; run_wf for every run. This
   was item 2 of the old list (addendum item 2, spec half).
5. Review findings TCP-1 and TCP-2 (GPT-6.2-Astra, against ee2162ef48):
   both re-confirmed against the code and fixed in c4a72d27be.
   - TCP-1 confirmed, fixed: timestamp records keyed by the end of the
     queue entry a transmission came from (spec TcpSpec.entryEnd, RFC 7323
     section 4, RFC 6298 section 3); Rust SentRing::find_holding; test
     an_unsplit_retransmission_keeps_its_timestamp fails before, passes
     after.
   - TCP-2 confirmed, fixed: valid() guards return before their arithmetic
     (mms_r = 19, send_capacity = u64::MAX, batch_reserve > IPQ), in
     invalid_settings_are_refused.
6. Rust first, items 2 rest and 3 (this commit's round):
   - Window keeps the count of held runs (`runs`): each operation that
     changes held bits recounts run starts only in the slots it can change
     (retain, drain, drop_from, clear_held). report_count reads it in O(1).
     run_start scans a word at a time. The lossy and SACK tests check the
     count against a full scan after every round (check_window).
   - Ranges: merge_newest is gone. Once every range slot is taken, writes
     are copied into one gather ring allocated at setup (send_capacity
     octets) after the ranges; segments cut from it are copied out. Writes
     go to the ring until it drains, so order is kept. The ring never
     refuses a write the spec takes (it retains at most unsent + flight).
     Test small_writes_past_the_range_slots_are_gathered; the lossy test
     wraps the ring.
   - Bench moved to divan (above). Instructions per call, engines only,
     before (c336a536c8) and after:
     held_runs 487101 -> 324821; small_writes 1540376 -> 1270843;
     segment 11912 -> 12062; stream 56665 -> 57401.
     Driver included: held_runs 522000 -> 358821; small_writes 1664436 ->
     1395021; segment 14046 -> 14195; stream 61968 -> 62712.
     Item bytes: engine 106688 (bench parameters, IPQ 128), segment 232,
     arrival 280, ip output 288, notice 80.

Round 4 (Fable's check of round 3, finding 1: the held-run counter had no
theorem). Window-level proofs over the translation, no spec imported:
7. Popcount.lean: `ones_spec`, send::ones returns the number of set bits
   of every word (each SWAR stage read as fields of fixed width, no
   carries).
8. Runs.lean: the bitmap view (bitOf, runStart, startsIn, heldRuns,
   heldBits); `RunsExact w` (w.runs = number of positions p of the
   window with bit p set and bit p - 1 clear, wrapping); `Shape w` (N =
   64 WORDS, vector sizes, held_count = held bits, ready slots clear,
   start + 2N < 2^64); `starts_loop_spec` (starts counts the run starts of
   [from, to), to - from <= N).
9. Drain.lean: `runs_local` (bits changed at [low, high) change run status
   only in [low, min (high + 1) (low + N))), `take_run_loop_spec`
   (returns normally; Taken: one run from the next position cleared and
   moved to ready), `drain_spec` (returns normally, keeps Shape and
   RunsExact).
10. WindowOps.lean: `new_spec` (establishes Shape and RunsExact; needs
   2N < 2^64), `clear_held_spec`, `reset_spec`, `next_spec`,
   `report_count_spec` (block count = min budget heldRuns with SACK on,
   else 0). The hand-built `two_runs` literal was replaced in round 6 by
   WindowWitness.retain_retain_drain (item 20).
11. DropFrom.lean: `clear_from_loop_spec` and `drop_from_spec` (returns
   normally for from <= start + N, clears [max from next, start + N),
   keeps Shape and RunsExact). Finished and in the build in round 6.

Shape.room is start + 2N < 2^64 because `affected(low, high)` computes
low + N with low up to start + N: a real overflow in the Rust for
positions within 2N of 2^64. R must bound receive positions (they are
spec + 2^32) so this holds; record it as a relation invariant.

Review findings (GPT-6.2-Astra, reviews-62b/findings/rebuild-engine-tcp.md):
TCP-1 and TCP-2 verdicts recorded in item 5 above (both confirmed and
fixed, c4a72d27be). The file now also carries "Performance notes for the
receive window" (from core's receive-buffer fix): not findings, to do
after correctness: retain copies per word with a per-bit loop and
`lowest` one bit at a time; drain and run_end step through
trailing_ones; run_at walks left; clear_held could be one fill(0);
trailing_zeros uses wrapping_sub (it translates to a definition here,
proved in Bits.lean, so no axiom).


Round 5 (brief crm/ideas/lane-briefs-fable-20261118/tcp.md,
corrections first). New file TcpEngineSpec/Machine.lean, spec only:
12. Correction 1. `full_queue_takes_ack` now exists. The brief's statement
   (result queue shorter than sentCapacity for every ACK covering an
   entry) is false in fast recovery: receiveAck then calls dispatch, which
   may take the freed place for new data (RFC 5681 section 3.2). Proved:
   - `full_queue_ack_frees`: ackAdvance sets SND.UNA to the ACK and leaves
     a free place;
   - `receiveAck_sndUna`: for SND.UNA < ACK <= SND.NXT, receiveAck's result
     has SND.UNA = ACK whatever the queue holds (the ACK is taken);
   - `full_queue_takes_ack`: the brief's statement plus SND.UNA = ACK,
     under t.congestion.fastRecovery = false;
   - an example: four entries, sentCapacity 4, an ACK covering the first.
13. Correction 4. `enqueue_noReopen`: no saved TIME-WAIT TCB before and
   reopenTimeWait = false give none after any event. Built on
   `step_timeWait_ns` (from TIME-WAIT without the reuse choice no event
   reaches SYN-RECEIVED) and per-function lemmas (`*_ns`, `*_state`).
14. Correction 3, part: `deferred_fits` (Fits bounds the deferred segments
   by ipCapacity). With valid()'s IPQ <= DEFER and output_room counting
   deferred_len, the Rust's drop at deferred_len = DEFER cannot happen.
   The other silent drops still need their count lemmas (below).
15. Step 1, `sent_push_fits` per function: `sendFin_push`,
   `dispatch_push` (text then FIN, each into a free place),
   `retransmitHead_push` (a split adds one entry only with a free place),
   `zeroWindowProbe_place` (a probe is added only with an empty queue).
   startSyn replaces the queue with its one entry (sentCapacity > 0 by
   Wf). These are the spec halves of the Rust `let _ = self.sent.push_*`
   calls; the Rust halves come with R (SentView).
16. Merged main (350cad1176), clean: main does not touch engines/tcp.
17. The ignored engines/tcp/verification/lake-manifest.json had been left
   pointing at the lane copy (engine-tcp-target/aeneas-lean) by an
   interrupted lake.sh, which made the gate fail at startup ("expected the
   pinned Aeneas Lean library"). engine-tcp-target/unswap-manifest.sh puts
   it back; engine-tcp-target/lean-one.sh checks one file with lake env
   lean and restores the manifest itself. Run lake.sh and lean-one.sh one
   at a time, never together (each swaps the manifest).
18. Checks at the end of round 5: cargo fmt, clippy -D warnings (--no-deps)
   and cargo test pass (Rust unchanged); `cargo xtask aeneas engine-tcp
   --check` up to date; `lake build --wfail` of the whole package passed
   before the push lemmas (item 15), and Machine.lean with them passes
   `lake env lean` with no warning (lean-one.sh). The gate did not
   complete: the first run failed on the stale manifest (item 17), the
   second was OOM-killed in the shared fictionet-lean.slice (journal:
   several oom-kill scopes 09:26 to 09:50), the third exited 137, and
   after that the user systemd manager stopped answering ("Failed to
   connect to user scope bus"), so no systemd-run scope could start. Run
   the gate first thing next round.

Round 6 (Fable's check of round 5, statement findings first; all over the
translation, every file in the build, no sorry or axiom):
19. Finding 1 (d86854e115). take_run_loop_spec and drain_spec now also
   conclude `t < fuel -> bit of (start + ready + t) is clear` in the window
   after the drain. A drain that takes nothing satisfies it only when the
   next position is free.
20. Finding 2 (2aa5c159a8, 4ff3303118, 116070f43d). Retain.lean:
   `retain_spec`: retain returns normally for [low, high) inside the window
   above the ready text with data covering it, keeps Shape and RunsExact,
   sets exactly the bits `NewPos` names (free, in [low, high), fewer than
   budget free positions of [low, q) before it) and writes exactly their
   octets from data[q - data_at]; every other bit and octet unchanged.
   Pieces: lowest_spec, copy_bits_loop_spec, choose_new, word_step,
   SetSoFar, set_bits_loop_spec, setSoFar_extend, affected_spec.
   WindowWitness.lean `retain_retain_drain` replaces the twoRuns literal:
   new (64 slots), retain [0, 2), retain [4, 6) (two runs, word 51), drain
   fuel 10 takes 2 and leaves one run (word 48), all through the theorems.
   DropFrom.lean's three failing steps are fixed and it is in the build.
21. Finding 3 (311de8297b). View/Window.lean defines the abstraction:
   readyList (Tcb.ready), nextPos (Tcb.rcvNext = start + ready - 2^32),
   heldList (Tcb.held in window order). `drain_refines`: readyList after =
   readyList ++ (TcpSpec.drain fuel rcvNext held).1, nextPos and heldList
   after = the spec's .2.1 and .2.2. `drop_from_refines`: ready and next
   unchanged, heldList after = held.filter (e.1 < finAt). Docstrings that
   named spec functions their statements did not mention are corrected
   (report_count_spec, retain_spec, drop_from).
22. Finding 4 (no step theorem; Outlets' parametric item meaning m): open,
   recorded under "What remains" for the step theorems. Each step theorem
   will be two-sided (accepted: EngineStep with the relation kept;
   refused: state unchanged and no enabled EngineStep for that input) and
   will fix m to the real meaning functions.
23. Finding 5 (Run.initial now requires previousTimeWait = none): kept as
   is. It drops only runs that start holding a saved TIME-WAIT TCB no
   earlier connection made. The optional widening (`forall old, ... ->
   old.Wf`) edits TcpEngineSpec.lean, which check 5 also edits; do it
   after the landing order, if at all.
24. Merged main (f1fed97a5f): core byte_stream and DNS changes, no
   conflict; the TCP translation is up to date.
25. Checks at the end of round 6 (on f1fed97a5f plus this handoff): cargo
   fmt --check, clippy -D warnings (--no-deps, all targets) and cargo test
   pass (Rust unchanged); `cargo xtask aeneas engine-tcp --check` up to
   date; `lake build --wfail` of the whole package passes (4995 jobs),
   with Retain, WindowWitness, DropFrom and View/Window in it. The gate
   did not complete either time. The first run (start of round) refused
   at startup because xtask.sh sourced the env from the wrong directory
   (fixed). The second, on f1fed97a5f, rebuilt core after the merge and
   ended "Lake did not complete its protocol" at 11:52, the minute the
   user journal shows an OOM kill of a build scope (record
   verify-runs/1795030387261047222.json). The findings README says local
   gates are OOM-killed in xtask's 16G scope and to gate on the Mac; this
   lane's brief forbids the Mac, so the coordinator needs to gate this tip.

Review findings (reviews-62b/findings/rebuild-engine-tcp.md):
- TCP-1, TCP-2: confirmed and fixed in round 3 (c4a72d27be), item 5.
- TCP-D1 (must-fix; reserves vs per-push maxima): confirmed as stated.
  Nothing proves that one input's IP outputs fit IP_RESERVE = 8 or its
  notices USER_RESERVE = 8, that the raw effect list fits FX = 24, or that
  the `let _ = ...push` calls in rules.rs never drop. A concrete case the
  bound must cover: below_event runs finish_batch_event and then the
  event on one room check (lib.rs below_event), so the reserve must cover
  finishBatch's output (batch_reserve) plus the event's. Open: step 1
  effects_bound and room_fits (decision 3 is now made, option A: the
  reserve rule is Engine.Room). Not checked: the true maxima.
- TCP-D2 (must-fix; clock and scheduling): confirmed. Tcp::time returns
  without advancing the clock when a deadline is due and output_room is
  false (lib.rs time), while TimerAdvance.blocked advances it; and the
  two SM entry points schedule differently (commands: time, settle, then
  inputs; IP: time, inputs, then settle). Open: step 6 builds the machine's
  own-work relation from these real guards (no unconditional Own.rest),
  in the Rust order, and states the blocked case against Engine.Room.
  The one-line Rust change (advance the clock in the blocked branch) is
  a candidate; decide it with the relation, not before.
- TCP-D3 (should-fix; ordering): confirmed as guidance. Round 6 added the
  receive byte views (View/Window.lean) and finished retain and drop_from,
  which Fable's check required. The constructor (Starts), the handshake
  trace, the SACK/entry-end representation and the send views wait on
  Rel.lean and the landing order.
- Byte-stream audit, "Timers: each tick services at most one timer and can
  skip a due one when output is full": rejected as stated. A blocked
  deadline is not consumed: TimerAdvance.blocked advances the clock and
  keeps the deadline armed, and timerWake asks for the next service, so the
  delayed ACK and TIME-WAIT deadlines are serviced once output drains
  (RFC 9293 3.8.6.3, 3.6 allow output backpressure). One related Rust/spec
  difference found while checking it: Tcp::time (src/lib.rs:666) returns
  without advancing the clock when a deadline is due and output has no
  room, while TimerAdvance.blocked advances it. Settle it in step 6 (the
  machine's Own relation, or the Rust advancing the clock), not by
  reordering the Rust to fit.
- Byte-stream audit, "Output capacity: nothing requires the capacity to
  hold one step's output": confirmed for the spec (Engine.ipCapacity and
  userCapacity have no lower bound; Run.initial does not constrain them),
  not for the Rust (valid() requires IPQ - batch_reserve >= IP_RESERVE and
  USERQ >= USER_RESERVE). Open: the fix is Engine.Room and TcpSpec.machine
  with Progress.blocked, which wait on owner decision 3 (below).
- Byte-stream audit, "Challenge ACKs may be dropped with no rate limit
  (RFC 5961 section 7)": rejected. The spec models the rate limit
  (`challenge`, TcpEngineSpec.lean:1308: challengeLimit per
  challengeInterval) and the Rust matches it (rules.rs:920). An arrival
  whose result does not fit is not taken, so no challenge ACK is dropped.

## Owner decisions (made 2026-11-18, crm/ideas/lane-decisions-20261118.md)

- Decision 3 (TCP room): option A. The Rust's reserve rule becomes the
  spec's Engine.Room, proved sound and free of deadlock. This unblocks
  Engine.Room, room_fits, TcpSpec.machine, Laws, Progress,
  machine_step_sound and the refusal side of every step theorem. Not
  started in round 6 (the Fable findings came first). Engine.Room and
  TcpSpec.machine go in TcpEngineSpec/Machine.lean, an engine-spec file
  (owner rule: the protocol spec stays as the RFC states it; cite RFC 9293
  3.8.6/3.10 resource-limit permission for the reserve rule).
- Decision 1 (machine limits as an explicit hypothesis on the run, fail
  closed past them, with the default config and witnesses meeting it):
  applies to the top theorem; Shape.room (start + 2N < 2^64) and the
  clock bound below 2^62 - 2^34 are this lane's limits.
- Decision 4 (receive with no copy): after the top theorem.
- Decision 12 (lints): new engine code within 70 lines and seven
  arguments now; strict lints after the top theorem.

## Waiting on the coordinator

The brief's landing order: this branch's spec commits (sentCapacity,
Window.lean, Invariant.lean, Machine.lean) land on main first; the check 5
lane (rebuild/check5, gated tip 1cae7ea8b3) merges main and resolves
TcpEngineSpec.lean; then this branch merges main, and only then is
Rel.lean written. After that, TcpEngineSpec.lean is frozen and new facts go
in new files under TcpEngineSpec/. As of round 6 (main eaa84bddbf) neither
side's TCP spec is on main.

## What remains, in the brief's order

Fable finding 4 (no step theorem) is the whole of steps 2 to 7 below; each
step theorem must be two-sided and fix the item meaning m.

Corrections:
1. Correction 3 / TCP-D1: `effects_bound` (step 1): ipCount and userCount
   of `step` per event, and the raw effect list before finishEffects at
   most 24 (FX); then compare with IP_RESERVE = 8 and USER_RESERVE = 8,
   counting finishBatch followed by an event on one room check (below_event)
   and an ACK that releases deferred work. A constant too small is a Rust
   bug: fix it and add the test. Use check 5's `Out` and `Side` once landed.
   Count lemmas still owed: push_fx past FX (rules.rs:208); the Rust side
   of `let _ = self.sent.push_back` (590, 1697, 1737, 1840) and push_front
   (1785, 1789) from item 15's spec lemmas through SentView; the ip/user
   pushes in queue_segment and finish_effects (2774, 2837-2846) via
   room_fits.
2. Correction 2 (decision 3, now made): Engine.Room and room_fits in
   Machine.lean.
3. Correction 5: write R against the merged spec (coordinator section).

Step 1, spec side (Machine.lean): effects_bound, Engine.Room, room_fits,
`heldBlocks_runs` (heldBlocks is the increasing list of maximal runs of the
held positions; with it, report_count_spec can be stated against the
length of TcpSpec.reportBlocks, finding 3's last part), TcpSpec.machine
(Spec.ofTransitions, or a hand-built Spec if the clock order cannot match;
TCP-D2), Laws, Progress.

Step 2: Rel.lean and the component views. View/Window.lean exists (round 6:
readyList, nextPos, heldList, drain_refines, drop_from_refines); Rel holds
`a.tcb.held ~ heldList s.window` up to order (Tcb.held's order is insertion
order; TcpSpec.drain and the filter are order-insensitive on distinct keys,
which Tcb.HeldWf gives), `a.tcb.ready = readyList`, `a.tcb.rcvNext =
nextPos`, and Shape, RunsExact. Still to write: View/Segment, View/Send,
View/Timers, View/Tcb, and retain's statement against TcpSpec.retainText
(the receive path). Record in Rel that receive positions keep Shape.room.
Step 3: Starts (Tcp::new against TcpSpec.initial; WindowOps.new_spec).
Step 4: the trunk (before_spec, finish_segment_spec, queue_segment_spec,
finish_effects_spec, finalize_spec) and command_event_spec, exercised with
passiveOpen.
Step 5: one handshake end to end and its witness run.
Step 6: the machine shell (room, wake, next_deadline, time, settle, the
step loops), with TCP-D2: the own-work relation from the real guards in the
Rust order for both entry points.
Step 7: the remaining cores, split across three forks (receive; send and
timers; ACK and commands) once steps 2 to 5 are committed.
Step 8: the witness runs (brief's list) and #print axioms on starts and
refines.

Do not spend time on (brief): more window bitmap lemmas beyond retain,
append, readable and skip; benchmarks; pass-through receive; sampled,
echoed and small-write tuning; TcpHeldEquivalence and
TcpEngineSerialEquivalence; liveness under fairness; host-level theorems.

The strict lints (reviews-62b README) apply once main contains
rebuild/lints; at round 6 it does not.

## Not changed (report only)

DNS decision 6 (the draw slot) is not ours.

## Proof technique notes
- `repeat` only works on the first goal; use `repeat'`. step* does not split an `if` that
  feeds a tuple bind; state that shape as its own @[step] lemma.
- `simp only [lift, bind_ok]` first removes `lift` binds. Name step results with
  `step as ⟨x, x_post⟩`.
- No bv_decide. Bit facts through Nat.testBit lemmas (testBit_two_pow_mul_add,
  testBit_two_pow_sub_one, testBit_two_pow_sub_succ, eq_of_testBit_eq).
- `(core.num.U64.leading_zeros y).val = BitVec.leadingZeros y.bv % 2^32` is
  `unfold; simp only [UScalar.val]; rfl`; `UScalar.size UScalarTy.U64 = 2^64` by scalar_tac.
- After unfolding a Tcb predicate over `{ t with .. }`, run `dsimp only at *` so
  omega sees t's fields, not projections of Tcb.mk.
- if_pos/if_neg are deprecated here (--wfail): use `simp only [h, ↓reduceIte]`.

## Known engine limits
- Timer polls run only with output room; otherwise the clock waits.
- The engine is about 60 KB by value with the test parameters (the queues:
  IPQ IpOutputs, DEFER Segments, SENT entries, FX effects). The window is no
  longer inline.
- The gather ring is send_capacity octets, allocated in new. Text cut from
  it is copied out per transmission (one copy in, one copy per send).
- Ranges::push's Err (gather ring full) is unreachable while the ranges
  retain at most unsent + flight <= send_capacity; prove it with R.

# TCP engine lane: handoff (2026-11-18, round 5)

Branch rebuild/engine-tcp (worktree .fictionet-comp-work/engine-tcp).
Target dir: .fictionet-comp-work/engine-tcp-target.
Lean builds: engine-tcp-target/lake.sh [module] (20G scope, --wfail).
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
   else 0), `two_runs` (a 64-slot window holding slots 1, 2, 5, 6:
   Shape, RunsExact, heldRuns = 2).
11. DropFrom.lean: `clear_from_loop_spec` and `drop_from_spec` (returns
   normally for from <= start + N, clears [max from next, start + N),
   keeps Shape and RunsExact). See the commit log for whether it landed.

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

   DropFrom.lean (item 11) did not build at the end of round 4. Round 5
   committed it outside the build (nothing imports it; three steps fail:
   the loop invariant arithmetic in clear_from_loop_spec at line ~100 and
   two closing steps of drop_from_spec). It is not on the brief's path
   (the brief stops window bitmap work beyond retain, append, readable and
   skip); finish it only when View/Window.lean needs drop_from.

Round 5 (this round; brief crm/ideas/lane-briefs-fable-20261118/tcp.md,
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

Review findings (reviews-62b/findings/rebuild-engine-tcp.md):
- TCP-1, TCP-2: confirmed and fixed in round 3 (c4a72d27be), item 5.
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

## Waiting on the owner

- Decision 3 (TCP room rule; lane-review-fable-20261118.md "Decisions for
  the owner"): Engine.Room, room_fits, TcpSpec.machine, Laws, Progress,
  machine_step_sound and the refusal side of every step theorem. Not
  started. Fable's pick is option A (the reserve rule in the spec).
- Decision 4 (receive with no copy): after the top theorem, per the brief.

## Waiting on the coordinator

The brief's landing order: this branch's spec commits (sentCapacity,
Window.lean, Invariant.lean, now Machine.lean) land on main first; the
check 5 lane (rebuild/check5, gated tip 1cae7ea8b3) merges main and
resolves TcpEngineSpec.lean; then this branch merges main, and only then is
Rel.lean written. After that, TcpEngineSpec.lean is frozen and new facts go
in new files under TcpEngineSpec/. As of round 5 neither side's TCP spec is
on main.

## What remains, in the brief's order

Corrections:
1. Correction 3, rest: the true per-event maxima (step 1 `effects_bound`):
   ipCount and userCount of `step` per event, and the raw effect list
   before finishEffects at most 24 (FX). Use check 5's `Out` and `Side`
   (step_side: at most 14 + D effects) once landed. Then compare with
   IP_RESERVE = 8 and USER_RESERVE = 8; a constant that is too small is a
   Rust bug (fix it and add the test). Count lemmas still owed for:
   push_fx past FX (rules.rs:208); the Rust side of `let _ =
   self.sent.push_back` (590, 1697, 1737, 1840) and push_front (1785,
   1789), from the spec lemmas of item 15 through SentView; and the
   ip/user pushes in queue_segment and finish_effects (2774, 2837-2846)
   via room_fits.
2. Correction 2 waits on decision 3.
3. Correction 5: write R against the merged spec (see the coordinator
   section).

Step 1, spec side (Machine.lean), not blocked: `effects_bound`,
`heldBlocks_runs` (heldBlocks is the increasing list of maximal runs of
the held positions). Blocked on decision 3: Engine.Room, room_fits,
TcpSpec.machine (Spec.ofTransitions, or a hand-built Spec if the clock
order cannot match; see the Tcp::time note above), Laws, Progress.

Step 2: Rel.lean and the component views (View/Segment, View/Window,
View/Send, View/Timers, View/Tcb), committed before any event proof
(blocked on the landing order). Record in Rel that receive positions keep
Shape.room (start + 2N < 2^64; positions are spec + 2^32).
Step 3: Starts (Tcp::new against TcpSpec.initial; WindowOps.new_spec).
Step 4: the trunk (before_spec, finish_segment_spec, queue_segment_spec,
finish_effects_spec, finalize_spec) and command_event_spec, exercised with
passiveOpen.
Step 5: one handshake end to end and its witness run.
Step 6: the machine shell (room, wake, next_deadline, time, settle, the
step loops).
Step 7: the remaining cores, split across three forks (receive; send and
timers; ACK and commands) once steps 2 to 5 are committed.
Step 8: the witness runs and #print axioms on starts and refines.

Do not spend time on (brief): more window bitmap lemmas beyond retain,
append, readable and skip; benchmarks; pass-through receive; sampled,
echoed and small-write tuning; TcpHeldEquivalence and
TcpEngineSerialEquivalence; liveness under fairness; host-level theorems.

The strict lints (reviews-62b README) apply once main contains
rebuild/lints; at round 5 it does not.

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

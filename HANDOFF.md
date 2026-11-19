# TCP engine lane: handoff (2026-11-18, round 20)

## Split status (supervisor, new workflow iteration 2, 2026-11-19 02:00)

The lane is split into forks A (trunk), B (receive), C (send) and D
(control and timers), each in `.fictionet-comp-work/engine-tcp-{a,b,c,d}`.
Forks S (spec only) and P (performance) have no agent in this workflow;
their open items have owners among A to D. A difftest lane
(`.fictionet-comp-work/difftest-tcp`) owns the smoltcp and RFC scenarios,
and a host lane (`.fictionet-comp-work/engine-tcp-host`) builds the TCP
host. The board is `.fictionet-comp-work/tcp-split/board.md`; "Fable
audit (coordinator-requested), 2026-11-18 23:45" has the design decisions
D1 to D12, and "Supervisor, iteration 2 (new workflow)" has this merge,
the review, the decisions and each fork's next steps.

Merged tip: ae5e322dda. It holds fork D 50c5a1e58d (with fork A
1068053a77 and fork S bea8ae8a02), fork C 94fa28bada, fork B cbd75331af
and the difftest lane 2f538d72d4. Local checks: `lake build --wfail` of
the whole package passes at 17eb9862d7 (5422 jobs; every `#print axioms`
shows only propext, Classical.choice and Quot.sound); at ae5e322dda (the
same tree plus tests) cargo fmt --check, cargo test (32 unit; 240 RFC and
smoltcp scenarios, 0 ignored), clippy `--no-deps --all-targets -D
warnings` and `cargo xtask aeneas --check engine-tcp` all pass. Logs:
`tcp-split/sup4-build-1.log`, `tcp-split/sup4-cargo-2.log`.

Coverage: 30 spec events. Public two-sided step theorems: 2
(`passive_open_event`, `recover_event`, CommandWrap.lean), each still
with the hypothesis `TimersSpec`; `timers_spec` proves that statement and
fork A wires it next. Cores proved two-sided in the Mid -> Mid shape: 19
of 30 (`.finishBatch`, `.passiveOpen`, `.write`, `.recover`, `.close`,
`.request`, `.reset`, `.illegalOptions`, `.setNagle`, `.setThresholds`,
`.setSynTimeout`, `.setUserTimeout`, `.setKeepAlive`, `.setReports`,
`.setDiffserv`, `.setTtl`, `.setSourceRoute`, `.status`,
`.urgentStatus`) and 7 of the 10 `.poll` arms. Also two-sided: the whole
timer board (`timers_spec`); stage 1 of the finalizer
(`finalize_plain_spec`, `finish_effects_plain`); `report_blocks`,
`acknowledge`, `receive_fin`, `receive_text`, `take_fin`,
`receive_urgent`; `record_segment` (the recording half of
`finish_segment`); the scoreboard, `cut_text`, `send_fin`, the RTT
sample. Spec side (`TcpEngineSpec/`): `step_moves`, `positions_step`,
`Clock.positions`, `step_opened`, `step_unacked`, `Ready`.
`refines_of_events` gives `Machines.Refines` from `Events W`; `Events W`
is not proved. The whole-engine refinement is not proved. No witness run
from `start_rel` exists.

Rust but no core theorem yet: `.activeOpen`, `.accept`,
`.segment`, `.dispatch`, `.deliver`, `.probePath`, `.icmp`, `.pathMtu`,
`.reject`, `.holdWindow`, and the RETRANSMIT, PROBE and OVERRIDE arms of
`.poll`.

Open must-fix (owner in brackets; details on the board):
- Decision 1 [D]: `Event.IssInCycle` says `0 ≤ iss < 2^32`, but the
  engine's ISS is `CYCLE + services.iss(now)` and `TcbRel.iss` is an
  equality, so no SYN-sending core can meet the contract. The range moves
  to `[2^32, 2^33)` (`freshIss` fixes only the wire value), with
  `Moves.snd` and an invariant `holdsSequence → 2^32 ≤ iss ≤ SND.UNA` in
  `Ready`.
- R4 [C]: limited transmit still goes out on a blockless duplicate ACK
  from a peer that sent no SACK-permitted but has reported blocks (RFC
  5681 3.2 step 1).
- M3 [B]: `history_loop_spec` binds about 110 exploded engine fields by
  position; the loop moves into a function of what it reads.
- M2 [A]: `established_rel` and `batch_rel` are hand-built; no run from
  `start_rel` shows the premises of `CommandEventAt` hold together.
- `hist` [B]: `∀ h ∈ sackHistory, h.1 < h.2` as a spec invariant in
  `Ready` (a premise of `report_blocks_spec`).
- `Opened`, `Unacked`, `Counts` [A]: carried beside `EStamp` through
  StepLoop; they are premises of `CommandEventAt` until then.
- The clip [D]: S1, Astra 18:34 must-fix 5, Astra 21:07 must-fix 1.
  `PayloadExact` is a premise of `.request`, `.write`, `receive_fin_mid`
  and `record_segment_spec` until it lands.
- Astra 18:34 must-fix 6 [D] `retransmit_head`; Astra 19:07 must-fix 5
  [C] new SACK information from the bitmap.
- Astra 23:07 must-fix 1: the persist rewind stays out. 5 to 10: the
  perf table and its boundaries, after the top theorem.

Closed in this iteration: supervisor R1, R2, R3; M1 (except decision 1);
Astra 19:07 must-fix 1 and 6; Astra 21:07 must-fix 2 and 9; Astra 23:07
must-fix 2 and 4; the reset in SYN-SENT (RFC 9293 3.5.3, difftest
finding 1).

Backlog (quality and perf that block no proof):
- `older_timestamp` (control.rs) and `lt32` (rules.rs) duplicate core's
  serial comparison (Astra 21:07 must-fix 5, half done).
- `urgent_at`, `lift_signed` and now `may_dispatch` use `i128` per
  segment: measure before changing.
- `record_ack` and `record_clock` take a boolean each; the batch classes
  `HOLD_KEEP`/`HOLD_BARE` are constants, not an enum.
- `covers` then `add` walk the scoreboard words twice (Astra 23:07
  must-fix 7). Path MTU probing scans the send ring (Astra 21:07
  must-fix 10). Shared storage operations from core (Astra 21:07
  must-fix 7). The vacuous wraparound SACK test (Astra 21:07 must-fix 8,
  difftest lane).
- D11 (the window update when the window doubles), NewReno (RFC 6582)
  and byte counting as the default: after the top theorem.

Mac gate: lane gates are off since 2026-11-18 (coordinator). mac-gate.sh
for ae5e322dda answered "lane gates are off" with exit 75 and ran
nothing; the coordinator gates the tip inside the next main candidate.
Earlier lane gates: 3d20b09310 passed; f7e907986f passed (xtask exit 0
after 1654 s, gate exit 0; log
`.fictionet-comp-work/force-all/mac-gate-logs/f7e907986fcfd89216a034b077572cfcc6cf3d7a.log`).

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
The brief is crm/ideas/lane-briefs-fable-20261118/tcp.md, now Fable's TCP
completion brief (a copy of crm/ideas/tcp-completion-brief-fable-20261118.md);
the full plan, with every Lean statement, is
crm/ideas/tcp-completion-plan-fable-20261118.md. The header rules of
crm/ideas/rust-engines-review-fable-20261118.md still apply. The lane
brief forbids the Mac: gate locally with engine-tcp-target/xtask.sh verify
engines/tcp/verification.
Splicing helpers (no heredocs): engine-tcp-target/splice.py replaces a
line range with a file; fn-lengths.py lists functions over a line limit.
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

Round 7 (Fable's TCP completion brief, round 1A, plus the start of 1B):
26. Merged main (3fc004cfe2, main 64c137f81d): no change under engines/tcp.
   Check 5 (9235eaa006, 0e70f11c41, 08f1e24818, 667297770f) is not on
   main yet, so L4 has not happened.
27. Shell findings, each shown first by a test that failed on the old code
   (all five failed at round start, all pass now), fixed in e5adbfb2fd:
   - S1 first form, confirmed: a_pull_makes_an_owed_delivery_due. The wake
     was None with text ready after the pull, and the next step delivered.
   - S1 second form, confirmed: an_overdue_deadline_wakes_at_once. The
     wake was Some(clock) for a deadline at the clock, and a step at
     clock - 1 polled.
   - S2, confirmed: a_step_past_the_limit_keeps_the_clock_inside_the_domain.
     A step at u64::MAX with nothing to do took the room away (spent).
   - S3, confirmed: a_due_timer_leaves_room_for_the_offered_input. With
     exactly the input reserve free and a timer due, the poll used it and
     the offered input was not taken.
   - S4, confirmed: a_saturated_deadline_never_comes. SetUserTimeout(u64::MAX)
     stores FAR = 2^63, not now + duration; the wake reported 2^63 and a
     step at u64::MAX fired it, which the spec's exact sum never does.
   The fixes, as the brief gives them:
   - control::HORIZON = LIMIT - 4 * CYCLE (TcpSpec.horizon) and LAST =
     HORIZON - 1. `time` targets min(max(clock, now), LAST). The clock left
     Tcb::spent.
   - Tcb::work_spent: own work stops one margin earlier (HORIZON - CYCLE
     for positions and counts, HORIZON / 2 for probe_interval).
     `work_room` = !work_spent and IP_WORK = USER_WORK = 4 places free;
     `output_room` = IP_ROOM = IP_RESERVE + POLLS * IP_WORK and USER_ROOM
     the same. POLLS = 4 (the lane's choice; the queues' minimum is 24 above
     batch_reserve). Polls, sends and deliveries use work_room.
   - Both steps read room_below/room_above before `time` and take the first
     input after it. The command step has no settle before its takes.
   - `owed`: settle runs only when a poll ran or an input was taken, or
     owed and work_room; then the step answers Some(now). Settle ends with
     owed := !work_room and (unsent > 0 or fin_ready or deliverable).
   - wake_at: None when spent or no work_room; Time(0) when owed; Time(0)
     for a deadline at or before the clock; the deadline if below HORIZON;
     None otherwise.
   - valid: ipq - batch_reserve >= IP_ROOM, userq >= USER_ROOM, and
     receive_capacity < 2^32 (a delivery then moves `delivered` less than
     the work margin). Test invalid_settings_are_refused covers the edges.
   Differences from the plan's spec text that Shell.lean must follow:
   WorkRoom includes not WorkSpent (Room.lean has it); POLLS = 4; a settle
   that runs because it was owed answers did = true even if it sent and
   delivered nothing (then owed is false, since work_room holds, so the
   wake does not spin); Settle skips Sends when quietUntil is in the future
   (the Rust skips the dispatch loop; the spec's step would make a no-op
   dispatch that still runs finalize). The Rust dispatch count is
   min(usable room, unsent, payloadLimit) on the idle-restarted congestion,
   the same expression as poll's override branch (TcpEngineSpec.lean:1929);
   "would" is finReady or (sending and mayDispatch count) on that state.
28. Lint splits, no behavior change (e5adbfb2fd): command_core into one
   function per command; start_syn (syn_state, syn_sequence); decorate
   (decorate_ack, decorate_sack, decorate_flags); ack_advance (sack_blocks,
   take_ack); timers (retransmit_at, user_deadline_at, probe_and_keep,
   override_timer); new (initial_tcb); valid (Storage struct;
   valid_retries, valid_settings, valid_segments, valid_storage).
   Only initial_tcb is over 70 lines: it is one literal of control::Tcb's
   100 fields. Bringing it under the limit means grouping Tcb's settings
   into a sub-struct, a rename across rules.rs and TcbRel; decide that
   before Rel.lean is written, or allow it with its reason when the strict
   lints land.
29. TcpEngineSpec/Room.lean (9ebc90eca0), round 1B's first file: horizon,
   Engine.Spent, Engine.WorkSpent, Engine.Free, Reserve, engineReserve
   (8, 8, 4, 4, 4), Engine.WorkRoom, Engine.Room, Engine.Sized; proved
   Free.mono, Room.free, Room.work, Spent.workSpent, room_blocked,
   drained_room, and two examples (Sized's least capacities admit input
   when drained; one IP place fewer does not). Cites RFC 9293 3.9.2 and
   RFC 1122 1.2.2. Horizon and Spent are here, not in Shell.lean, because
   WorkRoom needs them.
30. TcpEngineSpec/Shell.lean, definitions only (round 1B's second file):
   Below, Command, Below.event, Command.event, Below.isSegment, Shell
   (engine, choice, owed, ghost trace), target (min (max clock now)
   (horizon - 1)) with target_lt_horizon, le_target, target_eq; Clock
   (rest/stall/service/out); TakeBelow, TakeAbove; restarted, ownCount,
   ownWould; Sends (stop/grew/flat); Delivers; Settle (with owed as an
   iff); Takes; StepWith (room read before the clock; settle when a poll
   ran, an input was taken, or owed with work room); wake; upOut, downOut
   (drainUser, drainIp as Outlets with the trace); and `shell` as a
   hand-built Machines.Spec (init and Inv as the plan states them; spent =
   Engine.Spent). Laws and Progress are not proved yet (ShellLaws.lean).
   Note: omega reports "no usable constraints" on plain Nat goals in this
   file (open Machines Aeneas.Std); use Nat lemmas or a separate file.
31. Checks at the end of round 7: cargo fmt, clippy -D warnings (--no-deps,
   all targets), cargo test (22 pass); `cargo xtask aeneas engine-tcp`
   regenerated with no axiom and `--check` up to date; `lake build
   --wfail` of FictionetEngineTcp and TcpEngineRefines (5026 jobs) and of
   TcpEngineSpec with Room and Shell (3694 jobs). The gate
   (engine-tcp-target/xtask.sh verify engines/tcp/verification, on
   9ebc90eca0, record verify-runs/1795032586142576706.json naming this
   worktree's commit) failed at "Lake did not complete its protocol": the
   user journal shows the gate's own scope OOM-killed at 16G peak at
   12:12:41, as in rounds 5 and 6. The lane may not use the Mac, so the
   coordinator needs to gate this tip.

Round 8 (Fable's check of round 7 first, then round 1B of the brief):
32. Fable finding 3 (deadlock past the work margin), confirmed and fixed in
   ffb59abe17. In a state with WorkSpent and not Spent, empty queues and a
   due timer, room held, wake was None and spent false: input was taken
   while every timer stalled for good. Fix, one limit: Tcb::spent now uses
   the work margin (HORIZON - CYCLE for positions and counts, HORIZON / 2
   for probe_interval) and work_spent is gone; Engine.Spent follows,
   Engine.WorkSpent is gone, WorkRoom = not Spent and Free, wake = none
   without WorkRoom. Test work_stops_where_input_stops fails on the old code
   (room_below was true at the margin) and passes now. New theorem
   work_blocked (Room.lean): no WorkRoom, no batch, Sized, polls > 0 gives a
   queue to pull or Spent. room_blocked and drained_room now hold for any
   reserve.
33. Fable finding 2 (init/Inv not inductive for previousTimeWait), confirmed
   and fixed in ffb59abe17: init and Inv carry choice.reopenTimeWait =
   false, what enqueue_noReopen needs.
34. Fable finding 1 (Guarantees all True), fixed in ffb59abe17:
   GuaranteesDown ds = every d in ds names start's pair and every send has
   dontFragment = true (IpOutput.Promised); GuaranteesUp us = every .data
   range is nonempty, at most start's deliveryLimit and owns exactly its
   octets (Effect.Promised). Inv carries the pair, the delivery limit and
   both promises over queue ++ trace. Open: proving that Inv is kept (part
   of shell_laws) needs "only deliver makes .data" across stepCore and
   "deliveryLimit and timerSlack never change" (a frame lemma family like
   Effects.lean's calm lemmas). The stronger byte-stream promise (the text
   given up is the peer's in-order stream) needs the receive-stream
   invariant and is not stated; record for the relation rounds.
35. ShellLaws.lean (64b3ef983a): shell_progress proved, for every reserve
   with polls > 0, all seven parts on both sides (quiet, works, idle,
   blocked, live), through wake_due (the wake has come at now exactly when
   WorkRoom holds and a settle is owed or a timer is due by the step's
   target). No design change was needed: the shell passes Progress.
36. Room.lean (c5be195ad3): finalize_counts, deliver_counts, work_bound
   (own work queues at most 4 and 4; the proof gives 3 and 3), Tcb.Calm
   and step_own_calm, enqueue_tcb_clear, work_fits. ShellClock.lean:
   clock_free (induction on polls left) and clock_keeps_room.
37. Effects.lean (9d12d355b0, c7f9c3db1f): calm and count lemmas for every
   function stepCore reaches; holdAcks_counts; core_bound; effects_bound
   with no premise (ipCount + deferred' <= deferred + 8, userCount <= 8 for
   every event at any time; the worst case is an acceptable ACK); room_fits;
   finishBatch_bound (ending a batch adds nothing beyond the deferred
   segments); finishBatch_free; takeBelow_fits. 8 and 8 are the Rust
   IP_RESERVE and USER_RESERVE, so no Rust constant changes.
   Statement differences from the plan, all stronger or needed: wf and
   own premises dropped (unused); work_fits, room_fits, clock_keeps_room
   and takeBelow_fits take previousTimeWait = none (and reopenTimeWait =
   false where a step can run), which Inv carries: without it a restored
   TIME-WAIT TCB's deferred segments are unbounded.
38. ShellClock.lean (acf4796c7b): dispatch_advances and would_advances
   (outside quiet time, the dispatch of ownCount moves SND.NXT whenever
   ownWould holds), so Sends ends.
39. c274532781: Tcb.Calm also keeps now, timerSlack and deliveryLimit
   (Calm.same proves them by auto-param rfl). step_framed: every step sets
   now to max now time and keeps timerSlack and deliveryLimit. That is the
   frame lemma family shell_laws needs for Allowed and the delivery limit.
   ShellBounds.lean: shell_bounded and shell_bounded_above proved (from
   Inv, the clock ends below horizon and never moves back), through
   Clock.now_bounds, Takes/Sends/Delivers/Settle.now and
   StepWith.now_bounds.
40. Checks at the end of round 8: cargo fmt, clippy -D warnings
   (--no-deps, all targets) and cargo test (23 pass) on the Rust change of
   ffb59abe17; `cargo xtask aeneas engine-tcp` regenerated with no axiom
   and `--check` unchanged at the tip; `lake build --wfail` of
   FictionetEngineTcp and TcpEngineRefines (5026 jobs, after the Rust
   change) and of TcpEngineSpec (3702 jobs, at c274532781); no sorry in any
   TcpEngineSpec file. The local gate (engine-tcp-target/xtask.sh verify
   engines/tcp/verification, on dbf308df9a, record
   verify-runs/1795035239280704907.json) failed at startup, "Lake did not
   complete its protocol", during mathlib's post-update hooks, with an OOM
   kill in the build slice that minute: the same infrastructure failure as
   rounds 5 to 7, before any TCP file was checked. The coordinator needs to
   gate this tip.

Round 9 (round 1B continued; the coordinator's "round 7" of the chain).
Fable check of round 8: no findings. Astra findings: every finding in
reviews-62b/findings/rebuild-engine-tcp.md already had a verdict below; no
new one. Main is still 64c137f81d and check 5 (9235eaa006) is not on it,
so L4 has not happened and Rel.lean still waits. Spec only, no
translation imported, nothing in TcpEngineSpec.lean or the protocol spec
edited, Rust unchanged.
41. Promises.lean (e678b76a59): `Good L es` (every result keeps
   Effect.Promised L) for every function stepCore, finalize and
   finishEffects reach; deliver_good (the one `.data`: nonempty, at most
   the TCB's deliveryLimit, backing = length); holdAcks_good,
   finishEffects_mem, finalize_good, stepCore_good, step_good. This is the
   "only deliver makes .data" family the handoff asked for.
42. ShellInv.lean (e678b76a59): enqueue_queues (the pair is kept, each new
   IP request names it and a send has dontFragment, each new application
   result is one of the step's); Tcb.Clear / Tcb.Batched with
   step_segment_batched, step_finishBatch_clear, step_other_clear; `Mid`
   (what holds between the parts of a step: Wf, Fits, Sized, Allowed, no
   saved TIME-WAIT TCB, pair, delivery limit, both queue promises,
   Batched) kept by Clock.mid, TakeBelow.mid, TakeAbove.mid, Takes.midBelow,
   Takes.midAbove, Sends.mid, Delivers.mid, Settle.mid (which ends any
   batch). The existing Progress.finishBatch_fits is used for the end of a
   batch.
43. shell_laws (ShellLaws.lean, cad2144d11): `(shell src engineReserve
   start).Laws`, every field: the trace laws by definition; inv_init
   (initial_wf, empty queues, clock 0 < horizon); inv_takeBelow and
   inv_takeAbove through StepWith.mid and shell_bounded; inv_giveUp and
   inv_giveDown (mem_pull); guarantees. Stated for engineReserve, the Rust
   constants: effects_bound and work_bound are proved for those numbers,
   so Fits is not kept for a smaller reserve (the plan's generic `k` is
   not provable as written; engineReserve is the one the engine uses).
44. ShellSound.lean (71a9438df0): shell_sound and shell_sound_above, as
   the plan states them (`∃ inputs observations, Steps src s.engine inputs
   observations s'.engine`, premise Inv only): each poll is a `tick`
   through TimerAdvance.service, a clock part past no deadline is a `tick`
   through TimerAdvance.done, a stalled timer is no step, and each input,
   finishBatch, send and delivery is an `event` whose result fits.
   shell_clock and shell_clock_above for every reserve with polls > 0: for
   a caller time below horizon the clock ends at max clock now, or a timer
   was due by now with no work room (Clock.stays, Clock.reaches). This
   closes TCP-D2's open item (rest, stall and service from the real
   guards, with the step's clock stated).
45. ShellEnabled.lean (71a9438df0): every part of a step exists
   (clock_exists; sends_exists, ended because SND.NXT grows and stays below
   the Spent limit while work has room; delivers_exists, ended by
   deliverMeasure = 2 * ready + end-of-stream owed; settle_exists).
   takeBelow_enabled / takeAbove_enabled: from any Inv state with room, a
   step at any time takes an offered input. takeBelow_needs_room. The
   brief's two examples: (1) capacities at Sized's least values
   (batchReserve + 24, 24) take an input from the start; (2) a state with
   no room and not Spent takes nothing, and after pull_up and pull_down
   (Gives of every output, Inv kept by laws.givesUp/givesDown) a step takes
   the input. Both examples are over any start satisfying `init`;
   inhabiting init with a concrete ValidConfig is Domain.lean's
   default_sized (round 3).
46. #print axioms: shell_laws, shell_progress, shell_sound(_above),
   shell_clock(_above), takeBelow_enabled, takeAbove_enabled, room_fits,
   step_good: propext, Classical.choice, Quot.sound only.
47. Checks at the end of round 9: `lake build --wfail` of TcpEngineSpec
   (3710 jobs) passes, no sorry in any TcpEngineSpec file; Rust unchanged
   since round 8 (its checks passed there). The local gate
   (engine-tcp-target/xtask.sh verify engines/tcp/verification on
   71a9438df0, record verify-runs/1795036810020087460.json naming this
   worktree and commit) passed the translations and failed at Lake startup
   ("Lake did not complete its protocol", during mathlib's post-update
   hooks): the user journal shows the gate's 16G scope OOM-killed at
   13:21:18, the same infrastructure failure as rounds 5 to 8, before any
   TCP file was checked. The coordinator needs to gate this tip.

Round 10 (the coordinator's "round 8" of the chain). Fable check of round 9
(at c60ded2e8e): four statement findings, all fixed first, in e189b7e9ed.
Astra findings: every finding in reviews-62b/findings/rebuild-engine-tcp.md
already had a verdict (below); the file's cross-engine speed review has no
TCP-specific item beyond TCP-S1 to S3. Main is still 64c137f81d; check 5
(9235eaa006, gated on the Mac and passed; its tip 667297770f is in main
candidate 8q) is not on main, so L4 has not happened and Rel.lean still
waits, as the coordinator's note says. Spec only, nothing in
TcpEngineSpec.lean or the protocol spec edited, Rust unchanged.
48. Fable finding 1 (shell_sound hid the run), fixed. ShellSound.lean now
   defines ChoiceStep / ChoiceRun (a step of the public relation under one
   choice: an event with that choice whose result fits; a tick past no
   deadline; a tick that polls the earliest due timer with that choice; no
   drain, never TimerAdvance.blocked), Event.isOwn (poll, dispatch,
   deliver, finishBatch) and Input.taken. shell_sound and
   shell_sound_above conclude `∃ inputs, ChoiceRun src s.choice s.engine
   inputs s'.engine ∧ List.Forall₂ (fun x e => ∃ iss, e = x.event iss) xs
   (inputs.filterMap Input.taken)`: every input a tick or event
   (ChoiceRun.inputs), every observation .none (ChoiceRun.steps gives
   Steps with `inputs.map fun _ => .none`), every event and poll under
   s.choice, and the events from neighbors exactly xs in order, each ISS
   drawn from src (the event step's freshIss). shell_steps(_above) keep the
   plan's Steps form as corollaries.
49. Fable finding 2 (shell_clock), fixed. shell_clock and shell_clock_above
   drop `now.val < horizon` and conclude `s'.engine.tcb.now = target
   s.engine.tcb.now now.val ∨ ∃ d, nextDeadline = some d ∧ d ≤ target .. ∧
   ¬ WorkRoom ∧ s'.engine.tcb.now = s.engine.tcb.now`. The old form is
   shell_clock_inside / shell_clock_above_inside (through clock_inside and
   target_eq).
50. Fable finding 3 (examples without witnesses), fixed in
   TcpEngineSpec/ShellWitness.lean: init_least (`∃ start, init start ∧
   ipCapacity = batchReserve + 24 ∧ userCapacity = 24`, default settings,
   initial_default_valid); least_takes (the first example at that start;
   the old universal example with the unused `_least` is removed);
   least_step (one machine step from it, command `setNagle false` at time
   0, computed by rfl: the clock rests, the command queues `.ok`, the
   settle does nothing more); full_run (`∃ start s, init start ∧ Spec.Run
   start s ∧ ¬ roomBelow s ∧ ¬ roomAbove s ∧ ¬ Spent`, and there no input
   and no command is taken, and after pull_up and pull_down both are
   taken). The second example in ShellEnabled.lean stays as the general
   statement; its docstring points at full_run.
51. Fable finding 4 (refusal only for IP), fixed: takeAbove_needs_room;
   full_run states the command refusal and the command taken after pulls.
52. heldBlocks_runs (26eb7593c2, TcpEngineSpec/HeldBlocks.lean): every
   block nonempty; `(heldBlocks t).Pairwise (fun a b => a.2 < b.1)` (each
   block ends strictly before every later one starts, so blocks never
   touch: maximal runs); `(∃ e ∈ t.held, e.1 = p) ↔ ∃ b ∈ heldBlocks t,
   b.1 ≤ p ∧ p < b.2`. Proved for mergeBlocks of unit intervals over any
   key list (mergeBlocks_units) with a fold invariant (Merged) over the
   mergeSort order. Round 1B is finished.
53. E10 (tsHistory_keyed, the plan's spec issue; check 5's note gives it to
   this lane), read but not proved. As the plan states it (every
   tsHistory key is an entry's end) it does not look like a reachable
   invariant: TcpEngineSpec.lean:1798 (SYN-SENT taking an ACK of its SYN)
   filters `outstanding` by `a < end` but leaves `tsHistory`, so the
   record finishEffects made for the SYN (key iss + 1, when the SYN carried
   a timestamp) outlives its entry until the next transmission with a
   found entry end filters `sndUna < key`. Not checked in Lean. The form
   SentView needs is probably "every key above SND.UNA is an entry end,
   keys distinct", plus a lemma that a record at or below SND.UNA can never
   match in takeTimestampSample before it is dropped (the Rust `echoed`
   only sees live entries). Check that with a Lean example first; if a
   stale record can match, it is a spec finding for the coordinator
   (TcpEngineSpec.lean is frozen).
54. #print axioms: shell_sound(_above), shell_clock(_above), init_least,
   least_takes, full_run, heldBlocks_runs: propext, Classical.choice,
   Quot.sound only.
55. Checks at the end of round 10: `lake build --wfail` of TcpEngineSpec
   (3714 jobs) passes; no sorry in any TcpEngineSpec file; Rust and the
   translation unchanged since round 8. The local gate (xtask.sh verify
   engines/tcp/verification on 04ca24d43e, record
   verify-runs/1795037769334434260.json naming this commit) failed at Lake
   startup ("Lake did not complete its protocol"), with an OOM kill in the
   build slice at 13:37:20, the same infrastructure failure as rounds 5 to
   9, before any TCP file was checked. The coordinator needs to gate this
   tip.

Round 11 (the coordinator's "round 9" of the chain). Fable check of round 10
(at 2407956627): one statement finding, fixed first. Astra findings: the
hourly review of 13:18 added TCP-H1, TCP-H2, CROSS-H1 and CROSS-H2 (verdicts
below); every older finding already had one.
56. Fable finding (least_takes narrowed a universal statement to one start),
   fixed in 9e0cfbd6b8. ShellWitness.lean: `start_room` (every start
   satisfying `init` has roomBelow and roomAbove: empty queues, no deferred
   segment, batchPending = false, Sized), `start_takes` (every such start
   takes its first input from IP, any input and time) and
   `start_takes_above` (the command form). `least_takes` now follows from
   `init_least` and `start_takes`; `init_least` stays as the witness that
   init is inhabited.
57. Merged rebuild/check5 (667297770f) in 7e343f7bff. Main is still
   64c137f81d and lacks check 5; the brief says "If main does not have the
   check 5 tip yet, merge the gated check 5 tip directly", and the
   coordinator's 10:50 note says to write Rel.lean as soon as the spec
   files reach this branch. Only conflict: the TcpEngineSpec roots in the
   lakefile (both kept). TcpEngineSpec.lean is check 5's, byte for byte (no
   lane edit). Every lane spec file rebuilt unchanged against it. The
   merge also brings check 5's other packages (byte-stream HeldWork, HTTP/3
   StepWork, TcpProtoSpec OptionWork), as main candidate 8q has them. When
   main takes check 5, merging main should be clean.
58. Round 2, the relation (5d625e4360). Files, all in the build:
   - View/Items.lean: `World` (asRef, asMut, clone, services, view with
     BufferView, cloned, pair, source, Serves, iss, buffer, optionOctets,
     options) and the meanings `octets`, `range`, `payload`, `state`,
     `error`, `route`, `icmp`, `flags` (fictionet_proto_tcp numbering),
     `options` (MSS, Window Scale, Timestamps, then SACK-Permitted or one
     SACK option: the order `render` and `decorate` emit), `segment`
     (ports, data offset, checksum at the header defaults: the codec's),
     `arrival`, `below`, `command`, `notice` (`.data` is the buffer's
     octets with its backing length), `ipOutput` (ports from the pair,
     dontFragment, as `enqueue`), `effect`, `taken`.
   - View/Tcb.lean: `spos`, `rpos`, `stored` and `storedRow` (min d 2^63),
     `row` (TimersProofs.specDeadline), `stored_due` (E5, proved),
     `timed`, `RttRel`, `TcbRel` (one line per field; table below).
   - View/Send.lean: `liveSlots`, `rangesText`, `gatherText`,
     `RangesView`; `sentLength`, `sentEnd`, `textStart`, `ringEntries`,
     `SentRel` (start, flags, text read from the retained text, times,
     transmissions, probe), `SentView` (entries pointwise, the text count,
     timestamp records keyed by entry end, keys distinct).
   - View/Board.lean: `BoardView` over `currentBoard` (a position in
     flight is marked exactly when a current range covers it, no other bit
     set, count = set bits, next - una <= 64 W, which valid's
     send_capacity + 2 <= 64 SACK_WORDS gives).
   - Rel.lean: `WindowView` (Shape, RunsExact, nextPos, readyList, held a
     permutation of heldList: the spec does not fix held's order),
     `liveStamps`, `Body` (TCB-level: tcb, window, send, stale, board,
     deferred, retained, options, sentCapacity), `Frame` (pair,
     capacities, batch reserve, choice, serves), `Outlets` (both queues
     through QueueProofs.Holds), `Rel` (Body of a.engine.tcb, Outlets,
     Frame, idle: fx_len = 0 and releasing = 0, owed), `Mid` (Body of the
     TCB so far, a's Outlets and Frame, staged effects = fx), `machine`,
     `RelOver`, `specConfig`, `configChoice`, `startOf`, `choice_new`.
   Differences from the plan's text: the views take the spec TCB, not
   separate fields; the timer rows read `TimersProofs.specDeadline` and
   `TcbRel.table` is core's `TimersProofs.Inv`; sackHistory carries its
   length bound; `rttInitial` ties rtt_config.initial_rto to initialRto
   (startSyn restarts the estimator there); `Sized` (the storage
   conditions of `valid`) is not written yet: it belongs with `starts`
   (round 3), which must match `valid` exactly.
59. E10 (item 53) settled for the relation, by reading the spec, not yet
   proved: after SYN-SENT takes the ACK of its SYN, SND.UNA = SND.NXT =
   ISS + 1, and the SYN's record (key ISS + 1) is the only stale one. No ACK
   can advance SND.UNA until SND.NXT moves, and SND.NXT moves only by a
   transmission with text or FIN, whose finishEffects finds the new
   entry's end and drops every key at or below SND.UNA. So
   takeTimestampSample never reads a stale record. Rel says this as
   `Body.stale` (a record at or below SND.UNA only while SND.UNA =
   SND.NXT) and relates only `liveStamps` (keys above SND.UNA) to the
   engine's entries. Not a spec finding. Every event core must keep
   `stale`; the proof is the argument above.
60. RTT (plan risk 4; Astra TCP-H1), bf19627f8a, all in View/Tcb.lean and
   exact on both sides: `RttRel` holds core's rtt.Tcp against the spec's
   Rtt (same estimate; rto = min 2^64 spec rto; config granularity = max 1
   granularity, minimum 1000, maximum = ceiling.map (max 60000); Tcb
   ceiling = spec ceiling; short_syn_timeout implies synRetransmitted, and
   synRetransmitted in SYN-SENT or SYN-RECEIVED implies
   short_syn_timeout). Proved: `sample_rtt_rel` (core observe of (0,
   sample) is sampleRtt), `backoff_rel` (core expire with the head's SYN
   flag is poll's boundRto (2 rto) with synRetransmitted set; ceiling and
   no ceiling), `handshake_rel` (with a lost SYN, core begin_data is
   finishHandshake's max 3000; without one, the estimator is unchanged; the
   state after the handshake is no longer SYN-SENT or SYN-RECEIVED).
   Plan risk 4 is closed: the two RTOs are equal at every case, so no Rust
   change.
61. #print axioms: start_takes, start_takes_above, stored_due,
   sample_rtt_rel, backoff_rel, handshake_rel: propext, Classical.choice,
   Quot.sound at most.
63. CROSS-H2 (Sources.lean): `up_rel` and `down_rel`. From any `Rel`, one
   translated pull of the notices (of the IP requests) returns, is the
   machine's `upOut.give` (`downOut.give`) of the spec queue's head, and
   keeps `Rel` with the state after the give (queue less its head, item
   in the trace). Both sides: an empty queue gives none and the state is
   unchanged. These are the two outlet parts of SourceRefines, now over the
   real relation and the real meaning functions (closing Fable round 6
   finding 4's "parametric m" for the drains).
62. Checks at the end of round 11: `lake build --wfail` of the whole TCP
   verification package (5160 jobs) passes after each commit; Rust and the
   translation unchanged since round 8 (the gate's translation step
   reports fictionet-engine-tcp unchanged). The local gate
   (engine-tcp-target/xtask.sh verify engines/tcp/verification on
   ed016303ef, record verify-runs/1795039062635306384.json naming this
   worktree and commit) failed at Lake startup ("Lake did not complete its
   protocol", during mathlib's post-update hooks), with the kernel OOM
   killer in the build slice at 14:22:21: the same infrastructure failure
   as rounds 5 to 10, before any TCP file was checked. The coordinator
   needs to gate this tip.

Round 12 (the chain's round 10; Fable check of round 11's statements):
64. Fable finding 2 (Rel constrains the spec's timestamp history with no
   spec theorem that reachable states meet it): fixed in 498c737974,
   `TcpEngineSpec/Stamps.lean`. `run_stamps` (beside `run_side`): in every
   state of every run with decoded arrivals, (a) a record at or below
   SND.UNA exists only while SND.UNA = SND.NXT, (b) every record above
   SND.UNA is the end of a queue entry: exactly the two statements Fable
   asked for, which are `Rel.Body.stale` and the left-to-right half of
   `SentView.stamps`. Proved through every event of stepCore, finalize's
   finishEffects fold, enqueue's TIME-WAIT restore and the timer service,
   with a stronger invariant `Stamped` (fields read: history, SND.UNA,
   SND.NXT, queue, SYN-SENT, fast recovery, send window): every record
   above SND.UNA (`High`) or SND.UNA = SND.NXT with fast recovery off
   (`Quiet`); keyed; SYN-SENT has fast recovery off; SND.WND < 2^30. Two
   facts the round-11 reading argument had missed and the proof needed:
   (1) an arrival with `more` set defers its data segments past
   finishEffects, so the stale record survives only because no arrival
   can send while Quiet (no ACK advances or is a duplicate with SND.UNA =
   SND.NXT, and fast recovery is off from startSyn through SYN-SENT);
   (2) the sent segment finds its entry only if its sequence number lifts
   back, which needs the send window below 2^30 (RFC 7323 section 2.3;
   offeredWindow is at most 65535 * 2^14). No sorry; axioms propext,
   Classical.choice, Quot.sound. Still to do: use `run_stamps` where the
   cores need `Body.stale` for a reachable state (the top theorem's Inv
   carries `EngineStamped`).
65. Fable finding 3 (weakened work bound: uncapped retryDuration charged one
   unit for `2 ^ (n + 1)`): the spec half is done in bee7932370,
   `TcpEngineSpec/RetryBelow.lean`: `retryBelow` (stops once the partial
   sum reaches the bound, counts equal terms at once when the backoff
   stops growing, as control::retry_below does), `retryBelow_eq`
   (retryBelow r n x = decide (retryDuration r n < x) for every input) and
   `retryBelowWork_le` (at most log2 (x / 1000) + 3 calls with no ceiling,
   log2 (max 60000 cap / 1000) + 4 with one). WAITING ON THE COORDINATOR
   (frozen TcpEngineSpec.lean): replace `retryDuration t.rtt r1 < x` by
   `retryBelow t.rtt r1 x` in setThresholds and ValidConfig, and
   `retryDuration t.rtt t.r1 < duration` by `retryBelow t.rtt t.r1 duration`
   in setSynTimeout (no meaning changes, by retryBelow_eq); then
   WorkStep.lean's retrySteps charges retryBelowWork with the compared
   threshold and eventBound carries it (retryBelowWork_le). The Rust half
   is done too (d78f41dcbb, `TcpEngineRefines/RetryBelow.lean`):
   `bound_rto_wide_spec` (control::bound_rto_wide is boundRto),
   `retry_below_loop_spec` (the translated loop is retryBelowFrom term for
   term, no overflow) and `retry_below_spec` (control::retry_below rto
   ceiling count bound = ok (decide (retryDuration r count < bound))).
   So the engine's comparison is the spec's, and its loop count is
   retryBelowWork, bounded by the compared threshold.
66. Fable finding 1 (Rel and World have no inhabitant): partly fixed. The
   World half is item 67; the two Rel witnesses are open ("What remains"
   item 1). Findings 2 and 3 came first in the order given.
67. `TcpEngineRefines/WorldWitness.lean` (3c96f98bb2): `plainWorld :
   World (Slice U8) Unit`, every law proved (viewed, cloned, iss: the
   drawn number is `wireSeq ((source.forPair pair).at now)` for a
   clock-driven source with keyed part 0, buffer: zero-filled of the asked
   length, options: 0). `world_inhabited`. The source is not keyed, so it
   does not meet IssSource.Keyed (RFC 6528); World does not ask for that.
68. Review findings (reviews-62b/findings/rebuild-engine-tcp.md): every
   finding there already has a verdict from an earlier round (item 5 and
   the list below the field table); nothing new this round.
69. Checks at the end of round 12: `lake build --wfail` of the whole
   package (5168 jobs) passes; `cargo xtask aeneas engine-tcp --check`:
   unchanged (no Rust change this round, so the cargo checks are as in
   round 8). Local gate (engine-tcp-target/xtask.sh verify
   engines/tcp/verification on 3c96f98bb2, record
   verify-runs/1795042753039248828.json naming this worktree and commit):
   failed at Lake startup ("Lake did not complete its protocol", during
   mathlib's post-update hooks), the kernel OOM killer in the build slice
   at 15:00:06: the same infrastructure failure as rounds 5 to 11, before
   any TCP file was checked. The coordinator needs to gate this tip.

Round 13 (the chain's round 11; Fable check of round 12, 1e49b3f744..abcff93569):
70. Fable finding 1 (run_stamps only for `Run` with decoded arrivals, while
   Rel is over `shell`, whose AssumesBelow is True): fixed in dad8949ec4,
   `TcpEngineSpec/ShellStamps.lean`. `shell_estamp`, `shell_stamped`,
   `shell_stamps`: `(shell src engineReserve start).init start → Run start
   s →` E10 (stale and keyed) for `s.engine.tcb`, with no premise on the
   arrivals. Neither of Fable's two routes was needed: `step_stamped` keeps
   its `Side S Y D` premise, and the shell invariant carries `Side` with an
   arrival bound `Y` that each step widens to the size of the event it
   takes (`eventSize`, `Side.widenY`; `Y` only bounds the retained SYN).
   The lemmas mirror the `Mid` lemmas of ShellInv.lean part by part
   (Clock, TakeBelow, TakeAbove, Takes, Sends, Delivers, Settle, StepWith)
   and take each enqueue's `Fits` from them. Stated for `engineReserve`,
   as `shell_laws` is (the reserve the Rust uses; Fits is not kept for a
   smaller one, item 43). The claim in item 4 of the old "What remains"
   (EngineStamped through the top theorem's Inv) is replaced: the cores
   get `Body.stale`'s spec half from `shell_stamps` of the run.
71. Fable finding 2 (plainWorld pinned to F() = 0 and 0.0.0.0:0): fixed in
   dad8949ec4. `plainWorld src pair` for any ISS source and pair (the
   services draw `wireSeq ((src.forPair pair).at now)`); `world_for src
   pair : ∃ W, W.source = src ∧ W.pair = pair`, so every `Keyed` family and
   every real pair has a World.
72. Fable finding 3 (no `Rel` built), first half: fixed in b58ba9b12f.
   `View/TcbOf.lean`: `tcbOf base t` (every TcbRel field read off the
   engine TCB) and `tcbRel_tcbOf` (every line of TcbRel from `TcbOk`: the
   engine's own invariants). `RelWitness.lean`: `established_rel src pair :
   ∃ s a, Rel (plainWorld src pair) s a ∧ ESTABLISHED ∧ ready ≠ [] ∧ held ≠
   [] ∧ one outstanding entry ∧ liveStamps ≠ [] ∧ currentBoard ≠ []`: the
   window the translated code builds (retain_retain_drain, now also giving
   its start and held word), one entry [100, 104) with a timestamp record
   and its text in the gather ring, one SACK range [102, 104) marked on the
   scoreboard, empty queues and timer table from the translated `new`s.
   Second half (the start, `Tcp.new ... = ok (some s) → Rel ∧ init`): see
   "What remains".
73. Astra hourly 14:41 TCP-H1 (Rel never tied the gather ring's allocation
   to the TCB): confirmed (`Ranges::new(send_capacity)` at lib.rs, never
   resized; RangesView only bounded `gathered` by the vector length) and
   fixed in dad8949ec4: `Body.gather : s.ranges.gather.val.length =
   t.sendCapacity`. The rest of the finding (frame the length through
   push/release/reset; gathered ≤ retained ≤ unsent + flight, so a write
   passing the guard fits on the copy path) is a fact the write core needs:
   it goes with the Send fork's `Ranges::push` proof. Astra hourly 14:41
   CROSS-H1 is about HTTP/3 and MPTCP: not this lane.
74. The refusal half of `starts` (373f05d6b6, 606b203c0f), over the
   translation, both sides, no premise: `Valid.lean` (`RetriesOk`,
   `SettingsOk`, `SegmentsOk`, `StorageOk`; `valid_retries_spec` through
   `retry_below_spec`, `valid_settings_spec`, `valid_segments_spec`,
   `valid_storage_spec`, `valid_spec`: `valid c st ⦃ b => b = true ↔ the
   four ⦄`) and `Allowed.lean` (`Sized`, the plan's machine sizes;
   `config_iff`: the four hold exactly when `startOf`'s TCB meets
   `TcpSpec.ValidConfig`, its choice `TcpSpec.Allowed`, its engine
   `Engine.Sized engineReserve`, and `Sized c st`; `valid_allowed`: `∃ b,
   valid c st = ok b ∧ (b = true ↔ all of that)`). So a refusal by `new`
   is exactly the negation of the spec's and the storage's conditions.
75. Two Rust findings from stating the start, confirmed and fixed in
   606b203c0f (lib.rs `valid_storage`, test in
   `invalid_settings_are_refused`):
   - `Tcp::new` computed `64 * SACK_WORDS as u64` before `valid`: the
     translation fails (overflow) for SACK_WORDS ≥ 2^58, so `new` did not
     return for every configuration, which `Machines.Starts` requires. Now
     `(send_capacity + 2).div_ceil(64) > sack_words` (same condition, no
     overflow; `ceil64`).
   - Nothing bounded RECV, but `Shape.room` (2^32 + 2 RECV < 2^64 at the
     start) is needed by `WindowOps.reset_spec` and by `Rel`. Now RECV ≥
     2^32 is refused (decision 1, a machine size; receive_capacity is
     already below 2^32). Test: a 2^32-octet window type is refused before
     anything is allocated; send_capacity at the scoreboard's limit is
     taken and one more is refused.
   Translation regenerated with no axiom; cargo fmt, clippy -D warnings
   (--no-deps, all targets), cargo test (23 pass), `aeneas --check` clean;
   the whole Lean package builds.
76. A third Rust finding, confirmed and fixed (round 13's last commit):
   `Tcp::new` allocates the gather ring with `c.send_capacity as usize`. On
   a 32-bit target (Aeneas's Usize is abstract: 32 or 64 bits) a
   send_capacity of 2^32 or more (valid allowed up to 2^40) truncated, the
   ring was shorter than the send buffer, `Body.gather` could not hold, and
   Ranges::push would refuse writes the spec takes. `valid_storage` now
   refuses `c.send_capacity > usize::MAX as u64`; `StorageOk` and `Sized`
   carry `send_capacity ≤ Usize.max`. Not testable on the 64-bit host (the
   guard is always false there); the proofs cover both widths.
   Translation regenerated with no axiom; clippy, test, fmt, aeneas
   --check clean; the whole package builds (5180 jobs).
77. Local gate on 606b203c0f (record verify-runs/1795044885328876233.json,
   naming this worktree and commit): the translations passed and Lake
   startup failed ("Lake did not complete its protocol", during mathlib's
   post-update hooks), with the kernel OOM killer in the build slice at
   15:35:33: the same infrastructure failure as rounds 5 to 12, before any
   TCP file was checked. `lake build --wfail` of the whole package passes
   at every commit of this round. The coordinator needs to gate this tip.

Round 14 (the chain's round 12; Fable check of round 13's statements, four
findings, all handled first, in this order: 4, 3, 2 and 1 together). Astra
findings: every one in reviews-62b/findings/rebuild-engine-tcp.md already
had a verdict (list below the field table); nothing new. Main is still
64c137f81d (no merge needed). Rust and the translation unchanged
(`cargo xtask aeneas engine-tcp --check`: unchanged).
78. Fable finding 4 (no `Keyed` family behind `world_for`): fixed in
   4efd3f6455, WorldWitness.lean. `keyEngine` (an entropy model that draws
   the ISN key at creation; `keyEngine_separate`: EntropySpec.Separate),
   `keyedSource seed` (F() = EntropySpec.isnHash over isnGenerator under the
   key drawn from seed, reading the pair back from SocketPair.key;
   `pair_key_inj`: the key is injective, RFC 9293 3.4.1), `keyedSource_keyed :
   IssSource.Keyed keyEngine keyedSource`, and `keyed_world : ∃ E srcOf,
   IssSource.Keyed E srcOf ∧ ∀ seed pair, ∃ W, W.source = srcOf seed ∧ W.pair
   = pair`. (TcpProtoSpec's exIsnEngine is private, so the lane has its own
   copy.)
79. Fable finding 3 (the refusal side stated only for `valid`; nothing about
   `Tcp.new`): fixed in 34d68a284c, Starts.lean. `starts W SLOTS .. DEFER c sv
   (serves : W.Serves sv)`: (Accepts → ∃ s, Tcp.new .. W.asRef W.asMut W.clone
   W.services c sv = ok (some s) ∧ Rel W s (startOf W IPQ USERQ SENT c) ∧
   (shell W.source engineReserve (startOf ..)).init (startOf ..)) ∧ (¬ Accepts
   → Tcp.new .. = ok none). `Accepts` is exactly the right-hand side of
   config_iff (ValidConfig, Allowed, Engine.Sized engineReserve, Sized).
   Pieces: `rtt_config_some` (TcpConfig.new's second refusal never happens
   under RetriesOk, and keeps the four numbers), `rttRel_start`,
   `congestion_new_spec` (the spec's Congestion defaults),
   `receive_base_spec`, `initial_tcb_rel` (initial_tcb is TcpSpec.initial of
   specConfig: every TcbRel line, both recovery branches and every
   rcv_window case), `ranges_new_view`, `sent_new_view`, `board_new_view`,
   `window_new_view` (new then reset at 2^32: spec position 0). Valid.lean's
   header no longer says `valid` is new's only refusal.
80. Fable finding 2 (hand-built witness, no `Inv`, not reachable): the start
   is now reached (f354876bd1, StartWitness.lean): `defaultConfig` is
   Config::default() (`default_eq`, by rfl on the translation),
   `default_accepted` (valid's four predicates at the Rust test sizes),
   `default_accepts`, and `start_rel src pair`: the translated Tcp.new returns
   some s with Rel (plainWorld src pair) s (startOf ..) and that start meets
   `init`, for every source and pair. The minimum fix for the live witness
   is in 5a347ef686: `established_rel` also concludes `∃ start, (shell src
   engineReserve start).Inv a` (Wf with the held keys inside the honored
   window, Fits, Sized, Allowed, clock below horizon); ts_recent and
   last_peer_timestamp are set. OPEN (Fable's "full" fix, a run-reached live
   connection): the established state is still hand-built: its timer table
   is empty with an entry outstanding (RFC 6298 5.1) and its window starts at
   position 0, not 2^32. Closed by the step-8 witness runs (brief "After
   round 3": a run from `start_rel` through the handshake cores to
   ESTABLISHED with text held), which need the event cores.
81. Fable finding 1 (witness sizes `valid` refuses): fixed in 5a347ef686.
   Witness.Engine is Tcp (Slice U8) Unit 2 1 1 64 1 32 32 32 (SLOTS 2, DEFER
   32 = IPQ), and `established_rel` concludes `∃ c, c.send_capacity =
   s.tcb.send_capacity ∧ c.receive_capacity = s.tcb.receive_capacity ∧
   c.batch_reserve = s.batch_reserve ∧ StorageOk c (sizes 0 2 1 1 64 1 32 32
   32)`.
82. #print axioms: keyed_world, starts, start_rel, established_rel: propext,
   Classical.choice, Quot.sound. `lake build --wfail` of the whole package
   (5184 jobs) passes at 5a347ef686.
83. Local gate (engine-tcp-target/xtask.sh verify engines/tcp/verification
   on 5a347ef686, record verify-runs/1795046281247880934.json naming this
   commit): the translations passed (every crate unchanged) and Lake startup
   failed ("Lake did not complete its protocol"); the user journal shows the
   gate's scope at a 16G peak and the kernel OOM killer in
   fictionet-build.slice at 15:58:37: the same infrastructure failure as
   rounds 5 to 13, before any TCP file was checked. The coordinator needs to
   gate this tip.

Round 15 (the chain's round 13; Fable check of round 14's statements, four
findings, handled first in the order given). Astra findings: every one in
reviews-62b/findings/rebuild-engine-tcp.md (file unchanged since 14:56)
already had a verdict (list below the field table); nothing new. Main is
still 64c137f81d (no merge needed).
84. Fable finding 1 (keyEngine made no draw but the ISN key, so Separate
   held with nothing to separate from): fixed in 448b5b4a40,
   WorldWitness.lean. keyEngine is deleted. `engine_drawn`: core's
   `EntropySpec.Satisfiable.engine isnGenerator alg rs` (the engine that
   meets every entropy obligation, `satisfiable`) draws `drawnKey seed`
   (keyAt isnGenerator seed 0) as the ISN key, with core's `separate` for
   `Separate`, for every port algorithm with `rootStart alg ≤
   keystreamLength` and both reset token designs. `keyedSource_keyed` over
   that engine; `keyedSource_iss`: F() is the hash under the key at the
   engine's root stream position 0 in every state it reaches from the seed
   (`reachable_inv .. root_seed`), i.e. the keyed part of core's
   `Satisfiable.iss`. `keyed_world` is stated over that engine with
   Algorithm 1 (`simple_fits`).
85. Fable findings 2 and 3 (start witnessed by the state itself; `c` tied on
   three numbers, StorageOk only): fixed in 47ccbf74ca, RelWitness.lean.
   `Witness.config` is now the TCB's settings (defaults with send 8,
   receive 64, batch reserve 0, ceiling none, ECN off, scaling off, offered
   scale 0); `config_accepts`: `Accepts (plainWorld src pair) 2 1 1 64 1 32
   32 32 config` (through config_iff, all four of valid's parts).
   `established_rel` now concludes `∃ c s a, Accepts .. c ∧ (shell src
   engineReserve (startOf W 32 32 1 c)).init (startOf ..) ∧ Rel W s a ∧ ..
   ∧ SameSettings a.engine.tcb (startOf ..).engine.tcb ∧ ValidConfig
   a.engine.tcb ∧ (shell src engineReserve (startOf W 32 32 1 c)).Inv a`.
   `SameSettings` (every field `initial` copies from the configuration,
   with the RTO's granularity and ceiling) and `SameSettings.validConfig`
   (ValidConfig transfers with equal RTT state) are new.
86. Fable finding 4 (no reachable state with a non-empty field meets Rel):
   OPEN, unchanged in substance. Closed by the brief's step 6
   (`handshake_run`: from `start_rel`, OPEN, the SYN-ACK and the ACK, to
   ESTABLISHED) and step 8's witness runs (a write and a poll, so
   `outstanding ≠ []`, the retransmission row armed, the window based at
   RECEIVE_BASE); then delete or demote `established_rel`.
87. Round 3A, rest (0092eda680, 404823f2eb, 0ceeb7e8aa):
   - `starts_machine` (Starts.lean): `starts` in core's `Machines.Starts`
     form for `fun c => machine W (startOf W IPQ USERQ SENT c)`, `RelOver W`
     and `Accepts`, with the services value `sv` fixed (`W.Serves sv`).
   - Reads.lean: `holds_up`, `holds_down` (HoldsRefines), `up`, `down`
     (SourceRefines, from up_rel/down_rel; ready and skip are core's
     defaults, `Machines.ready_default`), `room_below_spec`,
     `room_above_spec` (RoomRefines), through `spent_spec` (Tcb::spent is
     Engine.Spent under TcbRel), `free_spec` (free is Engine.Free) and
     `output_room_spec` (Engine.Room engineReserve).
   - Rust finding, confirmed and fixed (0ceeb7e8aa): `free` summed four
     usize counts (`ip.len() + deferred_len + batch_reserve + ip`); Rel
     and the machine bound neither the batch reserve nor the sizes against
     usize::MAX, so the translation could fail and RoomRefines (premise:
     the relation only) was unprovable. The sums are now in u128; the
     comparisons are unchanged. Translation regenerated, no axiom; cargo
     fmt, clippy -D warnings (--no-deps, all targets), cargo test (23
     pass), `aeneas --check` unchanged after regeneration.
   - Domain.lean: `default_sized` (Config::default at the test sizes:
     Sized and ValidConfig of the start) and `horizon_years` (horizon /
     (1000*60*60*24*365) = 146235603, the plan's number).
88. #print axioms: keyed_world, established_rel, starts_machine, holds_up,
   holds_down, up, down, spent_spec, free_spec, room_below_spec,
   room_above_spec, default_sized: propext, Classical.choice, Quot.sound at
   most. `lake build --wfail` of the whole package (5194 jobs) passes at
   0ceeb7e8aa.
89. Local gate (engine-tcp-target/xtask.sh verify engines/tcp/verification
   on 0ceeb7e8aa, record verify-runs/1795047353054039927.json naming this
   worktree and commit): translations passed (every crate unchanged), Lake
   startup failed ("Lake did not complete its protocol"); the user journal
   shows the gate's scope at a 16G peak, 'oom-kill', at 16:16:51: the same
   infrastructure failure as rounds 5 to 14, before any TCP file was
   checked. The coordinator needs to gate this tip.

Round 16 (Fable check of round 15: no findings; every Astra finding in
reviews-62b/findings/rebuild-engine-tcp.md already has a verdict below,
so none was new):
90. Rel carries the clock bound (a13c7e3d0a): `Body.clock : t.now <
   horizon`. WakeRefines has the relation as its only premise; the Rust
   clock stops at LAST = horizon - 1 and the machine's at the same place
   (shell_bounded). `starts` (now = 0), `established_rel` (now = 10) and
   `up_rel`/`down_rel` (copied) establish it.
91. Wake.lean (1537c893d9), the seventh part of Machines.Refines:
   - `next_deadline_spec`: Tcp::next_deadline is `TcpSpec.nextDeadline`
     with each deadline as stored (`min d 2^63`). The table answer is the
     heap root, least of its eight rows (`table_up`: core's
     next_deadline_spec, timers_eq_root_cons, nextDeadline_eq_some_iff);
     `rows_eq` reads the eight rows from TcbRel; the user timeout joins
     only when `failure_ready`. Least values are compared by `Up`
     (`up_ext`, `up_foldl`, `up_map_min`, `reorder`).
   - `front_spec` (SentRing::front is the head of ringEntries) and
     `failure_ready_spec` (failure_ready is `failureReady`, through
     SentView).
   - `work_room_spec` (work_room is `Engine.WorkRoom engineReserve`).
   - `wake_spec`: core's `WakeRefines` for the trait instance and
     `machine W start`, premise only `RelOver`.
92. TcpEngineRefines/Shell.lean (9d0f094bbb), Astra TCP-S2 and step 7's
   first statement: `time_spec`: the translated `Tcp::time` is
   `TcpSpec.Clock engineReserve c engineReserve.polls` at `TcpSpec.target
   clock now` and keeps Rel, by `time_loop_spec` (induction on turns
   left: rest, stall, service, out; flag `did || flag`). `advance_rel`
   (Tcb::advance is `TcpSpec.advance` under Rel), `next_least`,
   `next_none`, `last_spec`. The poll itself is the hypothesis
   `PollEvent W ..`, stated as the trunk's poll_event wrapper conclusion
   (Rel, TcpSpec.Mid, Clear, reopenTimeWait = false, WorkRoom, now <=
   target < horizon give poll_event = ok s' with Rel to `enqueue (step ..
   target .poll)`); refines_of_cores discharges it from the poll core.
93. TcpEngineRefines/Trunk.lean (432ff0d5ff), step 5's first statement:
   `BeforeRel` (the fields `finalize` reads before the event: state,
   SND.UNA/NXT/WND, user and persist deadlines as stored, cwnd, the
   queue head through SentRel, the timestamp state) and `before_spec`
   (from any `Body W s t`). `deadline_spec` (Tcb::deadline is the row as
   stored).
94. #print axioms of every round-16 theorem: propext, Classical.choice,
   Quot.sound at most. `lake build --wfail` of the whole package (5200
   jobs) passes at 432ff0d5ff. No Rust change this round.
95. Local gate on 432ff0d5ff (record verify-runs/1795048411132344185.json,
   this worktree and commit): translations unchanged and passed; Lake
   startup failed ("Lake did not complete its protocol"), the same
   infrastructure failure as rounds 5 to 15, before any TCP file was
   checked. The coordinator needs to gate this tip.

Round 17 (task text calls it round 15 of the chain; Fable check of round
16 raised two findings; reviews-62b/findings/rebuild-engine-tcp.md
holds TCP-1 and TCP-2 only, both with verdicts in item 5, so none was new):
96. Fable finding 1 (PollEvent assumed a service branch that may be
   false: it concluded `Rel`, whose `Body.stale` is not inductive, from
   premises without E10). Confirmed by reading: `Rel`, `Mid` and the
   machine's `Inv` carried no `EStamp`. Fixed by strengthening, not
   weakening (4993370498):
   - `TcpEngineSpec/EStamp.lean` (new): `eventSize`, `Side.widenY`,
     `EStamp`, `EStamp.queue`, `EStamp.advance`, `EStamp.queues`, moved
     from ShellStamps.lean.
   - The machine's `Inv` (`TcpEngineSpec/Shell.lean`) ends with
     `EStamp s.engine`. `shell_laws` keeps it: `inv_init` by
     `init_estamp`, `inv_takeBelow`/`inv_takeAbove` by `StepWith.stamp`,
     pulls by `EStamp` not reading the queues. `inv_stamp` projects it.
     ShellStamps.lean now holds only the parts (imports ShellInv);
     `shell_estamp`, `shell_stamped`, `shell_stamps` moved to the end of
     ShellLaws.lean as corollaries of `Inv`.
   - `PollEvent`, `time_loop_spec`, `time_spec` take
     `TcpSpec.EStamp a.engine`; the loop carries it with
     `EStamp.queue mid1.fits`.
   - `established_rel` (RelWitness.lean) meets the new `Inv`:
     `witness_estamp` proves `EStamp` of its hand-built state (record
     (77, 5, 104) above SND.UNA = 100 is the end of entry [100, 104);
     queue chains 100 to 104; SACK [102, 104) in the flight).
   Still open from the finding: `poll_event_spec : PollEvent W ..` and a
   closed `time_spec` with no hypothesis. They need the rest of the
   trunk (step 5) and the poll core (Send fork); see "What remains".
97. Fable finding 2 (BeforeRel.head chose `base`/`text` fresh, so the
   SentRel text conjuncts were free). Fixed (4993370498): `BeforeRel`
   takes `base text`; `before_spec` returns the `base` and `text` of the
   engine's own send buffer and queue (`RangesView W s.ranges base text ∧
   SentView s.sent base text t.outstanding (liveStamps t) ∧ BeforeRel
   base text b t`).
98. Rust (22b75a22f6, 2459215316; no behavior change): `finalize` is
   `advise`, `finish_effects`, `timers`; `advise` reads `head_counts`
   (returns the `HeadCounts` struct: Aeneas left an irreducible match on a
   returned triple). Translation regenerated; fmt, clippy -D warnings,
   cargo test (23), aeneas --check pass.
99. Trunk.lean, step 5 (50713578d2, 2459215316):
   - `finalize_split`: `TcpSpec.finalize before c refresh after effects =
     finalizeRest before c refresh (finishEffects before (advised before
     after) (effects ++ adviceFx before after))`, by unfolding and one
     `append_assoc`. `finalizeRest` copies the rest of `finalize`; its
     `resent` reads the queue after `finishEffects` (the spec rebinds
     `after`), and `finishEffects_outstanding` proves `finishEffects`
     leaves `outstanding` unchanged, so it equals the Rust flag.
   - `push_fx_spec`, `taken_set`, `push_fx_mid`: staging an effect with
     room keeps `Mid` with `fx ++ [effect x]` and the TCB unchanged.
   - `head_counts_spec`: `head_counts` is `TcpSpec.resent t0 t` and the
     two `countOf`s. `advice_mid`, `advise_spec`: from `Mid W s a t fx`
     and `BeforeRel base text b t0`, with `fx.length + 2 ≤ 24`, `advise`
     returns `TcpSpec.resent t0 t` and `Mid W s' a (advised t0 t) (fx ++
     adviceFx t0 t)`. The room premise is discharged by `effects_bound`
     for the core's effects when the wrappers are written.
100. #print axioms of every new theorem: propext, Classical.choice,
   Quot.sound. `lake build --wfail` of the whole package (5202 jobs)
   passes at 2459215316. No sorry, admit or native_decide.
101. Local gate on 2459215316 (record verify-runs/1795050317597969144.json,
   this worktree): translations unchanged and passed; Lake startup failed
   ("Lake did not complete its protocol"), the same infrastructure failure
   as rounds 5 to 16, before any TCP file was checked. The coordinator
   needs to gate this tip.

Round 18 (task text calls it round 16 of the chain; Fable check of round
17 raised two statement findings, handled first; reviews-62b/findings/
rebuild-engine-tcp.md is unchanged since 14:56 and every finding in it
already has a verdict below, so none was new; main is still 64c137f81d,
no merge needed; no Rust change, so the translation is unchanged):
102. Fable finding 1 (Mid carried E10's `stale`, which fails between the
   core and `finishEffects`: SYN-SENT keeps the SYN's record at ISS + 1 =
   SND.UNA after the ACK of its SYN, and the first write or FIN moves
   SND.NXT in the core). Confirmed by reading (`TcpSpec.Stamps.Pending`'s
   `Fresh` case says the same). Fixed in 8767b0510d, by taking `stale`
   out of what `Mid` carries: `Body` no longer has it; `Rel.stale` (over
   `a.engine.tcb`) is a field of `Rel` only. `push_fx_mid`,
   `head_counts_spec`, `advice_mid`, `advise_spec` are restated over the
   new `Mid` (none read `stale`). `Rel.stale` after an event is to be
   recovered after `finish_effects` from `EStamp` (`finishEffects_stamped`),
   in finish_effects_spec / finalize_spec. Every Rel construction
   (starts, up_rel, down_rel, advance_rel, established_rel) proves it.
103. Fable finding 2 (Mid had no place for the segments `hold_acks(false)`
   releases; `room` was false past 22 deferred segments; the docstring's
   claim that `effects_bound` discharges `room` was wrong). Confirmed:
   the Rust stages nothing for a release (it sets `releasing`), while the
   spec puts `released` ahead of the event's effects. Fixed in
   8767b0510d: `Mid W s a t rel fx` with spec effects `rel ++ fx`; `rel =
   releasedFx W s` (the first `releasing` deferred slots as segments);
   `Mid.releasing` (0 or `deferred_len`); `Body.deferred` reads `[]` while
   `releasing > 0` and as before otherwise (`Rel.deferred` gives the old
   form between steps). `advise_spec`'s room premise is over the staged
   part only; it concludes `Mid W s' a (advised t0 t) rel (fx ++
   adviceFx t0 t)`. New spec file `TcpEngineSpec/CoreRoom.lean`:
   `released` (holdAcks' pending), `holdAcks_false`, `arrivalHold`,
   `stepCore_segment`, `releasedBy t c e`, `core_room` (every event's
   effects are `releasedBy t c e` then at most 14 of its own, from
   `stepCore_other` and `receiveSegment_fx`) and `core_room_of` (the
   `fx.length + 2 ≤ 24` the wrappers pass to `advise_spec`). The
   docstring now says this, not `effects_bound`.
104. TcbReads.lean (d5f1b47e33): `wire_spec`, `wire_spos`, `wire_rpos`
   (control::wire is `wireSeq` of the spec position), `advertised_spec`
   (RFC 7323 2.3; receive shift ≤ 14, from `Tcb.Wf`), `window_cap_spec`,
   `timestamp_spec` (RFC 7323 4.1, 5.4; clock below horizon). These are the
   reads `decorate_ack` and `finish_segment` need.
105. Batch.lean (d5f1b47e33), the first event core: `has_syn`,
   `hold_acks_loop1_spec` (the release loop rewrites exactly the first
   `deferred_len` slots), `taken_relabel`, `segment_relabel`,
   `hold_release_mid` (from `Mid W s a t [] fx` with `releasing = 0`,
   `hold_acks(false)` gives `Mid W s' a {t with batchPending := false,
   deferredSegments := []} (released t) fx`: also the release half of a
   segment arrival with `more` clear), and `finish_batch_core`
   (`rules::finish_batch` against `stepCore t c .finishBatch`, with
   `releasedBy`, nothing staged, refresh false).
106. #print axioms of every round-18 theorem: propext, Classical.choice,
   Quot.sound. `lake build --wfail` of the whole package (5208 jobs)
   passes at d5f1b47e33. No sorry, admit or native_decide (`syn_bit` uses
   `decide +kernel` over the 256 octets).
107. Local gate on d5f1b47e33 (engine-tcp-target/xtask.sh verify
   engines/tcp/verification, record verify-runs/1795051485663621441.json
   naming this commit): translations passed; Lake startup failed ("Lake did
   not complete its protocol", during mathlib's post-update hooks); the
   user journal shows the kernel OOM killer in fictionet-build.slice at
   17:25:34. The same infrastructure failure as rounds 5 to 17, before any
   TCP file was checked. The coordinator needs to gate this tip.

Round 19:
108. Fable round-17 finding 1 (no theorem built a `Mid`; the only
   inhabited `Rel` had no deferred segment, so `hold_release_mid` and
   `finish_batch_core` had only run with an empty release). Confirmed.
   Fixed in 1fd295b018: `Rel.mid` (Trunk.lean) gives `Mid W s a
   a.engine.tcb [] []` and `releasing = 0` (the `quiet` premise) from any
   `Rel`. `batch_rel` (new BatchWitness.lean): the established witness
   with the batch open (`batch_pending`) and one deferred data segment
   (`[100, 104)`, ACK and PSH, timestamp option) in slot 0, `deferred_len
   = 1`, and on the spec side `batchPending` and that segment in
   `deferredSegments`; `Rel` is proved for it, then `Rel.mid` and
   `finish_batch_core` run the translated `finish_batch`: `releasing = 1`,
   `releasedBy` has one element, and the spec TCB after the event has no
   batch and no deferred segment. So the `else []` branch of
   `Body.deferred` and `Mid.releasing = Or.inr` are exercised with a
   segment present. The state is hand-built like `established_rel`'s (it
   proves `Rel`, not the machine's `Inv`). The recovery of `Rel.stale`
   after `finish_effects` stays with finish_effects_spec (item 1 below).
109. Astra hourly 17:09 TCP-H1 (the path MTU lookup takes the first
   outstanding entry whose wire start matches, `find?`, and ECN asks
   whether any matching entry is a probe, `any`; `find_start` tried head,
   last, middle and `probe_at` read that one entry). Confirmed: the two
   agree only when the wire starts are distinct, and `valid` admits
   `send_capacity` up to 2^40, so nothing bounded the queue's span below
   2^32. Test `colliding_wire_starts_follow_the_spec` (two entries
   starting at 100 and 100 + 2^32) fails on the old code (find_start gave
   the last entry, not the first) and passes now. Fixed in a5701f01f0 as
   the review suggested, with no spec change and no new invariant:
   `starts_distinct` (the newest entry starts less than 2^32 after the
   oldest) keeps the head/last/middle shortcut (`find_distinct`);
   otherwise `scan_start` (first match in order) and `scan_probe` (any
   matching probe). The common path costs one subtraction and compare.
   This replaces the flight < 2^31 invariant or send-capacity bound that
   round 18 said queue_segment_spec needed: the proof now needs only
   that starts increase along the queue (`SendReach.Chain`, in the
   machine's `Inv` through `EStamp`) for the shortcut branch.
110. Decorate, step 5 (3dfcfe0a55). New spec file
   `TcpEngineSpec/Decorate.lean` (lakefile root; the frozen file is
   unchanged): `decorateHeader`, `decorateStamp`, `decorateAck`,
   `decorateSack`, `decorateFlags`, and `decorate_split` (`decorate` is
   their composition). `TcpEngineRefines/Decorate.lean`: `has_and`,
   `has_rst`, `has_ack`, the segment-view reads (`segment_ack`,
   `segment_rst`, `segment_syn`, `segment_timestamps`), `Raw` (no
   SACK-permitted, no SACK blocks: what a segment is before
   `decorate_sack`), `options_stamp`, `wireTcb` (`finishEffects`'s
   `wireState`: the TCB with the engine's `stamps`/`recent`), and
   `decorate_ack_spec`: the translated `decorate_ack` is `decorateAck
   (wireTcb t stamps recent)` of the segment's view, for a raw segment,
   and it keeps seq, flags, urgent, payload and the SACK fields. `Raw` is
   needed because the view lists options in one fixed order and the spec
   appends the timestamp: they agree while no SACK option precedes it.
   finish_effects_spec must show each staged and released segment is
   `Raw` (they are built without SACK options; only `decorate_sack`
   writes them).
111. #print axioms of every round-19 theorem (Rel.mid, batch_rel,
   decorate_ack_spec): propext, Classical.choice, Quot.sound. `lake build
   --wfail` of the whole package passes at 3dfcfe0a55. Rust: fmt, clippy
   --no-deps -D warnings, 24 tests pass; `cargo xtask aeneas engine-tcp`
   regenerated (send_SentRing_slot.lean only), `--check` unchanged.
112. Local gate on 3dfcfe0a55 (engine-tcp-target/xtask.sh verify
   engines/tcp/verification, record verify-runs/1795052626665012726.json
   naming this commit): translations passed; Lake startup failed ("Lake did
   not complete its protocol", during mathlib's post-update hooks); the
   user journal shows the kernel OOM killer in fictionet-build.slice at
   17:44:39. The same infrastructure failure as rounds 5 to 18, before any
   TCP file was checked. The coordinator needs to gate this tip.

Round 20 (task text calls it round 18 of the chain; Fable check of round
19 raised two findings on BatchWitness.lean, handled first;
reviews-62b/findings/rebuild-engine-tcp.md is unchanged since 17:26 and
every finding in it already has a verdict below, so none was new; main is
still 64c137f81d, no merge needed):
113. Fable round-18 finding 1 (the release `batch_rel` showed rewrote
   nothing: the stored segment already had ack 2 and window 62).
   Confirmed by reading. Fixed in 75e62cac6b: the deferred segment now
   carries the stale ack 0 and window 64, and `batch_rel` pins the released
   segment on both sides: `releasedBy .. .finishBatch = [.segment {segment
   id seg with header := {.. with ack := 2, window := 62}}]` and `taken
   s'.deferred s'.releasing = [segOut]` (`seg` with `2#u32`, `62#u16`), plus
   `seg.ack ≠ 2#u32 ∧ seg.window ≠ 62#u16`. For the engine side,
   `hold_release_mid` and `finish_batch_core` are strengthened (a new
   conjunct, nothing weakened): the released slots are the deferred ones
   mapped by `relabel ack sw w`, with `seq ack = wireSeq RCV.NXT`, `sw =
   min 65535 RCV.WND`, `w = advertised`.
114. Fable round-18 finding 2 (the hand state met only `Rel`, and could not
   be reached: a timestamped deferred segment, and an entry last sent at 5
   for a segment deferred at 10). Confirmed. Fixed now in 75e62cac6b, as
   the finding's "fix now": `batch_rel` concludes `Wf`, `Fits`, `Sized
   engineReserve`, `Allowed`, `EStamp` (`batch_estamp`), `ValidConfig` and
   `SameSettings` against `startOf .. Witness.config`; the deferred segment
   is raw (no option); the entry is the retransmission it stands for
   (`sent_at` 10, `transmissions` 2, `last_sent_at` 10; the record stays the
   first transmission's `(77, 5, 104)`, since the retransmission is not
   decorated yet). The full fix (a reached state: an `Inv` state, one
   `TakeBelow` arrival with `more` set that defers a segment, then
   `finish_batch`) stays open with the step-8 witness runs (Witness runs,
   below).
115. Ring lookups (8e307d0eaf, new TcpEngineRefines/Send/Lookup.lean):
   `slot_spec`, `entry_at`, `get_spec`, `head_at`; the three loops
   (`scan_start_loop_spec`, `distinct_loop_spec`, `scan_probe_loop_spec`)
   as `findIdx?`/`any`; `starts_distinct_spec` and `rise_nodup` (a true
   `starts_distinct` over rising starts makes the wire starts distinct);
   `find_distinct_spec`; `find_start_ring`, `probe_at_ring` for every queue
   whose starts rise; and against the spec through `SentView`:
   `find_start_spec` (`outstanding.findIdx?`), `find_start_entry` (with
   `get`, `outstanding.find?`), `probe_at_spec` (`outstanding.any`).
   `chain_rise`/`side_rise` give the rise from `SendReach.Chain` (in `Inv`
   through `EStamp`). No flight bound and no spec change.
116. decorate_flags (b6adc351fa). Rust: `decorate_flags` kept `let t =
   &self.tcb` across its branches, and Aeneas copied all 98 TCB fields
   through each join as one tuple, which no tactic here would reduce
   (`simp`/`dsimp` make no progress on the 98-way `match`). The ECE choice
   moved to `control::Tcb::ece_bit` and the other reads go through
   `self.tcb` directly; no behavior change, tests pass, no axiom. Many
   other functions in rules.rs (`grep "let t = &self.tcb"`) have the same
   shape; fix each the same way when its proof reaches it. New
   TcpEngineRefines/DecorateFlags.lean: `lift_seq_total` (returns for any
   base below 2^63), `PayloadExact` and `payload_empty_spec`,
   `new_data_spec` (= `TcpSpec.newData`, RFC 3168 6.1.5), `urgent_field_spec`,
   `ece_bit_spec`, the bit writes (`writeFlags_bits` by `decide +kernel`,
   `flags_write`, `flags_tail`, `writeSeg_view`), and `decorate_flags_spec`
   (= `TcpSpec.decorateFlags before t`, only flags and urgent change).
117. queue_segment (8a3feecf13). Rust: the same TCB-borrow fix; the path
   MTU lookup moved to `Tcp::path_limit`. New
   TcpEngineRefines/QueueSegment.lean: `packetOf` (enqueue's step for one
   segment), `path_limit_spec`, `queue_segment_spec` (with a free IP
   place, the request appended is `packetOf W.pair before t (segment
   W.view p)`).
118. New premises these lemmas carry, which the step theorems must
   discharge (step 5 below): `PayloadExact` of every staged, deferred and
   released segment (length fields count the viewed octets: true of every
   segment the engine builds, a range inside its buffer or a short copy);
   send positions below 2^63, and at or above 2^32 for a segment with
   neither SYN nor RST (the engine's ISS is `CYCLE + iss`, so true after
   the first SYN; before it the engine sends only SYN or RST); `pathMtu`
   and every entry's `probeMtu` below 2^32 (`path_mtu_limit` is a u32).
   None is in `Rel` or `Inv` yet: add them as invariants (a position bound
   in `Inv` from `Engine.Spent`'s margins; the MTU bounds from
   `ValidConfig` and the `pathMtu` event's range) rather than as premises
   of the step theorems.
119. #print axioms of every round-20 theorem: propext, Classical.choice,
   Quot.sound. `lake build --wfail` of the whole package passes at
   8a3feecf13 (5220 jobs). Rust: fmt, clippy --no-deps -D warnings, 24
   tests pass; `cargo xtask aeneas engine-tcp --check` unchanged.
121. SACK reporting, first piece (new TcpEngineRefines/Report.lean):
   `addBlock` and `addBlock_fold` (adding blocks one at a time, each
   unless the list holds `count` or four or the block, is `eraseDups` then
   `take count`, for `count ≤ 4`: the shape of `TcpSpec.reportBlocks`), and
   `add_block_loop_spec`/`add_block_spec` (the translated `add_block` is
   `addBlock` on the first `len` places). Pair matches of the translation
   (`let (i1, i2) := (a1, a2)`) do not reduce under `simp`/`dsimp`; a
   `show` of the reduced goal does (defeq). `lake build --wfail` passes
   (5222 jobs); axioms propext, Classical.choice, Quot.sound.
120. Local gate on 8a3feecf13 (engine-tcp-target/xtask.sh verify
   engines/tcp/verification, record verify-runs/1795054904015823232.json
   naming this commit and worktree): translations passed; Lake startup
   failed ("Lake did not complete its protocol"); the user journal shows
   the kernel OOM killer in fictionet-build.slice at 18:22:26. The same
   infrastructure failure as rounds 5 to 19, before any TCP file was
   checked. The coordinator needs to gate this tip.

Field table (round 2's "Done when"): every field of `control.Tcb` and of
`Tcp`, and the line of `Rel` that covers it.

control.Tcb (all in `Rel.body.tcb : TcbRel`, field of the same name unless
stated): snd_una sndUna; snd_next sndNext; rcv_next rcvNext (also
`body.window.next`); now now; snd_window sndWindow; rcv_window rcvWindow;
max_rcv_right maxRcvRight; last_ack_sent lastAckSent; snd_wl1 sndWl1;
snd_wl2 sndWl2; congestion congestion; state state; passive passive;
scaling scaling; timestamps_active timestampsActive; sack_peer sackPeer;
ecn_active ecnActive; batch_pending batchPending; peer_fin peerFin;
end_sent endSent; close_queued closeQueued; syn_retransmitted
synRetransmitted; send_scale sendScale; receive_scale receiveScale; iss
iss; max_window maxWindow; peer_mss peerMss; snd_up sndUp; rcv_up rcvUp;
held_fin heldFin; fin_seq finSeq; delivered delivered; last_sent_at
lastSentAt; user_deadline userDeadline; timers table, pending,
application, timeWait, retransmit, ackDue, probe, override, keep;
probe_interval probeInterval; unacked_bytes unackedBytes;
unacked_segments unackedSegments; timing timing; challenge_start
challengeStart; challenge_count challengeCount; rtt rtt (RttRel);
rtt_config rtt (RttRel: valid, granularity, minimum, maximum) and
rttInitial; ceiling rtt (RttRel.ceiling); ts_recent tsRecent;
last_peer_timestamp lastPeerTimestamp; ts_last_sent tsLastSent;
ts_clock_start tsClockStart; echo_ce echoCe; cwr_pending cwrPending;
congestion_end congestionEnd; ecn_blocked_until ecnBlocked; sack_trigger
sackTrigger; sack_history and sack_history_len sackHistory,
sackHistoryLen; keep_probes keepProbes; last_received lastReceived;
quiet_until quietUntil; source_route sourceRoute; nagle; hold_window
holdWindow; keep_alive keepAlive; report_errors reportErrors;
report_delivery reportDelivery; route_from_user routeFromUser;
byte_counting byteCounting; ipv6; scale_enabled scaleEnabled;
timestamps_enabled timestampsEnabled; ecn_enabled ecnEnabled;
sack_enabled sackEnabled; ack_mitigation ackMitigation; diffserv; ttl;
offered_scale offeredScale; override_timeout overrideTimeout; r1; r2;
r2_syn r2Syn; challenge_limit challengeLimit; challenge_interval
challengeInterval; send_capacity sendCapacity; receive_capacity
receiveCapacity; delivery_limit deliveryLimit; local_mss localMss; mms_r
mmsR; send_fraction sendFraction; receive_fraction receiveFraction;
timer_slack timerSlack; initial_rto initialRto; path_mtu pathMtu;
ts_offset tsOffset; keep_idle keepIdle; keep_interval keepInterval;
keep_limit keepLimit.
Not related, on purpose: rtt.backoffs (the spec has no back-off count;
it is read only by core's `clear`, and the engine's clearRtt choice is
fixed false, E12).

Tcp: tcb `body.tcb`; unsent `body.send` (count and the text's tail);
sent `body.send` (SentView); ranges `body.send` (RangesView); window
`body.window`; peer `body.board`; ip `outlets.ip`; user `outlets.user`;
fx and fx_len `idle` (Rel) and `staged` (Mid); deferred and deferred_len
`body.deferred`, `body.deferredLen`, `body.deferredFull`; releasing
`idle`; retained_syn `body.retained`; services `frame.serves`; choice
`frame.choice`; batch_reserve `frame.batchReserve`; owed `owed`.
Spec fields with no engine field: sentCapacity `body.sentCapacity` (=
SENT); ipOptionOctets `body.options`; tsHistory `body.send` (liveStamps)
and `body.stale`; peerSacks `body.board`; held and ready `body.window`;
outstanding `body.send`; Engine.pair `frame.pair`; ipCapacity,
userCapacity, batchReserve `frame`; previousTimeWait: none by `Inv`
(enqueue_noReopen), not in Rel.

Review findings (reviews-62b/findings/rebuild-engine-tcp.md):
- TCP-S1 (speed review: prove the reserve per event, then the clock loop
  by induction): confirmed as guidance and done this round: effects_bound
  per event (Effects.lean) and clock_free by induction on polls left.
  "Push-by-push" space for push_fx and deferred writes is a Rust-side
  fact: it comes with R (each push is one effect of the counted list).
- TCP-S2 (compose shell_progress with a translated clock/settle theorem):
  confirmed as guidance (shell_laws, shell_sound and shell_clock are now
  proved, round 9); the translated half is round 3 (Reads, the time loop against
  Clock) after Rel.
- TCP-S3 (a middle-of-event relation and one finalize/enqueue lifting
  theorem): confirmed as guidance for round 2 and the trunk.
- TCP-1, TCP-2: confirmed and fixed in round 3 (c4a72d27be), item 5.
- TCP-D1 (must-fix; reserves vs per-push maxima): confirmed. Round 7: the
  reserves are now two (IP_RESERVE/USER_RESERVE for an input,
  IP_WORK/USER_WORK for own work) with POLLS polls ahead of the input, and
  Engine.Room/WorkRoom state them. Round 8: effects_bound, work_bound,
  room_fits, work_fits, clock_keeps_room, and the finishBatch-then-event
  case (finishBatch_bound, takeBelow_fits) are proved; the numbers are 8/8
  and 4/4 as the Rust has them. Spec side closed; the Rust push-by-push
  half comes with R.
- TCP-D2 (must-fix; clock and scheduling): confirmed; the Rust half is
  fixed in round 7 (e5adbfb2fd). Both entry points now run room, clock,
  takes, settle in the same order; a blocked timer is no step (the clock
  stays, Clock.stall), which the spec's TimerAdvance.blocked does not
  match: the machine spec (Shell.lean) replaces it, as the plan's E2 says.
  Closed in round 9: shell_sound maps rest, stall and service to ticks
  or no step, and shell_clock states when the clock follows (item 44).
- TCP-D3 (should-fix; ordering): confirmed as guidance; the plan's order
  (shell, relation, constructor, handshake) is followed.
- Byte-stream audit, timers: rejected as stated (round 6). The Rust/spec
  clock difference it surfaced is S5/E2, handled by the machine spec.
- Byte-stream audit, output capacity 0: confirmed for the spec; Engine.Sized
  with room_blocked and drained_room (Room.lean) is the fix; it enters the
  machine's init and Inv in Shell.lean.
- Byte-stream audit, challenge ACKs: rejected (round 6); the plan's E13
  agrees.
- TCP-H1 (hourly review 13:18; RTT against core's finite model):
  confirmed and done in round 11 (item 60). RttRel uses core's equalities
  (tcp_observe_spec, tcp_expire_spec, tcp_begin_data_spec); the two SYN
  bits agree while the handshake is open (RttRel.shortSyn, synPending),
  and handshake_rel discharges the phase change when begin_data clears
  core's bit. The 2^64 clamp is in RttRel.rto, the 2^63 clamp of
  Tcb::rto() in `stored`, and stored_due shows a stored deadline is due
  exactly when the spec's is below the horizon. The uncapped ceiling is a
  case of backoff_rel. Still to do, in the cores: every other place that
  compares the RTO (retry_below, the probe interval set to the RTO) must
  give the spec's answer below the horizon; each event core states it.
- TCP-H2 (move to the finite RTT and stored deadlines): confirmed as
  guidance and done in round 11 (items 58 and 60).
- TCP-H1 (hourly review 17:09; first-match MTU vs any-match ECN wire-start
  lookups): confirmed by test and fixed in round 19 (item 109, a5701f01f0).
- CROSS-H1 (hourly review 17:09; export the input sequence and call
  equations in the witness conclusion): confirmed as guidance for the
  step-6 `handshake_run` and the step-8 witness runs; `start_rel` already
  exports `Tcp::new`'s call.
- CROSS-H1 (coverage premises in closing theorems): confirmed as
  guidance. TCP has no closing theorem yet; Rel and the machine's Inv
  carry no coverage premise. Keep it so when the reachable-run theorem
  is written (step 8).
- CROSS-H2 (prove one observation through a state-changing step early):
  confirmed and done in round 11 (item 63: up_rel and down_rel lift
  Outlets.lean's drains to Rel, naming the new head and the state after
  the pull).
- Round 20: the file is unchanged since 17:26 (last section: the 17:09
  hourly review), so no finding is new. TCP-H1 17:09's proof route is now
  done in full (item 115: the lookups proved for every chained queue).

## Owner decisions (made 2026-11-18, crm/ideas/lane-decisions-20261118.md)

- Decision 3 (TCP room): option A. Engine.Room and the machine go in new
  files under TcpEngineSpec/ (Room.lean, Shell.lean, ShellLaws.lean), not
  in TcpEngineSpec.lean, which is frozen once check 5 lands.
- Decision 1 (machine limits as an explicit hypothesis on the run, fail
  closed past them): the clock stops at LAST; Spent refuses input;
  shell_clock and shell_bounded state it. Shape.room (start + 2N < 2^64)
  is a relation invariant for Rel (in WindowView.shape).
- Decision 4 (receive with no copy): after the top theorem.
- Decision 12 (lints): new code within 70 lines and seven arguments;
  strict lints after the top theorem.

## Waiting on the coordinator

- Check 5 on main (L4). This branch already merged the check 5 tip
  667297770f (item 57); when main takes it, merge main.
- A gate of this tip. The lane may not use the Mac; local gates have been
  OOM-killed at Lake startup since round 5.

## What remains, in the brief's order

Round 1B (the machine spec): finished. Round 2 (the relation): written, in
the build, inhabited at the machine's start by a run of the translated
`Tcp::new` (`start_rel`) and at a hand-built live connection from an
accepted configuration that meets that start's `Inv`, E10 included
(`established_rel`). Round 3A (plan step 4): finished in round 16.
`starts_machine`, both HoldsRefines, both SourceRefines, both
RoomRefines, `wake_spec` (WakeRefines), `next_deadline_spec` and
Domain.lean are proved. Step 7's `time_spec` (the clock loop against
`Clock`, TCP-S2) is proved over the hypothesis `PollEvent`, which takes
E10 (`EStamp`, in the machine's `Inv`; Fable round-16 finding 1).
Step 5 has `before_spec`, `finalize_split`, `advise_spec` (over the
round-18 `Mid` with `rel`), the TCB reads (TcbReads.lean) and
`core_room`. The first event core, `finish_batch_core`, is proved
(Batch.lean), and `hold_release_mid` is the release half of every
segment arrival with `more` clear. `Rel.mid` starts every event (round
19), and `batch_rel` runs `finish_batch_core` with a deferred segment.
`decorate_split` and `decorate_ack_spec` are done (Decorate.lean, both
files). Round 20 added the ring lookups (Send/Lookup.lean),
`decorate_flags_spec` (DecorateFlags.lean) and `queue_segment_spec`
(QueueSegment.lean). Next, in order:

1. Step 5, the trunk (TcpEngineRefines/Trunk.lean, Decorate.lean).
   `finalize` is `advise` (done), `finish_effects`, `timers`
   (`finalize_split`):
   - `decorate_sack_spec` against `TcpSpec.decorateSack`. It needs
     `report_blocks` = `reportBlocks` over the window: `report_budget` =
     `count` (fix its `let t = &self.tcb` first, item 116), `held_limit`,
     `add_block` (done, item 121: `add_block_spec` with `addBlock_fold`;
     the engine's blocks are receive positions, spec + 2^32, so map them
     through the injective shift before `eraseDups`), `history_block`, and the window loops `run_from`, `run_end`,
     `run_at`, `run_start` against the held runs, with the spec's
     `heldBlocks_runs` (HeldBlocks.lean: `heldBlocks` is the increasing
     list of maximal runs). The loops are word-at-a-time like
     `starts_loop_spec`/`take_run_loop_spec` (Runs.lean, Drain.lean); the
     Receive fork's files hold the bitmap view.
   - `decorate_spec` from `decorate_ack_spec`, `decorate_sack_spec`,
     `decorate_flags_spec` and `decorate_split`, then `finish_segment_spec`
     (`decorate` with the wire state, then the recorded fields:
     Last.ACK.sent, max right edge, the entry's timestamp by
     `find_holding` = `entryEnd`, ts_clock_start, sack_history,
     cwr_pending).
   - Before `finish_effects_spec`: the invariants of item 118
     (`PayloadExact` of every staged/deferred segment, in `Mid`/`Body`
     next to the segments; the send-position bound in `Inv`; the MTU
     bounds), so the step theorems carry no extra premise.
   - `finish_effects_spec`, from `Mid W s a t rel fx`: the Rust queues
     the `releasing` deferred slots first (`rel`), then the staged `fx`,
     decorating and queueing each in one pass; the spec runs
     `finishEffects` on `rel ++ fx`, then `finalizeRest`, then the
     `enqueue` fold. Show `timers` changes nothing `enqueue` reads
     (`outstanding`, `ecnActive`, `pathMtu`, `diffserv`, `ttl`,
     `sourceRoute`, `sndWindow`, `sndNext`), under `room_fits`. The
     Rust's piggyback flag starts true when `releasing > 0`: check it
     against the spec's `piggyback` over `rel ++ fx` (released segments
     carry an ACK and are not bare, by holdAcks' filter). After it,
     recover `Rel.stale` from `EStamp` (`finishEffects_stamped`; Fable
     round-17 finding 1's last part), and `deferred_len = 0`,
     `releasing = 0` give `Body.deferred` in its between-steps form.
   - `timers_spec` (is `finalizeRest`, every deadline through `stored`;
     its `resent` is the Rust flag by `finishEffects_outstanding`);
   - then `finalize_spec` from the three, and the wrappers
     `command_event_spec`, `below_event_spec`, `poll_event_spec` (its
     conclusion is `PollEvent`'s), `dispatch_event_spec`,
     `deliver_event_spec`, `finish_batch_event_spec`, each over a
     `CommandCore`/`BelowCore`/own-event hypothesis that takes `Mid W s a
     t [] []` (releasing 0) to `Mid W s' a t' rel fx` with `stepCore t c
     e = (t', rel ++ fx, refresh)` and `rel = releasedBy t c e`; then
     `core_room_of` gives `advise_spec`'s room. `finish_batch_core`
     already has this form. Accept: the wrapper instantiated with
     `passiveOpen` and `status` with no hypothesis left, and
     `finish_batch_event_spec` from `finish_batch_core`. Then prove
     `poll_event_spec : PollEvent W ..` from the poll core and state
     `time_spec` closed (Fable round-16 finding 1's remaining part).
2. Step 7, the rest of the shell (TcpEngineRefines/Shell.lean):
   `settle_spec` (is `TcpSpec.Settle`; needs reads `dispatch_count` =
   `ownCount`, `dispatch_would` = `ownWould`, `deliverable` =
   `Deliverable`, `fin_ready` = `finReady`, the quiet test, and the owed
   computation), the two `step_loop_spec`s, then `refines_of_cores`.
   `time_spec` is done.
3. Fable finding 3 of round 10 (retryBelow in the frozen file): waiting on
   the coordinator (item 65). `valid_retries_spec` already uses
   `retry_below_spec`, so nothing on this side changes when it lands.
4. The byte-stream promise (the text given up is the peer's in-order
   stream): needs the receive-stream invariant; not stated.
5. E10 for the machine is in `Inv` (item 96; `shell_stamps` its run
   form, item 70): every step theorem gets `Rel.stale` and
   `SentView.stamps`' left-to-right half for the state after the event
   from it (`Mid` no longer carries `stale`, item 102).
6. Round 3B: the three forks (Receive, Send, Board and RTT), each against
   the views of round 2. The Send fork also proves the rest of Astra 14:41
   TCP-H1 (item 73: the gather ring's length framed through
   push/release/reset, and a write that passes the guard fits;
   `ranges_new_view` gives the length at the start). The RTT fork's three
   RttRel cases and retry_below_spec are done.
7. Step 6 (handshake_run), the other 29 cores in the forks, the top
   theorem and the witness runs (step 8).

Witness runs ("the witness run does nothing" findings): one open, Fable
round-12 finding 2's full fix (item 80) and round-13 finding 4 (item 86),
the same item: a live connection reached by a run from `start_rel`
(outstanding ≠ [], retransmit row armed, ts_recent set, window positions at
2^32 and above), closed by the step-6 `handshake_run` and the step-8 witness
runs once the handshake and data cores exist; then delete or demote
`established_rel`. Fable round 17's witness finding (finding 1, a `Mid`
with a deferred segment) is closed by `batch_rel` (item 108); it is a
hand-built state too, so `batch_rel` goes with `established_rel` when the
step-8 runs replace them: a run that ends a batch with a deferred segment
(two arrivals of one batch, the first answered with data) should then
reach the same release. Fable round 18's two findings on `batch_rel`
(items 113, 114): the release now rewrites a stale ack and window, and the
state meets the between-inputs part of `Inv`; the reached form (an `Inv`
state, one `TakeBelow` arrival with `more` set that defers a data or ACK
segment, then `finish_batch`) is open and is closed by the same step-8 run,
once the arrival core is proved.

Count at the end of round 20: unchanged from round 19 below (the round's
new theorems are trunk pieces: lookups, decorate_flags, queue_segment).
Count at the end of round 19: parts of Machines.Refines proved 7 of 9 (up,
down, roomBelow, roomAbove, holdsUp, holdsDown, wake), plus the constructor
`Machines.Starts` (`starts_machine`); left: the two steps (below, above),
which need the trunk, settle, the step loops and the cores. Event cores
proved 1 of 30 (`finish_batch_core`, the core of `.finishBatch`); its
step theorem waits for `finalize_spec`. Witness runs built: 0 machine runs
(the start is reached by `start_rel`, a run of `Tcp::new` only;
`batch_rel` runs the translated `finish_batch` once on a hand-built
state).

Do not spend time on (brief): receive-window bitmap work (stopped;
Retain.lean is committed and builds), benchmarks, receive with no copy,
performance rewrites, TcpHeldEquivalence, TcpEngineSerialEquivalence,
host-level theorems, liveness under fairness.

The strict lints (reviews-62b README) apply once main contains
rebuild/lints; at round 12 it does not.

## Not changed (report only)

DNS decision 6 (the draw slot) is not ours.

## Proof technique notes
- A translated `let (o, back) ← index_mut ..; match o with ..` does not
  reduce after `simp only [hm, bind_ok]`, and a lemma stating the same
  `match` cannot be rewritten into it (each `match` is its own matcher
  constant). Use `Eq.trans ?_ ih_result`, then `show` the reduced form
  (defeq), then `cases o` and `simp` (Batch.lean, hold_acks_loop1_spec).
- `TcpSpec.Tick` hides `Nat`'s order from omega: restate a clock bound as
  `@LT.lt Nat instLTNat t.now ..` first (TcbReads.timestamp_spec).
- A multi-line `{ s with .. }` inside `refine ⟨.., ?_⟩` does not parse:
  keep it on one line.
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
- An Engine literal in an example: `Engine.mk pair {} [] [] none ip user reserve`
  (the `{ pair, tcb := {}, ... }` form did not parse across lines).
- A structure instance split across lines needs every continuation line indented past
  the column of its `{`; otherwise "unexpected identifier; expected '}'". Put one field per
  line under the brace, or bind the inner value with `let` first.

## Known engine limits
- Timer polls run only with work room and short of work_spent; otherwise
  the clock waits (no step), and the wake is None until a pull.
- At most POLLS = 4 timers are polled per step; a fifth due timer wakes
  at Time(0) for the next step.
- The engine is about 60 KB by value with the test parameters (the queues:
  IPQ IpOutputs, DEFER Segments, SENT entries, FX effects). The window is no
  longer inline.
- The gather ring is send_capacity octets, allocated in new. Text cut from
  it is copied out per transmission (one copy in, one copy per send).
- Ranges::push's Err (gather ring full) is unreachable while the ranges
  retain at most unsent + flight <= send_capacity; prove it with R.

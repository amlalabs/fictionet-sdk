# TCP engine lane: handoff (2026-11-18, round 3)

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
The brief is crm/ideas/rust-engines-review-fable-20261118.md ("## TCP" plus the
addendum, which overrides it), with its header rules and cross-engine findings.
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

## What remains, in order

1. Rust first, still open (do before any proof over rules.rs; they change
   the translation):
   - sampled and echoed still scan the bitmap; small_writes still costs
     about 6350 engine instructions per one-octet write (profile it: sent
     ring lookups, the gather copy-out through Services::buffer).
   - item 5 plus decision 4, second half: Effect.data's backing any value
     within limits (spec: `deliver` emits `.data ⟨bytes, bytes.length⟩`;
     ByteStream.Service.Range), then pass in-order text through with no copy
     when nothing is ready. Needs a spec choice for the backing (or the
     relation comparing effects up to backing within a stated bound) and a
     Window that can hold one shared arrival range as its ready text.
     Design notes for it: the spec's `deliver` is its own event (`.deliver`),
     not part of the receive step, so pass-through means the Window holds
     the arrival's shared range as ready text until the user takes it. The
     spec's ready text is a byte list and ReceiveMemory charges the
     delivered payload by length; a shared range's backing is the whole
     arrival buffer. So the spec change touches Effect.data's backing
     (deliver, OwnedReceive.readyRange and delivered_range_bound, which now
     states backing = length) and the receive memory charge. Settle the
     backing choice (a Choice field or a backing kept with the ready text)
     before writing Rust.
2. (Done: see Done item 4.)
3. Rust floor: retain, append and drain return normally under WindowFits
   and HeldWf (no index out of range, no overwrite of ready text). Positions
   are p + 2^32 on the receive side (RECEIVE_BASE).
4. The relation R in one file (top-down, addendum item 3): Tcb scalars
   (receive positions = spec + 2^32, send side identity, deadlines =
   TimerTable rows saturated at 2^63), unsent/outstanding (Ranges + SentRing,
   with sentCapacity = SENT), ready/held (Window: bit w p and bytes[p % N]
   as a finite map), peerSacks (Scoreboard as the union), tsHistory
   (Sent.ts), deferred segments, queues (done: Outlets), Segment/Options/
   Payload meaning. Then Starts (Tcp::new vs TcpSpec.initial), then one
   whole event end to end (the handshake segments) before more lemmas.
   After R is committed, split the receive path, the send path and timers,
   and events across forks.
5. Lemmas in dependency order (brief list): Window against the map view;
   Ranges, SentRing (now with the text count: text = number of entries with
   len > 0, and find_start's oldest/newest shortcut needs distinct starts),
   Scoreboard; Tcb helpers and deadlines; receive path; send path; finalize,
   finish_effects, command_core; one theorem per event as an EngineStep;
   Spec.ofTransitions, StepRefines, RoomRefines, WakeRefines, Starts, and a
   Rust-level no-deadlock theorem. Each step theorem two-sided (taken gives a
   spec step; not taken gives no enabled spec step, state unchanged).
6. Liveness (addendum item 4): timer polls and wake_at stop while the
   output queues are full; prove the stack re-steps after a drain.
7. Spec counts: effects (24 = FX), IP outputs, user outputs, sent entries;
   batch_clear; engine_progress restated with sentCapacity. Every
   `let _ = push(..)` paired with a count lemma (push_fx, deferred).
8. Witness runs through the step theorems and the real codec: both
   handshakes, 3000 octets with a drop and timeout retransmit, out-of-order
   plus SACK plus three duplicate ACKs, zero window probe and reopen, close
   both ways through TIME-WAIT, in-window RST and challenge ACK, a full sent
   ring then an ACK.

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

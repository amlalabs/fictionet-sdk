# TCP engine lane: handoff (2026-11-18, round 3)

Branch rebuild/engine-tcp (worktree .fictionet-comp-work/engine-tcp).
Target dir: .fictionet-comp-work/engine-tcp-target.
Lean builds: engine-tcp-target/lake.sh [module] (20G scope, --wfail).
Bench: engine-tcp-target/bench.sh <worktree> <label> (perf stat, instructions per
iteration by difference of 2000 and 12000 iterations).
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

## What remains, in order

1. Rust first, still open (do before any proof over rules.rs; they change
   the translation):
   - item 2 rest: payload_limit/report_count rescans the held bitmap (up to
     4 run_from per call, about six calls per event when text is held). Keep
     the count of held runs up to 4 in Window, updated by the operations that
     change held bits, or cache per event. sampled and echoed still scan.
   - item 3: a fixed gather buffer in place of Ranges::merge_newest (it
     recopies a growing range on every write once the slots are full).
   - item 5 plus decision 4, second half: Effect.data's backing any value
     within limits (spec: `deliver` emits `.data ⟨bytes, bytes.length⟩`;
     ByteStream.Service.Range), then pass in-order text through with no copy
     when nothing is ready. Needs a spec choice for the backing (or the
     relation comparing effects up to backing within a stated bound) and a
     Window that can hold one shared arrival range as its ready text.
   - Measure segment, stream, a 30-held-runs loss workload and 1-octet
     writes before and after (the before tree is b363f12c31^ for the
     deadlock, 07667e9346 for the layout changes). The divan pattern and the
     shared bench-support crate are now on main (merged 4d4f8eb6c6; see
     core/benches): move engines/tcp/benches/engine.rs onto it.
     Round 3 measurement (perf, instructions per iteration, driver included):
     segment 12458 before and after, stream 59819 before, 59818 after; the
     changes touch loss and held-text paths that these workloads do not use.
2. Window invariant through the whole step (addendum item 2). Still to
   prove: receiveUrgent (no receive fields), receiveData's primed filter
   (sublist), takeFin (needs "RCV.NXT is not held" after receiveText's
   drain, which needs the heldFin bound: heldFin = some f -> every held
   position < f; add it to HeldWf), receiveFin, startSyn/negotiate (states
   before ESTABLISHED have ready = [] and held = []; add that), flush and
   returnToListen, and the maxRcvRight update in finishEffects (line about
   2205): the right edge a queued or deferred segment advertises is at most
   the buffer end RCV.NXT - ready + receiveCapacity at the time it was
   rendered, and the buffer end only grows; this needs an invariant on
   deferredSegments and on queued segments. Then window_fits/held_wf
   preserved by step, and the same through EngineStep.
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

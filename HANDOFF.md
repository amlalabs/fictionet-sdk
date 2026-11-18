# TCP engine lane: handoff (2026-11-18, round 2)

Branch rebuild/engine-tcp (worktree .fictionet-comp-work/engine-tcp), main 769771ef41 merged.
Target dir: .fictionet-comp-work/engine-tcp-target.
Lean builds: engine-tcp-target/lake.sh [module] (flock lean-slot-b + 20G scope, --wfail).
Note: `cargo clippy -p fictionet-engine-tcp -- -D warnings` fails in fictionet-core (34 lints,
not touched here); use `--no-deps` to lint the engine, which is clean.

## Built
- engines/tcp: the whole TcpSpec.step (stepCore, finalize, finishEffects/decorate, enqueue) and
  the EngineStep queues, function by function with the spec's names (src/rules.rs).
- Translates with no axioms; FictionetEngineTcp builds with --wfail.
- Round 2: merged main. The serial arithmetic moved to core (SerialArithmetic). lt32,
  olderTimestamp and liftSeq proofs now go through TcpProtoSpec.SerialEquivalence.lt32_eq and
  TcpSpec.SerialEquivalence.{olderTimestamp_eq, liftSeq_eq} (old formula = shared one).
- Proved (TcpEngineRefines/*): drainUser/drainIp transitions and both Holds; min/max/sub0/pick,
  initial_window, loss_threshold, chosen_threshold, limited_transmit; new_ack, duplicate_ack,
  congestion_timeout, idle_restart; lt32, le32, older_timestamp (via wrap_diff); ack_action;
  lift_seq (+ liftSeq_shift).
- Round 2, Bits.lean: the receive window's bitmap primitives, for every word:
  trailing_zeros (x % 2^r = 0, bit r set unless r = 64; via the @[step] lemma tz_stage, one
  halving stage), trailing_ones (bits below r set, bit r clear unless 64), mask (testBit i =
  at <= i < at + n, for at < 64 and at + n <= 64; every caller passes offset < 64).
- Examples.lean meets every hypothesis concretely (mask 61 3; trailing_ones 7 = 3).

## What remains, in order
1. Window abstraction (next step): bit w p := testBit held[(p % N)/64] ((p % N) % 64);
   heldMap w p := bytes[p % N] when next <= p < start + N and bit set. Wf: N = 64 WORDS,
   bits only at slots of positions in [next, start + N), held_count = popcount. Relation to
   spec held : List (Int x UInt8) as a finite map with nodup keys, positions shifted by 2^32
   (receive side). Then drain_loop (uses min64_spec, trailing_ones_spec, mask_spec),
   then retain (needs ones = popcount and lowest), append, drop_from, run_from/run_at/run_end,
   skip/reset/clear_held. Spec drain/retainText are order-independent on nodup keys; prove
   that once (lookup-based) rather than tracking list order.
2. The full relation R: Rust Tcp -> TcpSpec.Engine. Pieces: Tcb scalars (receive-side
   positions = spec + 2^32, send side identity, deadlines = TimerTable rows saturated at 2^63),
   unsent/outstanding text (Ranges + SentRing), ready/held (receive::Window), peerSacks
   (Scoreboard as the union of blocks), tsHistory (Sent.ts), deferred segments, queues
   (done: Outlets), meaning of Segment/Options/Payload (canonical option order).
3. Per-function lemmas for send::Ranges (push, release, span), SentRing (acknowledge,
   find_*), Scoreboard.
4. Spec-function lemmas up the call graph: receive_text ... receive_synchronized,
   receive_segment, dispatch, retransmit_head, poll, finalize/finish_effects, command_core.
5. A Machines.Spec for TCP via Spec.ofTransitions over EngineStep (T = event then the engine's
   own finishBatch/dispatch/deliver events; tick = TimerAdvance), with roomBelow/roomAbove =
   the Rust's reservation (output_room) and spent = Tcb::spent; then StepRefines for both
   sides, WakeRefines (wake_at = timerWake for the fixed choice), RoomRefines, and Starts
   (Tcp::new vs TcpSpec.initial with Valid = ValidConfig + storage).
6. Spec issue to raise with the TCP spec owner: Effect.data carries Range with
   backing = length (a copy); the engine copies delivered text into a world buffer of exactly
   that length, so this holds, but no zero-copy receive is possible under the spec as written.

## Proof technique notes
- `repeat` only works on the first goal; use `repeat'`. step* does not split an `if` that
  feeds a tuple bind (`let (n, y) <- if ...`); state that shape as its own @[step] lemma
  with no free variables outside the program (see tz_stage), and step* chains it.
- `simp only [lift, bind_ok]` first removes `lift` binds. Name step results with
  `step as ⟨x, x_post⟩`; a spec's own binder comes in as x✝ (`rename_i`).
- No bv_decide (it uses Lean.ofReduceBool). Bit facts go through Nat.testBit lemmas
  (testBit_mod_two_pow, testBit_shiftLeft, testBit_two_pow_sub_one, testBit_two_pow_sub_succ).

## Known engine limits (not spec deviations, but liveness-relevant)
- Dispatch needs SENT_RESERVE free retransmission descriptors; with SENT < send_capacity + 2
  a peer forcing many one-octet segments can stall sending until ACKs free descriptors.
- Timer polls run only with output room; otherwise the clock waits (valid EngineStep runs,
  events then carry the older clock).

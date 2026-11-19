# Split status (supervisor, iteration 2, 2026-11-18)

The lane runs as a split workflow: forks A (timer liveness), B (handshake), C (higher keys and seal), D (the Rust engine, on `rebuild/engine-quic`), and a supervisor that merges A, B and C, reviews, decides and relays. A separate lane, `rebuild/difftest-quic`, owns the differential tests and paired benchmarks. Board: `.fictionet-comp-work/quic-split/board.md` (read "Supervisor decision, iteration 2" first). Decisions on file: `fictionet/crm/ideas/quic-split-decisions.md` (1 to 16). The section "Split status (supervisor, iteration 1)" below is superseded by this one, and so are the older "Next, in order" list and gate text further down.

## Merged

Lane tip after the merge: `9927cff21f` on `rebuild/quic-complete` = `c7fb4bffc4` + fork A `13a59f4e36` (which holds fork B `41b7afcb97` and main `5a98eb194c`) + fork C `499562deb0`. One conflict, in the quic-conn lakefile; both sides' `lean_lib` lines are kept. No statement changed in the merge and none was dropped. Fork D (`rebuild/engine-quic`, `bea2fe9c46`) is not merged here; it is gated on its own branch. Built locally with `lake build --wfail`, each exit 0: engines/quic-conn/verification, engines/quic-streams/verification, engines/quic-endpoint/verification, specs/tracecheck (its git-ignored `lake-manifest.json` was stale after main added `sshProofs`; it was moved aside to `manifest-backups/` and Lake regenerated it). No `sorryAx` in the build log.

## Gate and local checks

Previous gate: `796ec23a539f992ddb85c77fad49cc1180ccf939` passed on the Mac (xtask exited 0 after 2373 s, `force-all/mac-gate-logs/796ec23a539f992ddb85c77fad49cc1180ccf939.log`). This pass: no Mac gate ran on `9927cff21f9772d9a6e9bf519824232293e93ceb`. `mac-gate.sh` answered at 23:35 "lane gates are off (owner, 2026-11-18): the coordinator merges lane tips into main candidates and gates those on the Mac. Do not retry this gate." (exit 75, `quic-split/sup/gate-9927cff21f9772d9a6e9bf519824232293e93ceb.out`). Not retried. The local checks stand in its place: `lake build --wfail` exit 0 for engines/quic-conn/verification, engines/quic-streams/verification, engines/quic-endpoint/verification and specs/tracecheck at this tip (`quic-split/sup/build-it2.log`, `build-it2-trace.log`). engines/quic-shape/verification was not built here; fork D builds it on `rebuild/engine-quic`. Forks: do not start lane gates; record `lake build --wfail` (and for D `aeneas --check` and `cargo test`) in your reports.

## Proved this iteration

- **A.** `silentRun` and `fullRun` (QuicConnSilentWitness: real runs from `initial` to the idle close at 5001 ms, `Urgent` and `Punctual` at every clock step). `lossyRun` (QuicConnLossyWitness: probe, the ACK of the probe alone, a first RTT sample of 40 ms, the time-threshold loss of Initial 0). `retirement_on_deadline`, `retirement_by_interval`, `closeRun` (QuicConnRetirement). `quiet_numbers_bounded` without the seal-failure term. Decision 6: `Outgoing.number`, `WireElicitingAt`, `Accepted`, `AckArrives`, `WireAcksOneOf`, `arrival_acks`, `packet_settles_wire` (QuicConnWire); `built_leaves`, `packet_settles_by_wire` (QuicConnWireSettle). `retry_pto_anchor`, `retry_pto_after_send` (QuicConnRetryTimer).
- **B.** Decision 5 in `Step.retry`; `retry_cancels_old_probe`, `retry_datagram_initial`, the runs from `c5` and `c6` (QuicConnRetry). `si_size` (the server Initial is 1200 bytes with real PADDING), `hs_size`. `prefix_reachable`, `twoRowStart`, `gAck`, `g11_no_owed` (QuicHandshakePrefix).
- **C.** Decision 3 (`oneAck`, `ack_fill_refused`, `later_owed_not_enabled`). Decision 1 (`seal_failure_closes`, `seal_failure_once`, the run from `c1`). `odd_phase_protected` and `v2_handshake_protected` with the stated plaintext. `QuicConnAckStarve`: a 14-step run where Initial 4 stays owed past `InitialAckBound` under `Urgent` and `Punctual` with no escape, the reason for Decision 2.
- **D (own branch, tip `bea2fe9c46`, not merged here).** `AckRecovery` in the Rust ACK path with `ack_recovery_spec` and a translated witness; paired benchmarks against quinn-proto and quiche. Its Rust does not compile against this tip until `ack_recovery` uses core's typed `Ack` (the difftest lane's first finding).

## Decisions (exact definitions on the board)

1 to 8: see iteration 1 below. Decisions 1, 3, 5 and 6 are landed. Decision 4 is landed on the TLS side (`h3Service`); B has not consumed it yet.

9. Decision 2 stands with a three-point duty frame (`ackShape3`, `ackFor3`, at most 61 bytes). `InitialDutyFrames` and `InitialTokenFits` do not change. The Initial and Handshake ACK theorems lose `ready`. Owner C.
10. `Step.send`'s premises become the structure `SendOk`; `Coalescable` and `Step.sealFailure` (`built`) use it. Owner C, first.
11. `ackStaged` and `unbuild`: a dropped batch, every close and the accepted Retry clear the built datagram and give back the ACK deadlines it held. ACK theorems conclude at `WireAckAt`. Owner C.
12. The wire premise is an input alone (`AckInputAt`); what the engine refuses is a named outcome that carries the packet (`Refused`, `RefusedAt`), and the dropped batch names its packet (`DroppedEliciting`). Owner A.
13. `FreshRow` under both `NewlyAcked` and `RttSample` (RFC 9002 Appendix A.7); a settled row may be freed. Owner A, after D says which packets have a row.
14. `Effect.closed` carries `CloseSource`. Owner B.
15. Live rows for peer-opened streams are reserved before credit is advertised (`RowsReserved`); a retired row is deleted and late frames on its name are ignored (RFC 9000 section 4.5). Owner B.
16. Check 6 stays open; the header line is not written.

## Open must-fix

- A: A1, A2, A3 (quiet bound, `others`, window ending closed); A4 (the `dropDatagram` outcome); A5 (Decision 12); A6 (`lossyRun`'s input packet and its output), A7 (stated bounds); the driver obligations; the `RttSample` binding to core.
- B: B3 (1709 QUIC-H1, the Handshake-probe witness); B4 (the completing run on `h3Service`, the CID suffix, S13); the TLS and main merges.
- C: Decisions 9, 10, 11; C1 (`initial_ack_by`), C2 (installed-key corollary), C3 (with the same-millisecond sample boundary), C4 (sparse CID run), C5 (`QuicConnAckStarve` packets and outputs), C6, C7 (main's varint width).
- D: D1 (compile against the lane tip), the four merged engine changes in the Rust, D2 (`elicitingFits` and the old domain of the ACK statements), the two ACK-delay values, D3 (connection memory 25,536 B inline against quiche's 17,797; main's nonce, varint, `Table`).
- Difftest lane findings of class (a) and (b), as they are posted.

## Findings file

`reviews-62b/findings/rebuild-quic-complete.md`. Closed by this merge: 1834 items 2 and 6 (the buildable-packet half is Decision 10) and item 1 at the theorem level (but A4, A5); 1907 items 1, 3 and 4; supervisor B2; 2107 item 7's fixture half. Decided, not built: 2107 items 1, 2, 3, 7, 9; 2307 items 2, 3, 4, 8. Open: 1441 QUIC-H2 general case, 1709 QUIC-H1, 1834 items 3 to 5 and the positive half of 7, 1907 items 2, 5 and 6, 2107 items 4, 5, 6, 8 and 10, 2307 items 1, 5, 6, 7 and 9, S13.

# Split status (supervisor, iteration 1, 2026-11-18)

The lane runs as a split workflow: forks A (timer liveness), B (handshake), C (higher keys and seal), and a supervisor that merges, reviews, decides and relays. Board: `.fictionet-comp-work/quic-split/board.md` (read "Supervisor decision, iteration 1" first). Decisions on file: `fictionet/crm/ideas/quic-split-decisions.md`. Nothing pushed.

## Merged

Proof tip `796ec23a53` = round 19's `7d074379ab` + fork A `ad6d1264a6` + fork B `d436b3bd4b` (with TLS `rebuild/tls-complete-history` `ba9b3a9eae`) + fork C `07c8019f8e`. No conflicts; the quic-conn lakefile keeps every fork's `lean_lib`. No statement and no engine definition changed in the merge. quic-conn (with engines/tls) builds whole with `lake build --wfail`. quic-endpoint, quic-streams, quic-shape and specs/tracecheck are untouched since `7d074379ab`. Main (5a98eb194c) is not merged yet: fork B does it first in iteration 2.

## Gate

Mac gate started 2026-11-18 20:33 on `796ec23a539f992ddb85c77fad49cc1180ccf939` with engines/quic-conn/verification, engines/quic-endpoint/verification, engines/quic-streams/verification, engines/quic-shape/verification and specs/tracecheck (pid 771955). Not waited for. Result: `force-all/mac-gate-logs/796ec23a539f992ddb85c77fad49cc1180ccf939.log`; the next iteration reads it. Local: quic-conn built whole with `lake build --wfail` (exit 0, 20:33); quic-streams and specs/tracecheck building locally at the time of writing (`quic-split/sup/build2.log`).
The earlier gate on `13adb5e2fd` (round 17) left an empty log and no process: it has no result.

## Proved this iteration

- **A.** `quiet_sends_bounded`, `quiet_numbers_bounded`, `quiet_sends_inventory` (QuicConnQuiet.lean): with no peer packet and no Retry, sends ≤ owed acknowledgments + verdicts + one `sentLimit`. `urgent_no_stuck_pto`, `packet_settles_by_urgent` (QuicConnSettle.lean).
- **B.** QuicHandshakeRun.lean: `flightTrace` (13 engine steps on TLS's `handshakeService` walk), `flight_tls_quiet`, `flight_advances`; `heldFinishedTrace`, `held_finished_not_quiet`; the blockers `handshake_alpn_none`, `handshake_completion_none`, `complete_none_ends`, `server_parameters_refused`, `handshake_parameters_refused`.
- **C.** `initial_ack_by` for the largest processed number (QuicConnInitialAck.lean); `ack_fill_send`, `later_owed_enabled` (a 1200-byte Initial of ACK frames, no PADDING); `beforeRun`/`afterRun` with `before_not_shown`, `after_shown`, `after_sample_first` (QuicConnCongestionWitness.lean); `image_split`, `image_protected`, `send_protected` (QuicConnSeal.lean); `CidInventory`, `BacklogInventory`, `reachable_inventory` and the inspection bounds (QuicConnCidInventory.lean).

## Decisions (exact definitions on the board)

1. A failed seal closes the connection with INTERNAL_ERROR, once. Owner C, then A drops the seal-failure term.
2. Every ACK frame the engine builds covers the oldest ready owed number (`AckOldest`, `Step.send`'s `ackOldest`). Owner C. `initial_ack_by` then loses `top`.
3. At most one ACK frame per packet built (`oneAck`). Owner C.
4. A second TLS walk with `h3` and the two connection ID parameters; `handshakeService` stays as the negative fixture. Requested on the TLS board. B consumes it.
5. An accepted Retry resets recovery and drops the datagram being built. Owner B.
6. The path premise is counted at the UDP output (`Outgoing.number`, `WireElicitingAt`). Owner A.
7. Check 6 stays open; the header line is not written.
8. Witnesses are reached states: the sparse CID example becomes a run. Owner C.

## Open must-fix

- A: A1 (verdicts in the quiet bound), A2 (`others`, mixed spaces), A3 (window ending closed); review 1834 items 1 to 5; `silentRun`, `lossyRun`; the driver obligations; the timer check after Retry.
- B: B1 (padded server Initial), B2 (no clock step at `h9` with the ACK enabled before any `Urgent` use); Decision 5; 1709 QUIC-H1; the positive handshake and the CID suffix (wait on Decision 4); S13.
- C: Decisions 1, 2, 3; C1 (`initial_ack_by` escapes), C2 (installed-key seal corollary, stated plaintexts), C3 (ACK-triggered congestion interval and the window reduction before the next send), C4 (sparse CID run).
- All: differential tests and paired benchmarks against quinn/quiche (owner requests of 18:50 and 18:55). No table yet.

## Findings file

`reviews-62b/findings/rebuild-quic-complete.md`. Closed by this merge: S8 (but C4), 1441 QUIC-H1 at the image level (but C2), 1709 QUIC-H2's paired intervals (but C3), 1834 item 5's first step, the negative half of 1834 item 7, 1907 item 7's fixture error. Open: 1441 QUIC-H2 general case, 1709 QUIC-H1, 1834 items 1 to 6 and the positive half of 7, 1907 items 1 to 6, S13.

## Engine definitions changed this iteration

None merged. Decisions 1, 2, 3, 5 and 6 will change `Step.sealFailure`, `Step.send`, `Coalescable`, `Step.retry` and `Outgoing`; the plan is relayed in `codex-wave2/header.md` ("QUIC spec split, iteration 1").

# QUIC complete: handoff (round 19, 2026-11-18)

Same branch and worktree. Nothing pushed. Scratch, logs, commit messages: `.fictionet-comp-work/quic-r19-scratch/` (`lean.sh <pkg> <abs log> [targets]`). Stopped at the coordinator's request (QUIC moves to its own workflow); the workflow continues from this tip.

## Commits

- `7a4d614f3e` Step facts for `packet_settles_by` (new QuicConnSettle.lean, new `lean_lib` in the lakefile).
- `cd6f6f87ff` `packet_settles_by`, with its closed bound.
- `5ef87a944c` `retirement_by` without its extra hypothesis (`reachable_deadline`).
- `4037889e4e` `Step.sealFailure` gets `skip` (engine definition); `ackedRun` meets `AcksOneOf`, `Urgent`, `Punctual`; `punctualRun` breaks `AcksOneOf`.

Built with `lake build --wfail` at `4037889e4e`: quic-conn whole, quic-streams whole, specs/tracecheck whole. quic-endpoint and quic-shape import nothing from quic-conn. Every new theorem prints only `propext`, `Classical.choice`, `Quot.sound` (some fewer). No `sorry`, `admit`, `axiom` or `native_decide`.

## Gates

- `13adb5e2fd` (round 17): still queued on Mac slot 1 at the end of this round (log empty, not killed). So this round's tip was not gated (one gate of mine at a time). Next gate: `4037889e4e` (or later) with the five packages, once `13adb5e2fd` finishes.

## Task 2: `packet_settles_by` (QuicConnSettle.lean)

Statement: under `Urgent`, `Punctual`, `AcksOneOf tr space start k delay`, `PeriodsWithin tr space start base`, an `Outstanding` packet at `start` whose space is kept (and confirmed for Application), backoff `c` at `start`, and no other space holding a packet over `[start, m]`: once `record.time + (SettleSpan age base c k).1 + delay + base < (tr.state m).now` (`age = start.now - record.time`), some step in `[start, m)` resolved the packet, or a PTO or an owed probe was `Stuck`, or `AmplificationBlocked` held. Closed form (`settle_span_le`, `packet_settles_by_closed`): `(SettleSpan age base c k).1 ≤ (2 * age + base + 2 ^ c) * (6 * base + 6) ^ k`.

- `others` (no other space holds a packet) is RFC 9002 Appendix A.8: a loss time in any space replaces the PTO (round 18 finding).
- **Found against the brief: the backoff is not bounded by `c + 2k`.** Several `Step.probe` steps can fall at one clock value: RTT samples from the peer at that value can shorten the period, and A.8 recomputes the timer from the current RTT; a client keeps its backoff on Initial acknowledgments (6.2.1), so in the client Initial space the count can jump by more than one per probe send (needs several samples at one instant, so `sentLimit` above about 6; not exhibited as a trace). The proof bounds the backoff by elapsed time instead: `due_backoff` (at every expiry `last + 2 ^ ptoCount ≤ now`), at most one PTO loss per interval (`step_room_kept`: the freed row stays free until an ack-eliciting send), and no clock advance after a probe before its send (`step_space_kept`, else `Stuck`). Hence the base in the closed form, not 2.
- New: `pto_period_pow`, `pto_period_pos`, `SpaceKept`, `step_space_kept`, `step_confirmed_or_done`, `step_backoff`, `lost_unheld`, `step_room_kept`, `pto_at_space`, `due_backoff`, `advance_bound`, `SettleSpan`, `SettleReach`, `Tracking`, `SettleEscape`, `send_transmits`, `tracking_step`, `span_step`, `settle_span_le`.

## `retirement_by` (QuicConnTimed)

`early` removed. New reachable invariant `DeadlineFacts` (`reachable_deadline`): a live connection has no close deadline, a retiring one has one, and its clock is at or before it. Helpers `deadline_none`, `deadline_closing`, `draining_from`, `deadline_silence`, `DeadlineFrom`, `frame_deadline`, `frames_deadline`, `live_step_deadline`, `step_deadline`. Stronger statement.

## Check 6 witnesses (QuicConnTimedWitness)

- `ackedRun`: `punctualRun` to 1 ms, clock 40, the server's ACK of Initial 0 (round 16's `ackedZero`), `.acked .initial 0` (`verdict0`, state `z0`), clock 41. `acked_run_acks : AcksOneOf ackedRun .initial 0 1 40`, `acked_urgent`, `acked_punctual` (`settled_z0`: the anti-deadlock PTO at 160 is the only timer).
- `punctual_not_acks : ¬ AcksOneOf punctualRun .initial 0 1 1000`.
- So each of `Urgent`, `Punctual`, `AcksOneOf` has a trace that meets it and one that fails it (`urgent_run`/`sleepy_not_urgent`, `punctual_run`/`late_not_punctual`, `acked_run_acks`/`punctual_not_acks`). The spec header's check 6 line is not written yet. `packet_settles_by` is not applied on a trace (`ackedRun` ends before its bound).

## Found: `Step.sealFailure` had no `skip`

`Reserve` alone let one seal failure move `next` anywhere below 2^62, spending the encodable range in one engine step, so `ack_enabled`'s `encodable` hypothesis was not only the peer's. Fixed: `skip : number ≤ s.next space + 1` (RFC 9000 12.3, 17.1, 21.4; same engine choice as `Step.send`). Fewer behaviors.

## Engine definitions changed (for the Codex QUIC engine lane)

- `Step.sealFailure`: new premise `skip : number ≤ s.next space + 1`. Rust: a failed seal consumes a number at most one past `next`. Rebase point: `4037889e4e`.

## Changed statements, with reasons

- `retirement_by`: `early` dropped (stronger; proved invariant).
- `packet_settles_by`: added `others` (RFC 9002 A.8); bound `SettleSpan` in place of `base * 2 ^ (c + 2k)` (the count bound is false, see above; RFC 9002 A.8, 6.2.1).
- `Step.sealFailure`: `skip` (fewer behaviors).

## Verdicts

- 1441 QUIC-H2, higher-key case: still open.
- 1709 QUIC-H1 Handshake-probe witness, 1709 QUIC-H2 paired witness: still open.
- Others as round 18.

## Next, in order (everything open)

1. Gate `4037889e4e` (or the workflow's tip) with the five packages once `13adb5e2fd` is done. Fix any failure.
2. The spec header's check 6 line: "`packet_settles_by`, `ack_by_deadline`, `idle_closes_by`, under `Urgent`, `Punctual`, and `AcksOneOf`", citing the witnesses above.
3. `quiet_sends_bounded`. Plan: in a window with no `.packet` or `.retry` and the connection live at the end, the transmitted sends of a space are at most `A + B + 2 * sentLimit` (A: acknowledgments owed at the start; B: `.lost`/`.acked` events of the space). ACK-only sends map injectively to owed numbers (`noAckLoop`; owed only shrink without a peer packet); tracked sends map to rows that are held at the end (≤ sentLimit), freed by their own verdict event (≤ B), or removed at the single discard of the space (≤ sentLimit; needs the invariant "discarded → no write keys, no rows": keys are installed only for undiscarded spaces, `writeSecret`'s `fresh`). Then `next` advances by at most twice the sends plus seal failures (now with `skip`). Bounding B by the peer (acks fixed; PTO losses limited by `due_backoff`) is a further step.
4. `lossyRun` (Fable's S3 1C script: probe, ack of the probe, loss of 0 by threshold, close) and `silentRun` (`maxIdleTimeout := 5000`, second probe at 3003, idle close at 5001, `idle_closes_by`/`handshake_ends_by` applied). Both need a config with an idle timeout, so new states; `ptoRun`'s steps are the model. Apply `packet_settles_by` on a trace that runs past its bound.
5. Task 4: `due_at_wake`, `Settles`/`SettleBound`/`settle_exists`, `crypto_in_flight`/`crypto_resolves`/`crypto_acked_by`, the interface fields (`poll`, `wake`, `pollStep`, `pollNone`, `wakeSound`, `wakeTight`, `driver_contracts`).
6. 1441 QUIC-H2's higher-key case (route in Fable's task-2 note, "What this unblocks"); `LocalValid` stays at `2 ≤ sentLimit` per the coordinator.
7. `handshakeRun`: merge TLS's latest tip (with `b75eac67aa`, `3ce2061eb7`); if TLS's definitions commit for `client_flight_enabled` landed, add the new `Supported` proofs (record-room law, `CredentialsOk`; `quiet_reachable` takes `svc.zeroRtt = false`); then `handshakeRun`, the 1709 QUIC-H1 Handshake-probe witness on it (successive backoff counts with Initial discarded), S6/S4 witnesses 3 and 4.
8. The S8 brief; the seal at the protection boundary (1441 QUIC-H1); 1709 QUIC-H2's paired loss-interval witness (one interval before the first sample, one after).

# QUIC complete: handoff (round 18, 2026-11-18)

Same branch and worktree. Nothing pushed. Scratch, logs, commit messages: `.fictionet-comp-work/quic-r18-scratch/` (`lean.sh <pkg> <abs log> [targets]`).

## Commits

- `9672012f54` (the coordinator's, before this round's work): round 16 gate line.
- `b96049f35e` Hourly review 1709 QUIC-H1 and QUIC-H2; `retirement_by`, `idle_closes_by`, `handshake_ends_by`; `TimeFair`, `retirement_progress`, `idle_ends` deleted.
- `f812c1d392` `Urgent` on `punctualRun` (`urgent_run`), `sleepyRun` (`sleepy_not_urgent`).
- `10ff12225f` `rows_kept`, `advance_no_loss_pending`, `advance_within_pto` (toward `packet_settles_by`).
- `9705eb173d` `outstanding_has_wake`, `handshake_has_wake` (task 4).
- `76637064cd` `step_last_eliciting` (piece 1 of `packet_settles_by`).

Built with `lake build --wfail`: quic-conn whole and quic-streams whole at `b96049f35e` (the only commit that changes an engine definition); quic-conn whole again at the last code commit. quic-endpoint, quic-shape and specs/tracecheck import nothing from quic-conn. Every new theorem prints only `propext`, `Classical.choice`, `Quot.sound` (some fewer). No `sorry`, `admit`, `axiom` or `native_decide`.

## Gates

- `e993c53c04` (round 16): stopped by the coordinator at 17:30 before it ran (superseded).
- `13adb5e2fd` (round 17): still queued on Mac slot 1 at the end of this round (log empty). Not killed, so no new gate was started (one gate of mine at a time).
- Next gate: this round's tip, with the five packages, once `13adb5e2fd` finishes.

## Hourly review 20261118-1709, re-confirmed and fixed

- **QUIC-H1: confirmed, fixed.** `discard` set `ptoCount := 0` and `timerSet := now` every time. `recordSend` calls `discard target .initial` on every client Handshake send, the receive step calls it on every server Handshake packet, and HANDSHAKE_DONE (its `complete` premise admits `.confirmed`) on every repeat. So a Handshake probe paid for by `Step.probe`'s `ptoCount + 1` lost the increment at its own send. Fix (RFC 9002 6.2.1 "the PTO backoff MUST be increased"; A.11 OnPacketNumberSpaceDiscarded runs once): a space already discarded keeps `ptoCount` and `timerSet`; `.recoveryDiscard` is emitted only when the space was not yet discarded (send, receive, HANDSHAKE_DONE). New: `send_frames_backoff`, `discard_again_recovery`, `send_keeps_backoff` (a send keeps the backoff unless it is the client's first Handshake send). Not done: the reviewer's concrete reached witness (Initial-only `ptoRun` extended with a Handshake probe sequence and successive counts) needs a run that installs Handshake keys, which is `handshakeRun`'s.
- **QUIC-H2: confirmed, fixed.** `CongestionShown tr n` took `(tr.state sample).rtt.sampled = true` at any index, including past `steps`, where `tr.state` is unconstrained. Now: `sample < n`, the estimator has no sample at `sample` and has one at every state up to `n` (so step `sample` takes the first sample, which only an ACK frame's `RttUpdate` does, with no reset in between), and `PersistentCongestion` uses `(tr.state sample).now`. RFC 9002 7.6.2 ("SHOULD NOT start until there is at least one RTT sample", adopted). New: `congestion_shown_prefix` (two traces agreeing on states `0..n` give the same judgment), `congestion_shown_sample` (the sample step precedes the first lost packet's send time). Not done: the paired concrete witness (a loss interval before the first sample and one after).

## Task 3: what is built this round

- `retirement_by` (RFC 9000 10.2): from a retiring state with deadline `d` and `now ≤ d`, every later state past `d` is closed. Changed against Fable's sketch: adds `early : (tr.state n).now ≤ d` (weaker statement, one more hypothesis). It should follow from a reachable invariant (a retiring state's clock is at or before its deadline: `closing` and `draining` set the deadline from now, and a clock step past it is `expire`), which is not proved yet; once it is, `early` can go.
- `idle_closes_by` (RFC 9000 10.1, RFC 9002 6.2.1), `handshake_ends_by`: as sketched, with `moved`. Helpers `trace_not_live`, `last_clock_step`.
- `TimeFair`, `retirement_progress`, `idle_ends` deleted (no other users).
- `urgent_run`: `punctualRun` meets `Urgent`; `punctual_flush_met` (the flush duty met before the first clock step); `settled_c3`, `settled_d1`.
- `sleepyRun`, `sleepy_not_urgent`: through the PTO at 1001 (`d2_c4`: the punctual path reaches the tracked witness's `c4`), then `.clock 1002` with no probe.
- Toward `packet_settles_by` (Fable's order): `settled_row`, `rows_kept`; `advance_no_loss_pending`; `advance_within_pto`.

## `packet_settles_by`: found against Fable's sketch

The sketch is false as stated. `LossPending` ranges over every space, and `PtoAt` needs `¬ LossPending` (RFC 9002 A.8, SetLossDetectionTimer: a loss time in any space replaces the PTO). A server with Initial and Handshake packets in flight can keep the loss timer set indefinitely: it keeps sending Handshake packets and the peer acknowledges every other one, so at each clock advance some Handshake packet waits on its time threshold. The Initial PTO then never fires and the Initial packet never resolves, with no `Stuck` step and no amplification block. Fable's argument covers only the packets below the one in question, in its own space. So the theorem needs a hypothesis that no other space holds a packet over the window (`others`, as in `advance_no_loss_pending`), which holds after confirmation (Initial and Handshake discarded, RFC 9001 4.9.2) and on a client before Handshake keys. That is a weaker statement, required by RFC 9002 A.8.

Plan for the closed bound, with the pieces built: after `start.now + base`, at every clock advance (no escape, nothing above the packet acknowledged) the clock moves to at most `lastEliciting + PtoPeriod … ptoCount` (`advance_no_loss_pending`, `advance_within_pto`), and an acknowledgment above the packet resolves it within `base` (`settle_from`). So between two ack-eliciting sends of the space the clock advances at most `base * 2 ^ ptoCount`. Piece (1) is built: `step_last_eliciting` (only an ack-eliciting send of the space sets `lastEliciting`; every other step keeps it or forgets it). What remains: (2) bounding `ptoCount` over the window by `c + 2 * k`, which needs the table-room argument (after a `PtoLoss` no non-probe send takes the freed row, so the next expiry probes); and (3) the assembly by induction on the number of sends. Without (2), the provable bound takes the backoff bound over the window as a hypothesis.

## Task 4: built

- `outstanding_has_wake` (RFC 9002 6.2.1): `AmplificationBlocked` is the only escape. `handshake_has_wake` (6.2.2.1). Helpers `loss_pending_wake`, `eligible_wake`. No missing timer found.

## Changed statements

- `discard` (engine definition): keeps `ptoCount`, `timerSet` for a space already discarded. Fewer behaviors; RFC 9002 6.2.1, A.11.
- `Step.send`, `Step.receive`, `FrameStep.handshakeDone` outputs: `.recoveryDiscard` only on the first discard. Fewer effects; RFC 9002 A.11.
- `CongestionShown`: stronger (sample bound to a real first-sample step in the prefix); RFC 9002 7.6.2.
- `retirement_by`: `early` hypothesis added (see above; to be removed by the retiring-deadline invariant).
- `packet_settles_by`: not built; needs `others` (RFC 9002 A.8), see above.

## Engine definitions changed (for the Codex QUIC engine lane)

- `discard`: `ptoCount := if s.discarded space then s.ptoCount else 0`, `timerSet := if s.discarded space then s.timerSet else s.now`. Rust: run OnPacketNumberSpaceDiscarded (backoff and timer reset) only on the first discard of a space; later Handshake sends, server Handshake receives and repeated HANDSHAKE_DONE leave the backoff alone.
- `Step.send` output: `.recoveryDiscard .initial` only when `s.role = .client ∧ space = .handshake ∧ s.discarded .initial = false`.
- `Step.receive` output: `.recoveryDiscard .initial` only when `s.role = .server ∧ p.space = .handshake ∧ s.discarded .initial = false`.
- `FrameStep.handshakeDone` output: `.recoveryConfirmed :: (if s.discarded .handshake then [] else [.recoveryDiscard .handshake])`.
- `CongestionShown` (QuicConnDuties, the controller's contract): the sample is a real step before `n`.
- Rebase point for the engine lane: `b96049f35e`.

## Verdicts

- 1709 QUIC-H1: fixed (above). 1709 QUIC-H2: fixed (above).
- 1441 QUIC-H2, higher-key case: still open.
- Others as round 17.

## Not done (order for round 19)

1. `packet_settles_by`: pieces (2) and (3) above, with `others`. Then `quiet_sends_bounded`; `lossyRun`, `silentRun`; the spec header's check 6 line.
2. Task 4: `due_at_wake`, `settle_exists`, the interface fields.
3. 1441 QUIC-H2's higher-key case.
4. `handshakeRun` (merge TLS `b75eac67aa` and the checked walk `3ce2061eb7` first; new `Supported` proofs once TLS lands its definition commit), with the 1709 QUIC-H1 Handshake-probe witness; S6/S4 witnesses 3 and 4.
5. The S8 brief; the seal at the protection boundary.
6. 1709 QUIC-H2's paired congestion witness.
7. Open for the owner: `LocalValid`'s `2 ≤ sentLimit` → `3 ≤ sentLimit` (the 1709 reviewer notes this would remove the configuration under review without proving the higher-key guarantee).

# QUIC complete: handoff (round 17, 2026-11-18)

Same branch and worktree. Nothing pushed. Scratch, logs, commit messages: `.fictionet-comp-work/quic-r17-scratch/` (`lean.sh <pkg> <abs log> [targets]`).

## Commits

- `13adb5e2fd` Merge of TLS `rebuild/tls-complete-history` `ef42213164`: `fresh` in QuicTlsFitReceive proves the new `FreshState` conjunct `now < clockLimit` (`by decide`, clock 0); QuicTlsQuiet drops its copy of `Quiet` and the position lemmas, which TLS now has in TlsQuicInterface.lean and TlsQuicServiceExample.lean (with the full `handshakeService_quiet`). HANDOFF.md kept as this lane's.
- `89ec039854` `TimerFacts` (new QuicConnTimed.lean) and the `PtoDue`/`RttSpec.Quic.arm` equivalence (QuicConnRttEquivalence).
- `98f58db547` `WakeAt`, `Punctual`, `pto_fires`, `loss_detected`, `packet_settles`.
- `0e37f9600a` `punctualRun` and `lateRun` (new QuicConnTimedWitness.lean).

Built with `lake build --wfail`: after the merge, all five packages whole (quic-conn, quic-endpoint, quic-streams, quic-shape, specs/tracecheck); after the later commits, quic-conn whole. Every new theorem prints only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `admit`, `axiom` or `native_decide`.

## Gates

- `e993c53c04` (round 16): still running on Mac slot 2 at the end of this round; no result in `quic-r16-scratch/gate-e993c53c04.log` yet. Nothing to fix from it.
- `13adb5e2fd` (this round, after the merge, five packages): started once; output `quic-r17-scratch/gate-13adb5e2fd.log`, full log `force-all/mac-gate-logs/13adb5e2fd….log`. Queued for Mac slot 1 at the end of the round.

## Re-confirmed

- The coordinator's TLS note: confirmed against the diff. `FreshState` gained `now < clockLimit`; `QuicTlsService.Quiet` is in TlsQuicInterface.lean unchanged; `clientState1_is`, `handshakeService_not_quiet_zero`, `handshakeService_quiet_one` and `handshakeService_quiet` (the full set [1, 4, 5, 6, 7, 11]) are in TlsQuicServiceExample.lean. QuicTlsQuiet builds against them unchanged.
- Fable's `TimerFacts.armed`/`past` route (task-2 note section 2): holds as written. `step_timer` goes through every `Step` with one generic lemma (`TimerFacts.mono`) plus `discard`, `recordSend`, the ACK frame (`AckRecovery` sets the timer to now or keeps it) and the verdict flags.
- `PtoDue` is core's `arm` "with the loss timer taking priority, plus the client anti-deadlock case" (task-2 note section 6): confirmed, with the exact boundary below.

## Task 3: what is built

QuicConnTimed.lean:

- `TimerFacts` (`armed`, `lastPast`, `timerPast`, `rowsPast`), `step_timer`, `reachable_timer_facts`; Fable's two fields as theorems `timer_armed` (a row with an ack-eliciting packet in flight has `lastEliciting = some last` with `time ≤ last ≤ now`) and `timer_past`.
- `WakeAt`, twelve constructors, each a time gate of `Step` or `Due` with its RFC section: `ack`, `pto`, `lossTime`, `idle`, `closed`, `burst`, `closeResponse`, `challenge`, `validation`, `oldKeys` (`Step.dropOldKeys`), `oldKeysKept` (`expirePaths`, 3 PTO), `keyUpdate` (`UpdatePermitted`). `Punctual`.
- `punctual_ack` (`AckPunctual` is part of `Punctual`) and `ack_by_deadline_punctual` (the final form of `ack_by_deadline`).
- `exists_least` (least witness by induction on a bound, used only inside proofs), `earliest_pto`, `pto_fires`.
- `PeerView`, `step_peer_view` (only a packet from the peer or a Retry changes `peerAcked` and `rtt`), `step_peer_acked` (acknowledgments are kept), `step_row`, `PacketResolved`, `loss_detected`.
- `ElicitingAt`, `AcksOneOf`, `PeriodsWithin`, `trace_now_mono`, `trace_next_mono`, `sent_at_next`, `row_tracked`, `settle_from`, `packet_settles`.

`packet_settles`'s proof: the first step at which every send is `delay` in the past is preceded by a clock step, so the acknowledgment `AcksOneOf` gives is already there one state earlier, at a clock value at most `delay` after some send. From that state (`settle_from`), take the first state at the final clock value; the step into it advances the clock. There the verdict is due (the packet itself was acknowledged) or, by `Punctual` at `WakeAt.lossTime` and `LossDelay ≤ base`, the time-threshold loss is; `Urgent` with `verdict_enabled`/`loss_enabled` forbids that step. So the bound is: resolved before the first state whose clock is more than `delay + base` past each of the `k` sends.

QuicConnRttEquivalence (end of file): `armStep`, `arm_fold`, `arm_fold_some`, `arm_fold_none`, `ptoCandidates` (one core `TimerCandidate` per kept space with an ack-eliciting packet in flight, at its `lastEliciting`), `EligiblePto`, `pto_at_iff`, `armOf`, and:

- `arm_sound`: `armOf s = some (csp, d)` gives a space with `sp.shared = csp`, `PtoAt s sp d`, and `d` the earliest PTO time (needs `Live`, not `AmplificationBlocked`, not `LossPending`).
- `arm_complete`: where the peer validated the address or some space is eligible, every `PtoAt` time is at or after what `arm` selects.
- `pto_due_arm`: under those conditions, `(∃ sp, PtoDue s sp) ↔ ∃ csp d, armOf s = some (csp, d) ∧ d ≤ s.now`.
- `arm_loss`: a pending loss time arms nothing in core and no `PtoAt`.
- `arm_anti_deadlock`: with no eligible space core's `arm` selects nothing; the client anti-deadlock PTO (RFC 9002 6.2.2.1, from `timerSet`) is the engine's own.

### Witnesses (QuicConnTimedWitness)

- `punctualRun`: the client sends and flushes the ClientHello at 0, the clock stops at 1 (the burst wake) and at 1001 (the PTO). `punctual_run` (by cases on all twelve `WakeAt` constructors at 1, `d1_wakes`).
- `lateRun`: the same client, clock from 0 to 3000. `late_not_punctual`: it passes `WakeAt.pto c3_pto` (1001).

Note: `WakeAt.burst` makes the scheduler stop 1 ms after any tracked send (RFC 9002 7.7). Round 16's `ptoRun` jumps from 0 to 1001 and is therefore not `Punctual`; `punctualRun` is the punctual version of its first expiry.

### Changed statements, with reasons

Against Fable's design-note sketches (not built before):

- `pto_fires`: the met and stuck alternatives name an expiry of any space (`∃ sp, Meets … (.pto sp)`, `∃ sp, Stuck tr k (.pto sp)`). Weaker conclusion. RFC 9002 6.2.1: "the timer MUST be set to the earlier value", so the due expiry at the clock step may be another space's (`Due (.pto sp)` is `PtoDue`, the earliest). `n_le` dropped (fewer hypotheses).
- `loss_detected`: one more alternative, a packet from the peer or a Retry at that clock value after which the loss is no longer due. Weaker conclusion. Fable's statement is false: an ACK frame at the same clock value can take an RTT sample that raises `LossDelay` above the elapsed time, or acknowledge the packet itself (then the verdict is due, not the loss). RFC 9002 Appendix A.7 runs `DetectAndRemoveLostPackets` after the RTT update. `n_le` dropped.
- `ElicitingAt`: also requires `tr.event i = .send space number …` (the sketch read only the transmit effect). This lets the number be read off the step (`sent_at_next`). `AcksOneOf` then quantifies over fewer send lists.
- `packet_settles`: takes `Urgent`, `Punctual` (the design note's common hypotheses) and `start ≤ tr.steps`. `Punctual` is needed: without it the clock can jump from before the time threshold to past the bound in one step, and the loss becomes due only at the end.
- No existing statement changed. No `Step` or `Machine` change.

## Verdicts

- 1441 QUIC-H2, higher-key case: still open (not built this round).
- Others as round 16.

## Engine definitions changed (for the Codex QUIC engine lane)

- None in `Step`, `Machine` or the duties. Rebase point stays `481c714448` (+ `e993c53c04`).
- New spec-side definitions the Rust can target: `WakeAt` (what `wake` must cover, `wakeSound`: ACK deadlines, `PtoAt`, the loss time `record.time + LossDelay rtt`, idle, close deadline, burst at now + 1, close reply interval, challenge rate, validation deadlines, old-key times, key-update wait); `ptoCandidates` (the engine's PTO is core's `arm` over these when no loss time is pending and the peer validated the address or a space is eligible, and the anti-deadlock PTO otherwise).

## Not done (order for round 18)

1. Task 3, rest: `packet_settles_by` (count the expiries: each gives a probe, or a PTO loss and the next expiry's probe; from `packet_settles` with `k` probes and `pto_fires`), `quiet_sends_bounded`, `idle_closes_by`, `handshake_ends_by`, `retirement_by`, then delete `TimeFair`, `idle_ends`, `retirement_progress`; witnesses `lossyRun`, `silentRun`, `sleepyRun` (and `Urgent` on `punctualRun`); the spec header's check 6 line.
2. Task 4 (`outstanding_has_wake`, `due_at_wake`, `settle_exists`, the interface fields).
3. 1441 QUIC-H2's higher-key case as a timed theorem (route in Fable's task-2 note, "What this unblocks").
4. `handshakeRun` with `handshake_tls_quiet`, `heldFinishedTrace`; S6/S4 witnesses 3 and 4.
5. The S8 brief; the seal at the protection boundary (1441 QUIC-H1).
6. Open for the owner: `LocalValid`'s `2 ≤ sentLimit` → `3 ≤ sentLimit`.

# QUIC complete: handoff (round 16, 2026-11-18)

Same branch and worktree. Nothing pushed. Scratch, logs, commit messages: `.fictionet-comp-work/quic-r16-scratch/` (`lean.sh <pkg> <abs log> [targets]`).

## Commits

- `481c714448` Liveness task 2, one commit (squash of the side branch, rebased on `15cb990154`). **The Codex QUIC engine lane rebases on this commit** (list below).
- `e993c53c04` Fable's malformed-transport-parameters decision: `Event.unreadableParameters`, `Step.unreadableParameters`.
- Both reached `rebuild/quic-complete` by fast-forward from `rebuild/quic-complete-task2`.

Built with `lake build --wfail` at `e993c53c04`: quic-conn, quic-endpoint, quic-streams, quic-shape and specs/tracecheck, each whole. Every new theorem prints only `propext`, `Classical.choice`, `Quot.sound` (some fewer). No `sorry`, `admit`, `axiom` or `native_decide`. The tracecheck snapshot has no connection events (no `Effect.recoveryTime`, no `.recovery`).

## Gate

- `10234b063a` (round 15): still queued for Mac slot 1 at the end of this round; log `force-all/mac-gate-logs/10234b063a….log` is empty. It is superseded by `e993c53c04`.
- `e993c53c04` (this round, five packages with quic-shape): started once; terminated by SIGTERM (exit 143) after 1464 s while waiting on Mac slot 2, before any build output (the verify log holds only the slot line). No result; not retried. Output `quic-r16-scratch/gate-e993c53c04.log`.

## Liveness task 2 (`crm/ideas/quic-liveness-task2-fable-20261118.md`): done

Engine definitions changed, by name (for the Codex lane):

- **`Machine`.** New: `rtt`, `ptoCount`, `lastEliciting` (per space), `timerSet`, `burst`. Gone: `pto` (now `Machine.pto`, computed) and `recoveryDeadline`.
- **The PTO timer.** `PtoAt` / `PtoDue`: earliest space, loss time first (`LossPending`), client anti-deadlock PTO from `timerSet`, none at a server at its amplification limit.
- **`Step.probe`.** Only at `PtoDue`, for the earliest space, with a free row. `ptoCount + 1`, `timerSet := now`.
- **`Step.lost`.** Only by `LossCause`: a threshold (`LossAllowed`, never for an acknowledged packet) or, with the table full, `PtoLoss` (one packet, any space, `ptoCount + 1`). Sets `timerSet`.
- **`Step.send`.** `room` keeps the last row for the owed PTO probe; `paced` keeps `burst + bytes ≤ BurstLimit` unless the packet is a probe datagram. `recordSend` writes `lastEliciting`, `timerSet`, `burst`.
- **`FrameStep.ack`, `ackConfirms`.** `AckRecovery`: sample, backoff reset (not at an unvalidated client outside Handshake), timer.
- **`Step.clock`.** No output; `burst := 0` when time moves.
- **`Event.recovery window entering`.** `Step.recovery` writes only the window and the flag. `Effect.recoveryTime` gone.
- **`discard`, `Step.retry`, path reset** as in Fable's section 1.
- **`RecoveryContract`** deleted; `CongestionContract` over `Trace` (QuicConnDuties); `VersionNegotiatedExecution.recovery` is `.congestion`.
- **Duties.** `Duty.pto`, `Duty.loss`, both timed.

New theorems (QuicConnDuties): `step_probe_owed`, `reachable_probe_room` (`ProbeMono` now tracks every space), `reachable_key_facts` (`RowsKeyed`: a space with a row has write keys; `ClientKeyed`: a live client holds Initial or Handshake write keys until confirmed), `pto_at_keys`, `loss_enabled`, `pto_enabled` (no engine-controlled hypothesis), `reachable_window` (`WindowFacts`), `flight_zero`, `first_room_window`, `first_room_of`. Helpers `row_of_two`, `paced_of_room`, `paced_of_probe`.

Witnesses: QuicConnTrackedWitness `ptoRun` (`c3_pto` 1001, `c7_pto` 3003, `c10_pto` 5005; `probe4`, `send5` the PING probe on the last row, `lost8` by `PtoLoss` with count 2, `probe10`, `send11` the ClientHello again in Initial 2; `c12_reachable`), rejected `c3_no_probe`, `c7b_no_probe` (2002 ms), `c8_no_probe` (no row), `c3_no_loss`, `burst_refused` / `burst_accepted` on the hand-built `burstFull`, `recovery_keeps`, `c3_flight`. QuicConnDutiesWitness `ackedZero` (`acked_zero_recovery`: first sample ⟨true, 40, 40, 40, 20⟩, `timerSet = 40`, backoff kept; `acked_zero_verdict`; `acked_zero_not_lost`), `retry_anti_deadlock`, `later_owed_no_row`.

### Changed statements, with reasons

- `Step.lost`, `Step.probe`, `Step.send`: fewer behaviors (RFC 9002 6.1, 6.2.1, 6.2.4, 7.7; the reserved row is an engine choice under 6.2.4).
- `SendableTo`, `FirstRoom`, `ack_enabled.initialRoom`: two free rows and burst room (stronger hypotheses; `Step.send`'s `room` and `paced`). `ChallengeDuty` takes the stronger `SendableTo`.
- `ping_send`: `can` replaced by keys, window, the row bound (one row when the space's probe is owed, else two) and `0 < probeBudget ∨ burst room`.
- `probe_enabled`: the row is now a theorem (`reachable_probe_room`). The window conjunct stays, as `0 < probeBudget ∨ (window room ∧ burst room)`; see "Found against Fable's note".
- `elicit_enabled`: unchanged statement over the new `Sendable`.
- `later_owed_enabled` (QuicConnDutiesWitness) is false now and became `later_owed_no_row`: at `sentLimit = 2` with one row held the client's padded Initial ACK has no row until the PTO (Fable predicted this). `skip_one_taken` moved from `c3` to `c5` (the probe after the first expiry), since at `c3` a non-probe PING has no row.
- `CongestionShown`/`CongestionContract` copied from Fable's text verbatim (the sample index is unconstrained, as in the old contract).

### Found against Fable's note (not weakened around)

1. **`probe_enabled` without the window conjunct is false.** `probeOwed = some sp` does not imply `0 < probeBudget`: eliciting sends in another space while the probe is owed spend both probe datagrams at flush (`datagramProbe`), and `probeOwed` stays. So the probe needs the window (and burst room) once the budget is spent. Kept as a hypothesis, stated as `0 < probeBudget ∨ …`.
2. **`first_room_window` needs `kept : s.discarded .initial = false`.** Without it a client that sent a Handshake packet still satisfies `FirstOwed s .initial` vacuously, with Handshake rows in flight. Same hypothesis as `first_rows_empty`.
3. **`ack_enabled`'s `first` cannot shrink to `HelloWritten` alone**: the burst room is not a reachable fact (`burst` is not reset by Retry). `first_room_of` gives `FirstRoom` from `kept`, the phase and the burst room.
4. **`TimerFacts` built in part**: `keyed` and `client` (as `RowsKeyed`, `ClientKeyed`), which is what `pto_enabled` needs. `armed`, `past` and `gone` are not built; task 3 needs `armed`.

## Malformed transport parameters (`crm/ideas/quic-bad-parameters-decision-fable-20261118.md`): done

Re-confirmed against RFC 9000 7.4, 18, 18.2, 20.1 and RFC 9001 8.2. `Event.unreadableParameters`, `Step.unreadableParameters` (`Live`, `3 * pto ≤ period`, output `[.closed .transportParameter, .streamClosed]`, target `closing`), the `TlsProgress` arm, header rows and INTERFACE sentence. QuicConnProtocol `Unreadable`. QuicTlsFit `UnreadableFrom`, `UnreadableOn`, `unreadable_closes`, `unreadable_parameters_unfit`, `truncatedBody`/`truncated_unreadable`, `paddedBody`/`padded_unreadable`, `unreadable_step` (from `exampleStart`: the step, phase `closing`, close error 0x08). No existing proof needed a repair. Rust: the stack hands `unreadable_parameters` (no payload) before further TLS output; close code 0x08.

## Verdicts

- Q2-3 (loss of an acknowledged packet): fixed (`LossAllowed`, `acked_not_lost`, witness `acked_zero_not_lost`).
- Q2-4 (PTOs need not double): fixed (`Step.probe`/`PtoLoss` raise `ptoCount`; `ptoRun` 1001 → 3003 → 5005).
- Q2-2 malformed-body gap: closed by `e993c53c04`.
- 1441 QUIC-H2: the higher-key case is still open (task 3); the `sentLimit = 2` lower-key case is now refused by design until the PTO (`later_owed_no_row`).
- Others as round 15.

## Not done (order for round 17)

1. Liveness tasks 3 and 4 (`WakeAt`, `packet_settles_by`, `quiet_sends_bounded`); `TimerFacts.armed`/`past`; QUIC-H2's higher-key case as a timed theorem; the `PtoDue` ↔ `RttSpec.Quic.arm` equivalence in QuicConnRttEquivalence.
2. `handshakeRun` with `handshake_tls_quiet`, `heldFinishedTrace`; S6/S4 witnesses 3 and 4 on it.
3. The S8 liveness brief; the seal at the protection boundary (1441 QUIC-H1).
4. Open for the owner (Fable's note): `LocalValid`'s `2 ≤ sentLimit` could become `3 ≤ sentLimit` to keep the later Initial ACK prompt.

# QUIC complete: handoff (round 15, 2026-11-18)

Same branch and worktree. Nothing pushed. Scratch, logs, commit messages: `.fictionet-comp-work/quic-r15-scratch/` (`lean.sh <pkg> <abs log> [targets]`).

## Commits

- `a65db37b9e` Q2-2 grammar: RFC 9000 section 18 transport parameters in QuicProtoSpec.
- `b033195c5d` Q2-2 tie: `ParametersDecode` (QuicConnProtocol) and the fit `ParametersFrom` (QuicTlsFit).
- `cda4a31662` `handshakeRun` part 1 as Fable decided: new QuicTlsQuiet.lean (`StageAt`, `TlsQuiet`, `Quiet`, `helloTrace`, `unsentHelloTrace`).
- `270b9d926c` S6/S4 witness 2 at the endpoint (`issueRun`, `two_issues`).

Built with `lake build --wfail`: QuicProtoSpec; quic-conn (whole package, at `b033195c5d`; QuicTlsQuiet at `cda4a31662`); quic-endpoint (whole package). quic-streams and specs/tracecheck do not import the changed files. Every new theorem prints only `propext`, `Classical.choice`, `Quot.sound` (some fewer). No `sorry`, `admit`, `axiom` or `native_decide`. `decide +kernel` once, for `exampleBytes.length = 128`.

## Gate

- Round 13's `8889352265`: passed (exit 0, 3030 s; recorded in `6f4b509b4d`).
- Round 14's `1c15578024`: passed (xtask exit 0 after 1331 s; Mac record `fictionet-build2/target/verify-runs/1795044016693660000.json`).
- This round's tip: see the CRM note.

## Liveness task 2

Started late in the round on the side branch `rebuild/quic-complete-task2` (WIP commit `026d234e98`, does not build yet). The lane branch stays clean until the whole package builds; then the change lands here as one commit. Fable's note `crm/ideas/quic-liveness-task2-fable-20261118.md` arrived late in the round.

Re-confirmed against the code: the patch applies to `10234b063a`; with it and the two new files, QuicConnEngineSpec, QuicConnProgress, QuicConnFlight (`reachable_flight`) and QuicConnTimer build with `--wfail`. A whole-package build then fails only in QuicConnTracked, QuicConnRttEquivalence and QuicConnDuties, at the sites Fable lists (Duties 988 probe case, 1668 `coalescable_step`, 2170 `duty_send`, 3029 `VersionNegotiatedExecution`). Nothing in the note found false so far. The anti-deadlock period (`PtoPeriod … false 0 ptoCount`, no max_ack_delay) and the `PeerValidated s ∨ space = .handshake` reset match RFC 9002 A.7 and A.8.

Done on the side branch: RttEquivalence (the ResetDeadline half deleted, header bullet restated), Tracked (both proofs repaired; builds), Duties started (`import QuicConnTimer`, the probe case from `PtoDue`, `coalescable_step`, `duty_send` with the new `row` and a `burst` hypothesis passed as `paced`).

Next, in order: `FirstRoom`, `SendableTo`, `ack_enabled`, `ping_send`, `probe_enabled`, `elicit_enabled` (errors from Duties line 2394 on; each is a restated hypothesis for Changed statements); `VersionNegotiatedExecution.congestion`; `Duty.pto`/`.loss`, `loss_enabled`, `pto_enabled`; `reachable_probe_room` (in Duties, where the `ProbeMono` lemmas track `probeOwed`); `first_room_window`; then QuicConnTrackedWitness (`ptoRun` at 1001, 3003, 5005), QuicConnDutiesWitness (`clockOut` gone, `r4` Retry fields, `later_owed_no_row`), QuicTlsQuiet (`helloSend` needs `paced`), and the gate with engine-quic-shape.

Before Fable's note, re-confirmed against the code at the tip (brief claims 3, 4, 8, 9): `Step.probe` and `Step.lost` have no timer or threshold premise (only `RecoveryContract.probe`/`.loss`); `Step.recovery` takes any `deadline` and `pto` (Q2-4); `SendPermit` has no burst term (`paced` is a run property); `Rtt.shared` is core's `RttSpec.Quic.State`. Also: `Rtt` and `initialRtt` are defined after `Machine` (QuicConnEngineSpec ~1950), so they must move above it for the new `rtt` field; quic-endpoint keeps its own `pto` per binding from `ConnectionPort.currentPto` and does not import the connection; QuicStreamsConnInterface reads `s.pto` once (a `Machine.pto` function keeps it). Tasks 3 and 4, `packet_settles_by`, `quiet_sends_bounded`, the window half of `FirstRoom` and QUIC-H2's higher-key case wait on it.

## Q2-2, transport-parameters half: fixed

- RFC re-read (RFC 9000 18, 18.1, 18.2, 7.4). QuicProtoSpec now states the grammar (the header's "Left out" entry said it would get its own spec; it is here): `TransportParameterEnc` (Figure 21), `TransportParametersEnc` (Figure 20), `IntegerValue` (18.2: one varint), `PreferredAddress`, `PreferredAddressEnc` (Figure 22), `PreferredAddress.offered` (an all-zero family is not offered), `parameterValue`. Theorems: `varint_nonempty`, `varint_front`, `integer_value_unique`, `parameter_nonempty`, `parameter_front`, `transport_parameters_unique`. Examples: a two-parameter body; a varint with a trailing byte is no integer value.
- QuicConnProtocol: `IntegerParameter` (with the 18.2 defaults), `ParametersDecode sender ps p` (identifiers in order, so a repeat reaches `ParameterValues`'s `Nodup`; integers; IDs and reset token as bytes; disable_active_migration zero-length; preferred_address; version_information `.parsed` when `VersionInformationParsed` holds, else `.malformed`), `integer_parameter_unique`. Put there, not in the engine spec, because QuicConnEngineSpec imports only `QuicProtoSpec.Version`/`Types`.
- QuicTlsFit: `PeerExtensions` (a server reads a ClientHello, a client EncryptedExtensions), `ParametersFrom svc run` (every `.parameters p` is the `ParametersDecode` of the extension 57 data of a peer message TLS took), `service_credit`, `changed_credit_unfit` (the changed-credit witness: a record whose initial_max_data differs from the bytes TLS took breaks the fit, through uniqueness), `sampleParameters`/`sampleBody`/`sampleRecord`, `sample_encoded`, `sample_decodes`, `sample_values` (passes `ParameterValues .server`), `sample_not_double`.
- Found, not fixed (engine interface): a body with no reading (RFC 9000 7.4: TRANSPORT_PARAMETER_ERROR) has no event. The connection learns parameters only as a decoded `Parameters` (`Event.parameters`), so no step closes on a malformed extension 57. Needs an event (or a decode inside the step) when `Step` is next changed; flag for Fable with task 2.

## `handshakeRun` part 1 (Fable's decision, `crm/ideas/quic-handshakerun-decision-fable-20261118.md`)

Re-confirmed first: QUIC mode has no record endpoint (`EventStep` only), so `Path.drain` does not apply. RFC quotes checked against the RFC text: RFC 9001 sections 3, 4.1.3 ("Each time that TLS is provided with new data..."), 4.1.4 ("As keys at a given encryption level...", "However, a TLS implementation could perform some of its processing asynchronously"), RFC 8446 4.6.1.

- New QuicTlsQuiet.lean (lakefile entry added): `secretOf`, `Secrets`, `StageAt`, `TlsQuiet` (engine choice, RFC 9001 4.1.3, 4.1.4). "Moves to TLS" section with Fable's `QuicTlsService.Quiet` unchanged, `clientState1_is`, `handshakeService_not_quiet_zero`, `handshakeService_quiet_one`. The TLS lane moves these into TlsQuicInterface/TlsQuicServiceExample and deletes them here.
- `helloTrace`: `exampleStart`, `.write .initial exampleBytes` (128 bytes, TLS's `handshakeService` ClientHello), `.send .initial 0 1200` with `[.crypto 0 exampleBytes] ++ pad 1032` (PacketBytes 1200 with an 8-byte DCID and 1-byte SCID), `.flush 1200`, `.clock 1`. `hello_advances` (step 3 moves the clock), `hello_stage` (position 1), `hello_tls_quiet`.
- `unsentHelloTrace`: `.clock 1` straight after `initial` (`unsentClock`: Fable's open point, `Step.clock` accepts it). `unsent_hello_not_quiet`: position 0 owes the ClientHello, every later position has handed it over while `TlsSent` is empty.
- Fable's quiet set [1, 4, 5, 6, 7, 11]: read against the states, it matches (0 is `LocalTurn`; 2, 3 hold unreported handshake secrets; 8, 9 are `clientStart`; 10 holds the unreported client application secret). Only `Quiet 1` and `¬ Quiet 0` are proved; the full `↔` (and the check that `clientState7` keeps the handshake secrets reported at events 2 and 3) is TLS's, with `handshake_tls_quiet`.
- Not done: `handshake_tls_quiet`, `heldFinishedTrace` (with `handshakeRun`, after task 2); `tls_handoff_enabled`.

## S6/S4 witnesses

- Witness 2 (endpoint, QuicEndpointIssueWitness): a client binding under `source` opens (ID `be8 0`), takes the server's Initial (counter to 2), `processed`, `peerParameters`, `issueId` twice (`be8 2`, `be8 3`). `issueRun : IssueRun source issuePort i0 [be8 0, be8 2, be8 3] i6` from `i0_reachable`; `two_issues` from `fresh_never_repeats`.
- Witnesses 3 and 4 (connection) not done. `Step.issue` needs only `Live` and `parameters = some p`, but the scenario's `RETIRE_CONNECTION_ID 1` arrives in a 1-RTT packet (RFC 9000 19.16, `FrameAllowed`), which needs a run through the handshake to 1-RTT keys and completion (RFC 9001 5.7), plus a sent NEW_CONNECTION_ID (`localSentBound`). That is `handshakeRun`'s run; build it with `handshakeRun` after task 2 so the send proofs are written once against the new `Step.send`.

## Changed statements

- None weakened. New definitions only: `ParametersDecode`, `ParametersFrom`, `TlsQuiet` and the grammar.
- Liveness brief task 5 part 1, "no queued output, discharged from `Path.drain`", is replaced by `TlsQuiet` with `Quiet` (Fable's decision). Neither stronger nor weaker: the old one had no statement.

## Engine definitions changed (for the Codex QUIC engine lane)

- No `Step` change. New spec-side definitions: QuicProtoSpec's transport-parameter grammar; `IntegerParameter`, `ParametersDecode` (QuicConnProtocol). Rust consequence: the parameters handed to the connection are exactly `ParametersDecode` of the extension 57 bytes TLS took (defaults per RFC 9000 18.2; a malformed value is TRANSPORT_PARAMETER_ERROR, which today has no event, see Q2-2 above).
- `TlsQuiet` is an engine choice on the TLS side: when the clock moves forward on a live connection, everything TLS produced has been handed to the connection.

## Verdicts

- Q2-2: fixed (both halves), with the malformed-body interface gap above.
- 1441 QUIC-H1/H2, Q2-1, Q2-5, Q2-8 to Q2-14: as round 14 (no change to the code they read). No new GPT-6.2-Astra hint since 1441.

## Not done (order for round 16)

1. Finish liveness task 2 on `rebuild/quic-complete-task2` from `026d234e98` (order above), then land it on this branch as one commit. Ask Fable about an event for a malformed extension 57.
2. Tasks 3 and 4, `packet_settles_by`, `quiet_sends_bounded`, window half of `FirstRoom`, QUIC-H2's higher-key case.
3. `handshakeRun` with `handshake_tls_quiet`, `heldFinishedTrace`; on the same run, S6/S4 witnesses 3 and 4.
4. The S8 liveness brief; the seal at the protection boundary (1441 QUIC-H1).

# QUIC complete: handoff (round 14, 2026-11-18)

Same branch and worktree. Nothing pushed. Scratch, logs, commit messages: `.fictionet-comp-work/quic-r14-scratch/` (`lean.sh <pkg> <abs log> [targets]`).

## Commits

- `3f99d6bf04` Q2-2, ALPN half: completion carries the ALPN TLS selected.
- `a5530281ea` Fable's Length-width decision (shortest Length kept).
- `ab9f299f11` hourly review 1441 QUIC-H1: the sizing lemma builds the packet of the send's own header.
- `749afeac7c` hourly review 1441 QUIC-H2: a client's later Initial ACK takes one row when it may carry a PING.
- `e0efc472b1` `laterOwed` witness (1441 QUIC-H2).
- `0d929dd2fa` `elicitRun`.

Built with `lake build --wfail`: quic-conn (whole package) and quic-streams at `0d929dd2fa`. quic-endpoint does not depend on quic-conn; specs/tracecheck does not import the connection spec. Every new theorem prints only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `admit`, `axiom` or `native_decide`.

## Gate

Round 13's gate of `8889352265` was running on the Mac at the end of this round (log `force-all/mac-gate-logs/888935226592925e1761c09d18c6866134b8b2de.log`, no result yet). This round's tip is gated once with the four packages; see the CRM note for the result.

## Task 1: Fable's Length-width decision (`crm/ideas/quic-length-width-decision-fable-20261118.md`)

Re-confirmed: `PacketBytes` charges `VarintBytes` for the Length; `ack_to_zero_bytes` gives 39; `exhaust` and `keysExhausted` are refuted at `ampExact`. Done: the `PacketBytes` doc comment (Fable's text); `two_byte_length_no_step` (no step sends the ACK-only Initial charged 40 bytes); `length_gap` (`VarintBytes body + body` is never 65, 16386 or 16387); the round 13 "Rust consequences" line below now states the decision and drops the header-field option.

## Task 2: Q2-2

- **ALPN half: fixed.** `CompletesFrom` now asks for a TLS state with both Finished flags whose `selectedAlpn` is the completion's `protocol` (stronger fit; RFC 9001 4.1.1, 8.1). `service_completes` also concludes `svc.completed = true`. New: `service_protocol`, `other_protocol_unfit` (a second accepted name breaks the fit when every completed state selected another), `established_protocol`. A concrete transcript check waits for `handshakeRun`.
- **Transport-parameters half: confirmed, not fixed.** Nothing ties the `.parameters p` record (`Step.parameters`) to the extension 57 body TLS took, and QuicProtoSpec has no RFC 9000 section 18 grammar to decode it. Fix: a transport-parameters grammar in the protocol spec, then a fit `ParametersFrom svc run` (each `.parameters p` is the decoding of extension 57 of a ClientHello or EncryptedExtensions in `svc.received`), with a changed-credit witness.

## Hourly review 20261118-1441, re-confirmed

- **QUIC-H1: confirmed, fixed.** `packet_bytes_image` built `.oneRtt false 0 false …` whatever Key Phase `Step.send` required, and took a free version. New `ImagePacket` (RFC 9000 17.2, 17.2.2, 17.2.4, 17.3.1: version, IDs, token, number and width, Key Phase, spin bit, Reserved Bits 0) and `SendPacket`. `packet_bytes_image` takes `keyPhase` and images exactly that packet, for either spin bit. `send_image` takes `named : Version.ofWire? s.version = some v` and concludes `ofWire? header.version = some v`, the 1-RTT Key Phase of the current generation, and the image of `SendPacket`. Witnesses: `odd_phase_image` (Key Phase 1, first byte 0x44), `v2_handshake_image` (Version field 0x6b3343cf). `edge_initial_image`/`over_initial_image` now name their packet. Not done: instantiating `sealed` with the actual seal at the protection boundary.
- **QUIC-H2: confirmed, fixed for the case it names.** `initialRoom`'s row conjunct is now `sentLimit - (if Handshake or 1-RTT write key then 2 else 1)` (weaker hypothesis). With no higher write key, `ack_enabled` sends ACK + PING + PADDING (RFC 9001 4.9 restricts only previous levels), which takes one row. Witness `laterOwed` (`c3` with `sentLimit 2` receives a server Initial with a PING): `later_owed_reachable`, `later_owed_due`, `later_owed_held`, `later_owed_old_room_fails`, `later_owed_enabled`. Not done: the higher-key case's progress path (needs liveness task 2).

## Task 3: `elicitRun`

`ackOnlyThree` replayed under `ecfg := { cfg with elicitGap := 2 }` (`e0`..`e6`; copied, since `Step` never reads `elicitGap`). `elicit_due` (two numbers used, none acknowledged, nothing ack-eliciting outstanding), `default_gap_not_due` (the same run under `cfg` owes nothing), `elicit_run_enabled` (from `elicit_enabled`, every hypothesis discharged).

## Changed statements

- `CompletesFrom`: stronger (protocol is TLS's selection; RFC 9001 8.1). `service_completes`: stronger conclusion.
- `packet_bytes_image`: new argument `keyPhase`, conclusion names the packet (stronger). `send_image`: new hypothesis `named` (the version `v` is the connection's), conclusion names the packet and adds the version and Key Phase facts.
- `ack_enabled.initialRoom`: weaker (one row when no higher write key; RFC 9001 4.9, RFC 9000 14.1).
- `edge_initial_image`, `over_initial_image`: stronger (concrete packet).

## Engine definitions changed (for the Codex QUIC engine lane)

- No `Step` change. `PacketBytes` doc comment only (Fable's decision: shortest Length).
- New spec-side definitions (QuicConnProtocol, not engine premises): `ImagePacket`, `SendPacket`. The Rust's wire writer should write the spin bit as it likes, Reserved Bits 0, and the Key Phase `Step.send` fixes.
- Duty-level: a client's later Initial ACK with no Handshake or 1-RTT write key may carry a PING (ACK + PING + PADDING to 1200).

## Verdicts (re-confirmed this round at the tip)

- Q2-1: the two counterexamples are closed upstream (TLS merge): `FreshState` pins the first state to the engine's initial state (both Finished flags false), and `EventStep.took` needs `Good (handshakeChecks …)`, which checks verify_data (alert 51, TlsEngineSpec 1718). The positive half (a valid exchange establishes) is `handshakeRun`.
- Q2-2: ALPN fixed; parameters confirmed (above).
- Q2-5: confirmed. `recordSend` keeps no row for an ACK-only packet; `RttSample` requires the largest's row. Brief: do not spend time on it.
- Q2-8: confirmed. `SpaceFlight` sums over `List.range (s.next space)`; `ImmediateAck` scans `List.range (Expected s p.space)` from 0 (item A/D).
- Q2-9: confirmed. Streams `retire` keeps the row; `Names.lower` requires every lower name's row; `createdIds` materializes every implicit open.
- Q2-10: confirmed. `wire_sendable` concludes a per-frame predicate; no theorem yields a packet carrying a written byte.
- Q2-11: confirmed. `QuicStreamsHttp3Fit` proves ID ranges only; no ticket correlation.
- Q2-12: confirmed. A new empty STREAM needs only `offset ≤ s.emitted`.
- Q2-13: confirmed. `writeBlockedNotified` is cleared only by a new write (QuicStreamsEngineSpec 1050).
- Q2-14: confirmed. `ReadsInto`/`AlertsOn` quantify over encodings of typed bodies; a framed malformed body is never asked about, though TLS's `RefusedWith` now covers raw bytes with alert 50.

## Not done (order for round 15)

1. Liveness task 2 (RFC 9002 sender state into `Machine`, one commit) not started. Fable sizes it at two rounds, and the brief wants it as one `Step` commit, so it should start at the beginning of a round, not mid-round. Tasks 3 and 4, `quiet_sends_bounded`, the window half of `FirstRoom`, and the 1441 QUIC-H2 higher-key case all wait on it.
2. `handshakeRun` part 1 (the TLS fit predicate): needs a design choice. `QuicTlsService` is a walk with no clock or output queue, while `Path.drain` is about the `TlsProgress` endpoint's effect queue. "No queued output at a clock-forward step" needs a map from connection steps to walk positions (how many TLS events have happened by step `n`), which neither interface has. **Fable decision**: add that stage map to the fit, or state the predicate over the `TlsProgress` endpoint and relate it to `QuicTlsService`.
3. S6/S4 witnesses 2 to 4; the S8 liveness brief; Q2-2 parameters (grammar first); the seal at the protection boundary (1441 QUIC-H1).

# QUIC complete: handoff (round 13, 2026-11-18)

Same branch and worktree. Nothing pushed. Scratch, logs, commit messages: `.fictionet-comp-work/quic-r13-scratch/` (`lean.sh <pkg> <abs log> [targets]`, which sources `cand6j-env.sh` from inside the worktree with no overrides).

## Commits

- `8889352265` S5: a packet is charged its encoded size (QUIC-H1, QUIC-H2). Built with `lake build --wfail`: quic-conn (whole package), quic-streams, specs/tracecheck. quic-endpoint does not depend on quic-conn and is unchanged. New theorems print only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `admit`, `axiom` or `native_decide`.
- `f8a954d7a8` task 2, first half: `firstRun`/`owedFirst` and `noHello` (QuicConnDutiesWitness). Built with `lake build --wfail`; nothing imports the file.

## Gate

Passed, exit 0 after 3030 s: `mac-gate.sh 8889352265 engines/quic-conn/verification engines/quic-endpoint/verification engines/quic-streams/verification specs/tracecheck`.

## RFC re-confirmed before S5

- RFC 9000 8.1: the limit is on bytes sent ("three times the amount of data received"), so the charge must be the packet's real size.
- RFC 9000 14.1: Initial datagrams reach 1200 bytes "adding PADDING frames as necessary"; 19.1: PADDING is a one-byte frame. So a padded packet lists its PADDING frames, and (RFC 9002 2) is in flight.
- RFC 9000 17.2, 17.2.2: long header layout; Token Length and Length are varints; Length covers the Packet Number and Payload. 16: "Values do not need to be encoded on the minimum number of bytes" (so shortest form is an engine choice).
- RFC 9000 17.2.5, 8.1.2: the Retry token is repeated in every later Initial; no RFC limit on it.
- RFC 9001 5.3 (16-byte tag for every AEAD of v1/v2), 5.4.2 (packet number plus protected payload at least 20 bytes).

## S5 (QuicConnEngineSpec, QuicConnProtocol, QuicConnDuties)

- `VarintBytes`, `FrameBytes`, `FramesBytes`, `TagBytes`, `PacketBytes`, `SampleRoom`. `MinPacketBytes` deleted.
- `Step.send` and `Coalescable`: `packetSize` requires `bytes = PacketBytes space dcid scid token (bits / 8) (FramesBytes frames) ∧ SampleRoom ...` (was `MinPacketBytes ≤ bytes`).
- The sizing lemma (QuicConnProtocol): `frame_image`, `frames_image`, `packet_bytes_image` (the protocol spec's `FramesEnc` and `PacketImage` of the protected packet, exactly `PacketBytes` long), `send_image` (at any send, exactly `bytes`).
- `InitialTokenFits`: room in 1200 bytes for the first Initial with `InitialDutyFrames` (an ACK with one gap and ECN counts, every integer eight bytes, plus a one-byte CRYPTO frame: 70 bytes) and a four-byte packet number, for any server ID up to 20 bytes. `initial_token_fits_iff`: `119 + localId + VarintBytes token + token ≤ 1200`. For an 8-byte client ID the boundary is a 1071-byte token (packet exactly 1200), and 1072 is refused (1201).
- Duties: `ackFor` (the ACK of `number` and the largest processed packet, `ackShape`, at most 66 bytes), `AckTop`, `dutyHeader` (four-byte packet number, `number_encoding_four`), `DutyBytes`, `padCount`, `pad_initial`, `duty_le`, `duty_send` (one lemma for every duty packet; replaces `eliciting_send` and the inline ACK-only proof). `AckBytes s space c number top` and `ProbeBytes s space c acks` are the exact size of the packet each lemma sends.

### Changed statements (each with its reason)

- `Step.send.packetSize`, `Coalescable`: exact size (fewer behaviors; RFC 9000 8.1, 12.4, 14.1, 17.2, 19; RFC 9001 5.3, 5.4.2).
- `InitialTokenFits`: room for the duty frames, from the encoding (fewer tokens; RFC 9000 8.1.2, 14.1, 17.2.2). `initial_token_fits_iff` restated.
- `ack_enabled`: `cid : ∃ c, ∀ top, AckTop s space top → AckPath s c (AckBytes s space c number top)` (exact size of the packet sent; RFC 9000 8.1). New hypothesis `initialRoom : client → initial → ¬ FirstOwed → (inFlight + 1200 ≤ window ∨ recoveryCredit) ∧ AtMost (SentHeld s) (sentLimit - 2)`: a client's later Initial ACK carries PADDING to 1200 bytes (RFC 9000 14.1), so it is in flight (RFC 9002 2) and congestion controlled (RFC 9002 7). This is round 10's stated S5 condition and Fable's started decision ("That condition applies to the not-first case").
- `ping_send`, `probe_enabled`, `elicit_enabled`: `cid : ∃ c, ∀ acks, ProbeAcks s space acks → AckPath s c (ProbeBytes s space c acks)` (exact size; RFC 9000 8.1). The piggybacked ACK now covers the largest processed packet (`ackFor top top`), which `ackPiggyback`, `TruthfulAck` and `AckCurrent` allow.
- `ElicitShape` gains PADDING.
- Witness sizes: client Initial packets list their PADDING (`pad`), server ACK-only Initial packets are 39 bytes (were 100), the small client Initial is 49 bytes (was 100). `long_token_old_rule` restated over `PacketBytes`.

### Witnesses (QuicConnTrackedWitness, QuicConnDutiesWitness)

- `edge_sizes`, `edge_token_fits`, `retry_edge_taken`, `retry_over_ignored`, `retry_long_ignored`, `long_token_old_rule`.
- `edge_initial_image`, `over_initial_image`: the protocol `PacketImage` of the first Initial with its duty frames is exactly 1200 bytes with the 1071-byte token and 1201 with the 1072-byte one (QUIC-H1 from the grammar).
- `ack_to_zero_bytes`, `amp_exact_taken`, `amp_short_refused`: the 39-byte ACK-only packet is sent with exactly 39 bytes of amplification room and refused with 38, whatever size the event names (QUIC-H2 at the step). `ampExact`/`ampShort` are hand-built from `s1`, not proved reachable.

## Task 2: `firstRun` and `noHello` (QuicConnDutiesWitness)

- `r4`, `retry3`: `c3` (ClientHello sent in Initial 0 and flushed) takes `.retry retryPeer shortToken`; its Initial table is emptied. `Routable` accepts the server Initial that follows (no fallback needed).
- `q0`, `recvQ0`, `owedFirst`, `owed_first_reachable`, `owed_first_due`: a server Initial 0 with a PING; `Due owedFirst (.ack .initial 0)` and `FirstOwed owedFirst .initial`.
- `owed_first_enabled`: `Enabled owedFirst (.ack .initial 0)`, obtained from `ack_enabled` with every hypothesis discharged on the concrete reachable state (the window half of `FirstRoom` holds there: nothing in flight after the Retry).
- `first_ack_only_refused`: no ACK-only Initial is transmitted at `owedFirst` (the reason for `first`).
- `noHello`, `no_hello_reachable`, `no_hello_stuck`: the same packet reaches `c0` before the ClientHello is written: the ACK is due, `HelloWritten` fails, and nothing meets the duty.

## Verdicts

- QUIC-H1: fixed. The token bound is derived from the encoded first Initial; boundary and first rejection are theorems against the protocol grammar.
- QUIC-H2: fixed. The charge is the encoded size; the duty lemmas ask for exactly the room of the packet they send; exact room and one byte less are checked at the step.

## Engine definitions changed (for the Codex QUIC engine lane)

- New: `VarintBytes`, `FrameBytes`, `FramesBytes`, `TagBytes`, `PacketBytes`, `SampleRoom`, `InitialDutyFrames`. Deleted: `MinPacketBytes`.
- `Step.send` (`packetSize`) and `Coalescable`: the charged `bytes` is the encoded size, and packet number plus frames are at least 4 bytes.
- `InitialTokenFits` (used by `Step.retry`, `Step.noRetry`, the client start condition): `119 + localId + varint(token length) + token ≤ 1200`.
- Rust consequences: every varint in the shortest form, including Token Length and the long-header Length field (shortest by Fable's Length-width decision, `crm/ideas/quic-length-width-decision-fable-20261118.md`: the engine sizes the packet first and writes the Length with the shortest varint; no fixed-width writer, no back-patching. With the shortest Length, the Length field plus what it covers never takes 65, 16386 or 16387 bytes (`length_gap`), so fill a long-header room with that decision's three-case rule); STREAM frames always carry Length and carry Offset only when it is nonzero; the 16-byte tag counts; a padded Initial lists its PADDING frames and is tracked in flight.

## Not done (order for round 14)

1. Task 2, rest: `elicitRun` (the server run of QuicConnTrackedWitness replayed from `initial .server` with `{ cfg with elicitGap := 2 }`: after two ACK-only Initial packets `.elicit .initial` is due, and `elicit_enabled` gives the PING, padded to 1200 bytes). The existing run is written against `cfg`; copy `s0`..`s7` with the new config, or prove once that a config differing only in `elicitGap` steps the same.
2. Liveness tasks 2 to 4: `packet_settles_by`, the new `.recovery`, `quiet_sends_bounded`, the window half of `FirstRoom`.
3. `handshakeRun` (TLS fit predicate first), S6/S4 witnesses 2 to 4, the S8 liveness brief; Q2-1, Q2-2, Q2-5, Q2-8 to Q2-14 not re-confirmed.

# QUIC complete: handoff (round 12, 2026-11-18)

Same branch and worktree. Nothing pushed. Scratch, logs, commit messages: `.fictionet-comp-work/quic-r12-scratch/` (`lean.sh <pkg> <abs log> [targets]`, which sources `cand6j-env.sh` from inside the worktree with no overrides).

## Commits

- `ed3bbe8986` `ProbeFacts`, `SendWritten`, `FirstOwed`, `HelloWritten`, `hello_ready`.
- `2a12860c73` merge of TLS `rebuild/tls-complete-history` `d0a248dc51` (`GreaseFree` in `Supported`, RFC 8701). QuicTlsFit and QuicTlsFitReceive build unchanged. HANDOFF.md kept as this lane's.
- `746e2e40c7` `probe_enabled`; `ack_enabled` takes `first` in place of `started`; `ack_frame_exists`, `eliciting_send`.
- `af0cfece69` peer connection IDs are at most 20 bytes; `AckPath` drops the bound.
- `3f5b7e9e53` `first_send_starts`, `first_rows_empty`, `first_room_rows`.
- `7161d4194d` Fable's remaining witnesses; `skip_far_no_transmit`, `first_needs_crypto`, `no_hello_no_initial`. Also renames the length invariant to `reachable_peer_ids_short`: `af0cfece69` and `3f5b7e9e53` do not build `QuicConnBound` (name clash with Bound's `reachable_peer_ids`), so gate the tip, not those two.
- `16fd738931` `Duty.elicit`, `elicit_enabled`, `ping_send`.
- `d74aacb561` `ack_largest_monotone`.

Tip built with `lake build --wfail`: quic-conn (whole package), quic-endpoint, quic-streams, specs/tracecheck (the last three at `16fd738931`; `d74aacb561` adds theorems to QuicConnDuties only, and quic-conn was rebuilt whole there). New theorems print only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `admit`, `axiom` or `native_decide`.

## Gate

Not run: the Mac is paused for 8q (mac-gate.sh exits 75). When reopened, gate the tip in one run: `mac-gate.sh <tip> engines/quic-conn/verification engines/quic-endpoint/verification engines/quic-streams/verification specs/tracecheck`.

## Task 1: `probe_enabled` (QuicConnDuties)

- `ProbeFacts`, `reachable_probe_facts`: `probeOwed = some .application → ConfirmedOrDone phase` (RFC 9002 6.2.1, `Step.probe`'s `confirmation`; stronger than "not handshaking"), and the sent-record invariant `DoneOwner s → DoneServer s`: HANDSHAKE_DONE is pending, or carried by a sent row, only for a server whose phase is confirmed or ended (RFC 9001 4.1.2, RFC 9000 19.20, 13.3). Re-confirmed first: `loseFrame .handshakeDone` sets `donePending` from a lost row, so the row invariant is needed.
- `ack_frame_exists`: the ACK frame of `ack_enabled`, factored out.
- `eliciting_send`: an ack-eliciting packet of PING, HANDSHAKE_DONE, CRYPTO and ACK frames passes every `Step.send` premise.
- `ping_send`: PING plus the owed ACK (13.2.1) plus HANDSHAKE_DONE while pending (RFC 9001 4.1.2), or, as a client's first Initial, CRYPTO 0 (17.2.2).
- `probe_enabled`: `Enabled s (.probe space) ∨ (2^62 - 1 ≤ next ∧ the send closes silently)`.

## Fable's `started` decision (crm/ideas/quic-ack-started-decision-fable-20261118.md), re-confirmed against the code

- `started` removed. `ack_enabled` takes `first : FirstOwed s space → HelloWritten s ∧ FirstRoom s`; in that state the ACK rides with `CRYPTO 0 [b]` at 1200 bytes. `probe_enabled` and `elicit_enabled` take `first : FirstOwed s space → HelloWritten s`. Confirmed: rows are written only for `Tracked` packets and removed only by `discard` and `Step.retry`.
- `send_data_written`, `hello_ready` (via `SendWritten`: `Step.write` is the only writer of `sendData`/`sendOffset`).
- `first_send_starts`, `ClientRows`, `first_rows_empty`, `first_room_rows`: the row half of `FirstRoom` is a theorem while handshaking. **Window half not proved**: no invariant ties `inFlight` to the rows between `.recovery` reports. It stays a hypothesis (recovery's).
- `reachable_peer_ids_short`, `usable_short` (QuicConnMemory): every stored peer ID passed the RFC's own check (`InitialChoice`, `Routable` 17.2, NEW_CONNECTION_ID via `WellFormedFrame` carried through `Frames` from `Step.receive`'s `encoded` 19.15, preferred_address via `ParameterValues` 18.2, `Step.retry`'s `cid` 17.2). No store point lacked its check; no `Step` change. `AckPath` lost `cid.length ≤ 20`.
- `first_needs_crypto`, `no_hello_no_initial` (the `noHello` failure as a general theorem: before TLS writes a ClientHello byte, no first Initial is transmitted).
- Not done: the concrete `firstRun`/`owedFirst` witness (`owed_first_enabled`, `first_ack_only_refused`) and the concrete `noHello` run. `first_needs_crypto` is the general form of `first_ack_only_refused`.

## Task 2: rest of decision 1

- Part C: `Local.elicitGap` (default 2^14, Fable's number), `LocalValid` gains `1 ≤ elicitGap ∧ elicitGap ≤ 2^30`, `GapTo`, `ElicitingAbove`, `Duty.elicit` (untimed), `Due`, `Meets`, `elicit_enabled`. Not done: `elicitRun` (needs the server run replayed with `elicitGap := 2`; the existing run bakes in `cfg`).
- `ack_largest_monotone` with `step_processed`, `sent_frame_valid`, `covers_le_top`. `forget` does not break "processed stays processed": it raises a floor and keeps `received`.
- `quiet_sends_bounded`: waits for liveness task 2 (`Step.lost`'s `LossAllowed`), not started.

## Task 3: Fable's remaining witnesses (QuicConnDutiesWitness)

- `skip_one_taken`, `skip_two_refused`, `skip_two_reserved` (from `c3`, next 1: Initial 2 is a step, Initial 3 transmits nothing, `Reserve` alone took it); general `skip_far_no_transmit`.
- `gapState`: `gap_due`, `gap_not_enabled`, `gap_not_encodable`.
- `ecnFullState`: `ecn_full`, `ecn_full_discarded` (`Step.discardPacket`), `ecn_full_kept`, `ecn_full_ack_encodes`.
- `lateState`: `old_delay_unencodable` (the old `AckDelay`), `new_delay_fits`.
- `pendingTop`: `pending_top_old_none` (no ACK under the old `TruthfulAck`), `pending_top_ack_ok` (the ACK of 0 is a legal frame now), `pending_top_due`, `pending_top_process`. `Enabled pendingTop (.ack .application 0)` itself is not shown (hand-built, not `Reachable`).
- `retry_long_id_ignored`.
- All four states are hand-built and not proved reachable.

## Changed statements (each with its reason)

- `ack_enabled`: `started` → `first` (Fable; RFC 9000 13.2.1, 14.1, 17.2.2, 17.2.5.3).
- `AckPath`: loses `cid.length ≤ 20` (now `usable_short`; RFC 9000 17.2, 19.15).
- `probe_enabled`: Fable's hypotheses plus `cid : ∃ c, AckPath s c (ProbeBytes s space c)` (`Sendable` has no `preferredId` condition and no size for the packet; RFC 9000 9.5, 8.1, 14.1) and `first` (Fable's started decision).
- `hello_ready` gains `live` (`SendFrame` refuses CRYPTO while closing, RFC 9000 10.2).
- `first_send_starts` gains the disjunct `¬ Live t.phase` (`Step.exhaust` and `Step.keysExhausted` are `.send` events that keep the table; RFC 9000 12.3, RFC 9001 6.6).
- `Due .elicit` (narrower than Fable's): no higher write keys (RFC 9001 4.9: only ACK and CRYPTO at a previous level, a PING only as a probe) and `applicationReady`.
- Name: `reachable_peer_ids` → `reachable_peer_ids_short` (Bound already has `reachable_peer_ids`).

## Engine definitions changed (for the Codex QUIC engine lane)

- `Local` gains `elicitGap : Nat := 2^14`; `LocalValid` gains `1 ≤ config.elicitGap ∧ config.elicitGap ≤ 2^30` (after `2 ≤ config.sentLimit`).
- No `Step` change this round. Duty-level additions (`Duty.elicit`, `GapTo`, `ElicitingAbove`) are in QuicConnDuties: the engine owes the PING when `Due .elicit` holds.

## Review findings (hourly GPT-6.2-Astra, 20261118-1318), re-confirmed

- **QUIC-H1: confirmed.** `MinPacketBytes .initial` counts one byte for the Token Length varint; a token of 64 bytes or more needs two (RFC 9000 16), so `InitialTokenFits` admits tokens one byte too long, and it leaves no room for the CRYPTO frame the first Initial must carry. The witnesses `retry_short_taken`/`long_token_old_rule` compare in the same lower-bound model. Root cause: `bytes` is not tied to the encoded packet (S5). Fable decision 5 already says `InitialTokenFits` is restated when S5 lands; fix it there, from the Initial grammar.
- **QUIC-H2: confirmed (first half).** For a short-header ACK-only packet, `AckBytes = MinPacketBytes .application = 21 + dcid`, while the real packet with an ACK_ECN frame needs at least `1 + dcid + 1 + 8 + 16 = 26 + dcid`. So `AckPath`'s amplification room can be smaller than the real packet. Same root cause (S5); the fix is to derive the charge from the encoded frames, and to reuse it for `probe_enabled`/`elicit_enabled`. The second half (`started` is sender-controlled) is fixed this round by Fable's decision (`first`, `first_send_starts`).

## Not done

- Task 4, `handshakeRun`: blocked on liveness tasks 2 to 4 (`.recovery` in its new form, `packet_settles_by`), which the design's step 6 requires. Its part 1 (the fit predicate "no queued TLS output at a clock-forward step", from `Path.drain`) not started.
- Task 5, S6/S4 witnesses 2 to 4: not started.
- Task 6, the liveness brief from S8: not started; Q2-1, Q2-2, Q2-5, Q2-8 to Q2-14 not re-confirmed.
- `firstRun`/`owedFirst`, `elicitRun`, the window half of `FirstRoom`, `quiet_sends_bounded`, S5 (which carries H1 and H2).

# QUIC complete: handoff (round 11, 2026-11-18)

Same branch and worktree. Nothing pushed. Scratch, logs, commit messages: `.fictionet-comp-work/quic-r11-scratch/` (`lean.sh <pkg> <abs log> [targets]`, which sources `cand6j-env.sh` from inside the worktree with no overrides).

## Commits

- `dce700292f` Fable decisions 4, 5 and 3.
- `3d16f50f83` Fable decisions 2 and 1 (parts A and B).
- `d5a681c543` `ack_enabled`.
- `22e2db1d8f` merge of TLS `rebuild/tls-complete-history` at its tip `10c7d4d251` (contains `3ce2061eb7` and `b75eac67aa`); QuicTlsFit* updated.
- `dd7f7a3cf2` decision 5 witnesses.

Each built with `lake build --wfail`: quic-conn (whole package), quic-streams, specs/tracecheck; quic-endpoint at the merge. New theorems print only `propext`, `Classical.choice`, `Quot.sound` (some fewer).

## Gate

Not run: the Mac is paused for 8q (mac-gate.sh exits 75). When reopened, gate the tip in one run: `mac-gate.sh <tip> engines/quic-conn/verification engines/quic-endpoint/verification engines/quic-streams/verification specs/tracecheck`.

## Fable's five decisions: re-confirmed, then done

| # | Re-confirmed at `cdbb61fada` | Done |
| --- | --- | --- |
| 4 | `AckDelay` pinned the exact delay; `WellFormedFrame` needs it below 2^62. No invariant bounded `ecnCounts`; only `recordReceive` writes them. | `AckDelay` caps at 2^62 - 1, `ack_delay_fits`. `EcnFull` joins `ReceiveFull`; `ecn_counts_fit` (QuicConnMemory). |
| 5 | `Step.retry`'s `tokenFits` was `token.length ≤ maxUdpPayload`; `initial`'s client token had no bound. | `InitialTokenFits`, `initial_token_fits_iff`; `Step.retry`/`noRetry` use it; `Reachable.start` and `Trace.start` carry it for a client; `token_fits`. Witnesses: `retry_short_taken`, `retry_long_ignored`, `long_token_old_rule` (QuicConnTrackedWitness). |
| 3 | `pending_largest_no_transmit` (round 10) shows the block. | `Processed`, `TruthfulAck` (MUSTs only), `AckCurrent` (engine choice, in `SendFrame`), `ackPiggyback` asks for an ACK only when a processed packet is owed, `Duty.process` (timed), `process_enabled`, `pending_not_acknowledged`. `pending_largest_no_transmit` deleted, `BoundaryContract.streams` deleted. |
| 2 | `Step.writeSecret` and `Step.readSecret` had no `versionKnown` premise. | `negotiated` on both; `ServerNegotiated`, `reachable_server_negotiated`, `server_keys_negotiated`, `server_configured_negotiated`; `read_secret_taken`/`write_secret_taken` gain `negotiated`, their reachable forms discharge it from `configured`. Examples on `versionExampleServer`: the write secret is a step after `convert` and none before. |
| 1 | `Reserve.next` takes any number at or above the counter. | Part A: `Encodable`, `encodable_iff`. Part B: `Step.send` and `Coalescable` gain `skip : number ≤ s.next space + 1`. Part C (`Duty.elicit`) not done. |

## `ack_enabled` (QuicConnDuties)

Proved: `Enabled s (.ack space number) ∨ Enabled s (.process space number) ∨ (2^62 - 1 ≤ s.next space ∧ the send closes silently)`. The ACK-only packet covers the owed packet and the largest processed one (`ack_ranges_exist`, `exists_top`), its size is `AckBytes` (1200 for a client's Initial, RFC 9000 14.1, otherwise `MinPacketBytes`).

New invariants it needed (QuicConnMemory): `AckFacts`/`reachable_ack_facts` (received numbers below 2^62, from `Routable`; a 1-RTT ACK is owed only after the handshake phase, from `Routable`; every path MTU at least 1200; the peer's maximum UDP payload at least 1200), `reachable_local_id` (local ID at most 20 bytes, a server's token empty). QuicConnDuties now imports QuicConnMemory.

### Changed statements against Fable's text (each found by the proof)

- `cid` is `AckPath s c (AckBytes s space c)`: Fable's three conjuncts plus `c.length ≤ 20` and `Step.send`'s `preferredId` condition (RFC 9000 9.5, 9.6), with the amplification room sized for the packet actually sent (`AckBytes`; RFC 9000 8.1, 14.1). `c.length ≤ 20` is true of every stored peer ID (RFC 9000 17.2, checked on receipt) but not yet proved as an invariant.
- New hypothesis `started : s.role = .client → space = .initial → ∃ k record, s.sent .initial k = some record`. **Fable decision.** `Step.send`'s `firstCrypto` (RFC 9000 17.2.2, the first Initial carries the ClientHello) demands CRYPTO at offset 0 in a client Initial while its Initial table is empty. That happens after a Retry (the table is cleared) or when a server Initial arrives before the client's first send. Then the ACK can ride only with the ClientHello, an in-flight packet that needs the window, a row and 1200 bytes. Options: keep `started` (the client's own first send, so engine-controlled), or add a disjunct "a crypto-carrying packet is enabled under `Sendable`".
- `applicationReady` needed no hypothesis: proved from `AckFacts.appOwed`.

## TLS merge (task 2)

- `service_missing_parameters` now concludes `∃ a, EndsNow … (.alert a)` (weaker; RFC 9001 8.2 and RFC 8446 4.2.1 are both MUSTs; TLS checks the hello first; 109 when 57 is the only fault, TLS's `missingTransport_fault`).
- `refusalService` goes through `RefusedWith` (states `[freshTls, erase freshTls]`, `receiveLevel` gone). `rxService`: Finished at Initial, alert 10 by `stateLevel`.
- `bareService` is TLS's `QuicExample.bareService`: the ClientHello missing only 57, refused with 109. `bare_ends` (alert 109) from `bare_alerts`; `bare_ends_some` from the general theorem.
- `handshakeRun` (task 5) not started.

## Engine definitions changed (for the Codex QUIC engine lane)

`AckDelay` (cap at 2^62 - 1; compute `(now - receivedAt) * 1000` in u128), `ReceiveFull` (+`EcnFull`), `TruthfulAck`, new `Processed`, `AckCurrent` (in `SendFrame`'s ACK arm), `Step.send` (`ackPiggyback` relaxed, new `skip`), `Coalescable` (same two), `Step.retry`/`Step.noRetry` (`InitialTokenFits`), `Step.readSecret`/`Step.writeSecret` (`negotiated`), `BoundaryContract.streams` deleted, start condition `InitialTokenFits` for a client's initial token.

## Not done

- `probe_enabled`. It needs, beyond `ack_enabled`'s facts: `donePending = true → role = server ∧ (Live → confirmed)` (`doneFirst`; `loseFrame .handshakeDone` can set `donePending` again, so this needs an invariant on sent records: only a confirmed server's packets carry HANDSHAKE_DONE), `probeOwed = some .application → phase ≠ handshaking` (`Step.probe`'s `confirmation`), and the piggybacked ACK frame (the `ack_enabled` construction, factored). Same `started` question.
- Decision 1 Part C (`Duty.elicit`, `elicit_enabled`, `elicitRun`), `quiet_sends_bounded` (after task 2), `ack_largest_monotone`.
- Witnesses still owed from the decision note: `pendingTop` (needs a 1-RTT run), `ecnFullState`, `gapState`, the old `AckDelay` failure, `skip`'s refused send.
- `handshakeRun` (task 5), S6/S4 witnesses 2 to 4, the liveness brief's order from S8; Q2-1, Q2-2, Q2-5, Q2-8 to Q2-14 not re-confirmed.
- No GPT-6.2-Astra speed review in the findings file yet.

# QUIC complete: handoff (round 10, 2026-11-18)

Same branch and worktree. Nothing pushed. Scratch, logs, commit messages: `.fictionet-comp-work/quic-r10-scratch/` (`lean.sh <pkg> <abs log> [targets]`, which sources `cand6j-env.sh` from inside the worktree with no overrides).

## Commits

- `67a94ea9b8` the escapes of `ack_enabled` and `probe_enabled`, as theorems (`QuicConnDuties.lean`, section "Sends the RFC forbids"). Built with `lake build --wfail` (QuicConnDuties); axioms `propext`, `Classical.choice`, `Quot.sound` (`pending_largest_no_ack`: `propext` only).

## Gate

Not run: the Mac is paused for 8q. When it is lifted: `mac-gate.sh 9f270bb7b3 …` then the tip, with `engines/quic-conn/verification engines/quic-endpoint/verification engines/quic-streams/verification specs/tracecheck`.

## Item 1: the escapes, decided from the RFC

Each escape is a state in which no `.send` of the space transmits, so `Meets` for `.ack`/`.probe` fails. Proved this round:

| Escape | Theorem | RFC | Verdict |
| --- | --- | --- | --- |
| numbers spent, `2^62 - 1 ≤ next` | `spent_no_transmit`, `spent_closes` | 9000 12.3 | Real exception, discharged by the RFC's alternative: the send event's `Step.exhaust` closes silently (`¬ Live` after). |
| 2^31 numbers past the largest acknowledged (2^32 with none) | `unencodable_no_transmit`, `unacked_unencodable_no_transmit` | 9000 17.1 | **Fable decision.** The RFC forbids the packet and gives no alternative. The gap grows by the connection's own sends, including the ACK-only packets the ACK duty forces, which the peer need not acknowledge (9000 13.2.4 only says a receiver "could send a PING ... occasionally"); only the peer's acknowledgments close it. |
| `versionKnown = false`, Handshake or 1-RTT | `version_unknown_no_transmit` | 9369 4.1, 9368 2.3 | Client: real exception, left only by the peer's packets (`recordReceive`: a differing version or server CRYPTO), so a hypothesis `space ≠ .initial → s.versionKnown = true` is peer-controlled. Under a real TLS it is unreachable (Handshake keys come from ServerHello, whose CRYPTO sets `versionKnown`); not proved, since `writeSecret` does not require it. Server: `versionKnown` is set by its own `convert` step, and `writeSecret .handshake` does not wait for it, so the server could hold Handshake keys and dodge. **Fable decision** for the server half (RFC 9368 2.3 orders selection before the reply, but `Step` does not). |
| client Initial ACK once S5 lands | (not yet a theorem; S5 first) | 9000 14.1, 9002 2, 7 | Real exception: a 1200-byte ACK-only Initial must carry PADDING, so it counts in flight, is congestion controlled and takes a row. Statement for S5: for `s.role = .client ∧ space = .initial`, hypotheses `s.inFlight + 1200 ≤ s.window ∨ s.recoveryCredit = true` and `AtMost (SentHeld s) (s.config.sentLimit - 2)` (stated capacities). Not needed while `bytes` is free. |
| `pathTooSmall` on the peer path | `too_small_no_transmit` | 9000 14.3 | Real exception, path-controlled ("MUST immediately cease sending ... except ... CONNECTION_CLOSE"; a live connection sends no close). Hypothesis `s.pathTooSmall s.peerAddress = false`. "MAY terminate" is a permission, not a discharge. |
| path below the smallest packet | — | 9000 14, 17.2.5.2, 8.1.2 | `pathMtu` never drops below 1200 (`ignoreMtu`), so only a client Initial whose token makes `MinPacketBytes .initial` exceed the path, the peer's maximum, or 2^11 under `largeConfidentiality`. The token comes from the peer (Retry, NEW_TOKEN); the RFC sets no token limit and requires it in every Initial. Peer-controlled hypothesis `MinPacketBytes .initial cid s.localId s.token ≤ …`; flagged with the decision below. |

Found this round while writing the ACK frame `ack_enabled` needs (`SendFrame`, `WellFormedFrame`):

- **Pending stream packet** (`pending_largest_no_ack`, `pending_largest_no_transmit`, RFC 9000 13.1 MUST): a packet whose STREAM frames the stream engine has not enqueued cannot be acknowledged. `TruthfulAck` also requires every ACK to cover the largest received number, which RFC 9000 19.3 only calls "usually" the case. Together: one pending packet at the top blocks every live packet of its space while any ACK is owed there (probes and stream data too). **Fable decision**: relax `TruthfulAck`'s last conjunct to the RFC, or keep it and carry a streams-engine hypothesis (owned by `BoundaryContract.streams`, task 7).
- **ACK Delay field** (`AckDelay`, RFC 9000 13.2.5, 19.3): the spec pins the exact measured delay, but the field is a varint below 2^62. With exponent 3 the measured delay overflows after about 3.7·10^16 ms since the largest received packet; the decision-1 clock limit (2^64) does not exclude it. RFC 13.2.5's "report the measured delay" is a SHOULD. **Fable decision**: a machine limit on the clock, or the RFC's SHOULD.
- **ECN counts** (`WellFormedFrame`, 19.3.2 varints): no invariant bounds `ecnCounts` below 2^62. They count received packets, at most 2^62 per space (numbers below 2^62), so they reach 2^62 only if every number, including 2^62 - 1 (which a sender may never use, 12.3), arrives marked. **Fable decision** with the clock limit above (machine limit, or refuse number 2^62 - 1 on receipt).

Consequence: `ack_enabled` and `probe_enabled` are not proved this round. `probe_enabled` needs the same ACK frame (`ackPiggyback`: a live ack-eliciting packet of a space that owes an ACK carries one). Their statements once decided: conclusion `Enabled s d ∨ (2^62 - 1 ≤ s.next space ∧ ∃ out t, Step s (.send …) out t ∧ ¬ Live t.phase)`; hypotheses the design's plus `negotiated`, `pathTooSmall`, the token fit, and whatever Fable picks for the four open items.

## Coordinator item: TLS `3ce2061eb7` (checked QUIC walk)

Merged locally, built, then aborted (not committed), as the coordinator allowed. `QuicTlsFit.lean` builds unchanged. `QuicTlsFitReceive.lean` fails in `refusalService`:
- mechanical: `receiveLevel` is no longer a field (now a theorem); `fresh` is `FreshState`; `EventStep.refused` needs `failed = false` and `RefusedWith`, and the state after is `erase c` (so `states := [freshTls, erase freshTls]`).
- `rxService` (Finished at Initial, alert 10): `RefusedWith` holds by `stateLevel` (Finished is not an Initial message). Doable.
- `bareService` cannot be repaired as is: `bareHello` has no extensions, so the checked server's first failing check is supported_versions (`helloChecks`, alert 70), not quic_transport_parameters (109, `quicChecks` runs last). `RefusedWith` then forces 70, while the interface field `transportParameters` demands 109 for any received ClientHello without extension 57. **TLS interface finding** (for the TLS lane): no `QuicTlsService` can receive a ClientHello missing both 43 and 57; RFC 9001 8.2 (0x016d) and RFC 8446 4.2.1 (protocol_version) are both MUSTs, so the field should accept the first failing check's alert, or the check order must put 57 first. On the QUIC side, `bareService` needs a ClientHello lacking only 57 (e.g. `HandshakeExample.clientHello`, which is under `retryCodec`, not this file's `exampleCodec`).

## Not done

- S6/S4 witnesses 2 to 4 (need a 1-RTT connection run; not started).
- `ack_enabled`, `probe_enabled` (decisions above).
- S8 (not started: `peerIds` is a function, so "counts over stored IDs" needs a key list or a predicate form; `ActivePeerCount`/`RetireBacklog` are read in `QuicConnBound.lean:1473`, `QuicConnMemory.lean:139,147`, `QuicConnProgress.lean:245`; `usableCid` in `recordSend` and witnesses that compute it).
- Task 2 onward; Q2-1, Q2-2, Q2-5, Q2-8 to Q2-14 not re-confirmed; `handshakeRun` waits for the TLS merge above.

# QUIC complete: handoff (round 9, 2026-11-18)

Same branch and worktree. Nothing pushed. Scratch, logs, commit messages: `.fictionet-comp-work/quic-r9-scratch/` (`lean.sh <pkg> <abs log>`). `handshakeRun` (task 5) is on hold until the coordinator says TLS's checked walk (round 18, TLS-D1) has landed: `handshakeService` at a215b54a49 is not a real handshake.

## Commits

- `9f270bb7b3` the Step hole round 8 found (RFC 9000 12.2, 14.1). Changes `Step` (new premise `Step.send.padded`, new constructor `Step.dropDatagram`, new event `Event.dropDatagram`, `silence` clears the datagram): the engine lane must rebase on it.

## Gate

- Tip `2bdcf9e82b` (four packages): exit 2 after 1297 s, the same stale `protocols/httpsig` (no `Cargo.toml`) in the Mac slot-1 workspace. Log `force-all/mac-gate-logs/2bdcf9e82bd753df8b4682c30900fa349c262a16.log`, Mac log `mac-build/logs/verify.2bdcf9e82b….QKgR4RfyUI.log`.
- Retry after 15 minutes, on `9f270bb7b3` (it contains `2bdcf9e82b`): no result. Three background runs here ended with exit 144 while still waiting for the Mac slot lock, before anything ran on the Mac (`mac-gate-logs/9f270bb7b3….log` is empty). Something outside this lane stopped them; rerun `mac-gate.sh 9f270bb7b3 engines/quic-conn/verification engines/quic-endpoint/verification engines/quic-streams/verification specs/tracecheck`.

Local `lake build --wfail` passes for quic-conn (whole package), quic-endpoint and quic-streams at `9f270bb7b3`. specs/tracecheck does not import the connection spec. New theorems print only `propext`, `Classical.choice`, `Quot.sound`.

## The Step hole (`9f270bb7b3`)

- `FlushOk s`: `Step.flush`'s rules (not closed, draining sends one packet, one address, the three 1200-byte rules) for the datagram as built.
- `Coalescable s`: a packet `Step.send` accepts now, in a space the datagram does not hold, after which the datagram meets `FlushOk`. Its conjuncts are `Step.send`'s premises, written out (a premise mentioning `Step` itself is not a legal inductive).
- `Step.send.padded : FlushOk t ∨ Coalescable t` for `t = recordSend …`: PADDING in that packet, or a later coalesced packet the state allows. It covers all three size rules: the server's ack-eliciting Initial and the path validation frames had the same hole.
- `Step.dropDatagram (retained) (built) (unsized : ¬ FlushOk s) (alone : ¬ Coalescable s)`: the datagram is not sent, its packets stay recorded and RFC 9002 6 declares them lost. Why it is needed: `padded` holds when the packet is built, but an input taken before the next packet can break `Coalescable` (a `.recovery` report that shrinks the window, a received packet that retires the destination ID or replaces the server's ID, a close or a reset). Inputs cannot be refused mid-datagram, since `reachable_progress` keeps every input enabled. `send_no_drop`: the drop is never enabled right after the connection's own send.
- `silence` clears the datagram (RFC 9000 10.1, 12.3: a closed connection sends nothing).
- Theorems (`QuicConnDuties.lean`): `apply_generation_phase`, `frame_open`, `frames_open`, `acknowledge_phase`, `lose_phase`, `record_send_datagram`, `step_closed_empty`, `reachable_open`, `send_flushable`, `send_no_drop`, `flush_ok_step`, `coalescable_step`, `flush_enabled (r : Reachable s) (due : Due s .flush) : Enabled s .flush` (the design's statement; round 8's six hypotheses are gone), `no_stuck_datagram (r) (built)`: a flush, a coalescing send then a flush, or a drop empties it, with no input and at one clock value.
- Witness (`QuicConnDutiesWitness.lean`): `small_not_flushable`, `small_not_coalescable`, `send_small_if_padded` (every other premise of the 100-byte send holds, so the old rule took it), `send_small_refused`, `small_initial_stuck` (the old rule's state: flush due, no flush, no completing send).

### Changed statements

- `Meets s .flush` (design: `∃ bytes, e = .flush bytes`) also counts `.dropDatagram` and a send with `¬ FlushOk s` after which `FlushOk` holds. RFC 9000 12.2 and 14.1: the coalescing send is how the datagram becomes sendable.
- `flush_enabled`: hypotheses `retained`, `single`, `to`, `clientInitial`, `serverInitial`, `pathFrames` replaced by `Reachable s` (stronger).
- `small_initial_stuck` restated as the old rule's failure; `small_reachable` deleted (the state is no longer reachable).
- `ack_send_ignores_table` gains `ready : FlushOk (recordSend {s with sent := table} …)` (weaker; RFC 9000 14.1: a send that leaves its datagram to a later coalesced packet depends on that packet, which is tracked and so reads the table).
- `Step.send` gains `padded` (fewer behaviors: no short datagram that cannot be completed). `silence` clears `datagram`, `datagramProbe`.

## Escapes `ack_enabled` and `probe_enabled` would need that the design does not list

Read from `Step.send`; not yet proved or witnessed.
1. `NumberEncoding`: a packet number more than 2^31 above the largest the peer acknowledged (or 2^32 with none acknowledged) cannot be encoded, so no packet of that space can be sent. The connection's own sends move `next`; the peer's acknowledgments move the other end.
2. `2^62 - 1 ≤ next`: `Step.exhaust` (RFC 9000 12.3), no transmit.
3. `negotiated`: a Handshake or 1-RTT send needs `versionKnown`; a client can hold Handshake keys (`writeSecret` does not need `versionKnown`) and owe a probe there.
4. A client's Initial ACK: `padded` plus the 1200-byte rule make it carry PADDING once S5 ties `bytes` to the frames, so it is in flight and needs the window and a sent-table row (RFC 9000 14.1, RFC 9002 7). Today `bytes` is free (S5), so a 1200-byte ACK-only packet is not in flight.
5. `pathTooSmall` and `pathMtu`: a path below `MinPacketBytes` takes only a close.

## Not done

S6/S4 witnesses 2 to 4; `ack_enabled`, `probe_enabled` (escapes above first need a decision); S8, task 2 and the rest of the order. Q2-1, Q2-2, Q2-5, Q2-8 to Q2-14 not re-confirmed.

# QUIC complete: handoff (round 8, 2026-11-18)

Branch `rebuild/quic-complete`, worktree `.fictionet-comp-work/quic-complete`. Nothing pushed. Work list: Fable's liveness design and brief (`crm/ideas/quic-liveness-design-fable-20261118.md`, `quic-liveness-brief-fable-20261118.md`); its table places every remaining `quic.md` item. Scratch, logs, commit messages: `.fictionet-comp-work/quic-r8-scratch/` (`lean.sh` takes an absolute log path).

## Commits (round 8)

- `b7a49b9628` the two Mac gate failures of `d4952f6f8e`: `QuicStreamsStorage.acknowledged_restores_room` gains `ceiling` (S11 added the offset ceiling to `room`); `specs/tracecheck`'s decision for `ClientFirstInitialOk` is now `zeroCrypto_iff` alone (the spec relaxed it in `d3a36b559f`), and curl's capture now conforms (`curl_verdict`, `curl_first_initial`, `curl_first_crypto_offset` restated; `Traces/Local.lean` verdict flipped by hand, the generator's verdict file is external).
- `8999fad95f` liveness brief task 1.
- `fa0348048a` review Q2-15. `b1de6feed5` review Q2-6. `f96546af51` review Q2-7.

## Gate

- `d4952f6f8e` (contains `7f38c84f99` and `e3e4825842`): failed on the Mac with the two errors fixed in `b7a49b9628`.
- `b7a49b9628`: two Mac runs, both exit 2 before any build (cargo): the Mac slot-1 workspace `/Users/souvik/fictionet-build/workspace/sdk` has a `protocols/httpsig` directory with no `Cargo.toml` (not from this branch). Infrastructure; needs the coordinator.
- Tip `f96546af51` (four packages: quic-conn, quic-endpoint, quic-streams, specs/tracecheck): exit 2, the same `protocols/httpsig` error. Rerun on the tip once the Mac workspace is cleaned. Logs: `force-all/mac-gate-logs/<commit>.log`.
- Local `lake build --wfail`: quic-conn (whole package), quic-endpoint, quic-streams, specs/tracecheck all pass at their commits. New theorems print only `propext`, `Classical.choice`, `Quot.sound`.

## Liveness brief claims

1 to 10 confirmed in round 7. Claim 5 also holds for `QuicStreamsEngineSpec.lean`'s own `EngineDuties` (a separate definition, task 6). Claim 11: half true. End-to-end `History` is a finite `List TimedCall` with `Timely` (confirmed). HTTP/3's `Progress` is step-local (each opportunity's event is `dispatch`'s), but `Conforms` (`Http3EngineSpec.lean:3766` on `rebuild/engine-http3`) takes `Nat → Connection` with `∀ n, Step`, so HTTP/3's conformance is over infinite sequences, not finite ones. It has no "at some later step" clause, so it does not block task 2.

## Task 1 (`QuicConnDuties.lean`, `QuicConnDutiesWitness.lean`)

- Definitions: `Trace`, `Trace.run`, `Trace.run_state`, `Trace.reachable`, `Trace.step`, `Trace.Within`; `Duty` (no `pto`, `loss` yet), `Duty.Timed`, `InFlightByte`, `Due`, `Sends`, `Meets`, `Enabled`, `SettledOn`, `Settled`, `Advances`, `Urgent`, `Eager`, `Stuck`, `AckPunctual` (the brief's local hypothesis: the `WakeAt.ack` part of `Punctual`), `ResponseCarried`, `OwedReceived`, `OwedFacts`.
- Theorems: `step_now`, `reachable_owed_received`, `step_owed`, `step_not_live`, `ack_by_deadline`, `probe_sent`, `verdict_enabled`, `flush_enabled`.
- Witnesses: `stalledRun`, `stalled_not_urgent`; `ackTrace` (three-ACK server trace plus `.clock 1`), `ack_urgent`, `ack_punctual`, `ack_applied` (`ack_by_deadline` from step 1 to 10), `ack_step_named` (step 1 sends `ACK 0`); `small_reachable`, `small_initial_stuck`.
- Moved to `QuicConnDuties.lean`: `VersionNegotiatedExecution` (`duties : ∀ tr, tr.Within run → Urgent tr ∧ Eager tr ∧ ResponseCarried tr`; `negotiation`, `challenges`, `endpoint` keep `NegotiationDuty`, `ChallengeDuty`, `EndpointDuty` over runs until task 7), `EndpointExecution`.
- Deleted as the brief lists, plus the run-based `PacketResolved` of `QuicRecoveryLiveness.lean` (only the deleted theorems used it; task 3 restates it over traces).
- Not done: `ack_enabled`, `probe_enabled` (they need a generic `Step.send` built from `Sendable`; expect escapes the design does not list: `2^62 - 1 ≤ next` leads to `Step.exhaust`, `onePerLevel` with a built datagram).

### Hole in `Step` found by `flush_enabled`

`small_initial_stuck`: a reachable client (`c0`, write, `.send .initial 0 100 …`) holds a 100-byte Initial datagram. `Due small .flush` and `¬ Enabled small .flush`: `Step.flush.clientInitial` needs 1200 bytes, `Step.send` never requires a client's Initial packet or datagram to reach it, and `onePerLevel` stops a second Initial packet. RFC 9000 14.1. Reported, not patched; `flush_enabled` takes the flush size rules as hypotheses.

### Changed statements

- `probe_sent`: adds the disjunct `¬ Live (tr.state (j + 1)).phase` (weaker; RFC 9000 10.2, a closing connection sends only CONNECTION_CLOSE). Without it the statement is false: `closing` keeps `probeOwed`, then the clock moves with nothing due.
- `flush_enabled`: hypotheses `retained`, `single`, `to`, `clientInitial`, `serverInitial`, `pathFrames` (the design's two-hypothesis form is false, see above).
- `ack_by_deadline`: local hypothesis `AckPunctual` (as the brief asks); to become `Punctual` in task 3.
- `VersionNegotiatedExecution.duties`, `PathResponseDuty` → `ResponseCarried` (first conjunct, over traces).
- `QuicStreamsStorage.acknowledged_restores_room` gains `ceiling` (weaker, RFC 9000 19.8).
- `protection_roundtrip` gains `padded : 4 ≤ octets + plain.length` (weaker, RFC 9001 5.4.2).

## Review verdicts (round 8)

- Q2-15 confirmed, fixed (`unprotect` checks the sample; `incomplete_sample_discarded`; the review's packet is discarded, the padded one opens). The link to the packet decoder (`PacketImage`/`PnOffsetOf`) is still open.
- Q2-6 confirmed, fixed (`InitialRequest` bounds both IDs; `oversized_not_request`).
- Q2-7 confirmed, fixed (`ContainsClose` substitutes exclude 109 and 120; `mandatory_close_exact`).
- Q2-3, Q2-4 confirmed (`LossAllowed` has no `peerAcked` conjunct; `Step.recovery` takes any deadline): task 2 closes both.
- Q2-1, Q2-2, Q2-5, Q2-8 to Q2-14: not re-confirmed this round.

## Not done

- S6/S4 witnesses 2 to 4 (task 0): unchanged from round 7.
- Brief order from here: S8, task 2 (one commit, name `Machine`, `Event.recovery`, `Step.probe`, `Step.lost`, `Step.send` in this file), task 3, item A, task 4, item B and S2, S7, S5 and item D, S13 and correction 6 and item E, task 5, task 6, item F, item G, task 7.

# QUIC complete: handoff (round 7, 2026-11-18)

Branch `rebuild/quic-complete`, worktree `.fictionet-comp-work/quic-complete`. Nothing pushed. Full notes: `crm/ideas/quic-complete-opus-20261118.md` (Round 7 section). Scripts, logs, commit messages: `.fictionet-comp-work/quic-r7-scratch/` (`lean.sh`, `gate.sh`, `sgate.sh`, `eplean.sh`, `errs.sh`). The order of work is Fable's brief `crm/ideas/lane-briefs-fable-20261118/quic.md`, with the owner's decisions in `crm/ideas/lane-decisions-20261118.md` (decision 10: row capacity tied to advertised credit, close effect with its source; decision 1 for the top theorems).

## Done this round

- `aa317b9712` merge of main `5d3e2f1069` (clean).
- `e3e4825842` S6/S4 endpoint half (Fable's round-5 decision), built with `lake build --wfail` (quic-endpoint and quic-conn):
  - Spec: `Crypto.idSpace`, `idsDistinct`, `tokensDistinct`; `State.issued` and `record` deleted; `RetryState.index`; `Fresh`, `Operation.retry`, `issueId`, `preferred` use `s.next < crypto.idSpace`; `initialState`/`Reachable.start` lose `issued`.
  - `QuicEndpointIssue.lean`: `draw_advances`, `fresh_never_repeats`, `issued_differ`, `issue_fresh_discharge` (discharges the connection's `BoundaryContract.issueFresh`), `exhausted_no_issue`, `exhausted_no_preferred`, `restart_fresh`.
  - `QuicEndpointIssueWitness.lean`: witness 1 `source` (every `Crypto` field), `constant_source_fails`, witness 5 `exhausted`.
  - quic-conn header rows 9000 5.1 and 10.3.2 cite `issue_fresh_discharge`.

## Gate status: blocked by infrastructure

No gate has passed this round. `7f38c84f99` and the S6 commit are built by `lake build --wfail` only.
- With the shared library (`AENEAS_LEAN=.../deepfix/gate-aeneas/backends/lean`): the gate's aggregate workspace is created from scratch, runs mathlib's post-update hook, and `cache get` fails with "Permission denied" on the now read-only shared mathlib (`lake-workspaces/bfd7d729774abd8f/startup.log`, record `verify-runs/1795018594048560505.json`).
- With the private checkout from `cand6j-env.sh`: `xtask/Lake.lean:334` refuses: "expected the pinned Aeneas Lean library at .../aeneas-private/.fictionet-comp-work__quic-complete/gate-aeneas/backends/lean", because the packages' `lake-manifest.json` files pin `aeneas` at the shared path (records `verify-runs/1795019835709214213.json`, `1795021301938168719.json`).
- After the coordinator's manifest fix (re-sourced env, `MATHLIB_NO_CACHE_ON_UPDATE=1`): three runs (records `1795021389777334651`, `1795022831841633638`, `1795023086980858342`) end "Lake did not complete its protocol". Each time the gate's own Lake scope (xtask `scoped(lake, "16G")`, `xtask/src/main.rs:2371`) is OOM-killed at 16G peak (journal: `run-p3758587` 09:26 after 23 min, `run-p4001793` 09:31 after 4 min, one more after 09:33), mostly single-threaded and while `startup.log` still reads "mathlib: running post-update hooks". The workspace load itself seems to exhaust memory; the cause is not in this lane's code (quic-conn and quic-endpoint build with `lake build --wfail` in about the same tree).
- After the 09:40 Mathlib refresh: one run stopped with no record when the user systemd manager restarted (g11); the next (record `1795025846431073330`) was OOM-killed again in the xtask 16G Lake scope (`run-p360290`, 10:27, 16G peak after 10 min), with `startup.log` empty this time. Stopped here as the coordinator asked; waiting for the xtask cap change.
Rerun `quic-r7-scratch/gate.sh <log> engines/quic-conn/verification engines/quic-endpoint/verification engines/quic-streams/verification engine-quic-shape` once the coordinator fixes this.

## Liveness brief (`crm/ideas/quic-liveness-brief-fable-20261118.md`): claims re-confirmed at `179e092c03`

1. Confirmed: `reserve_strict` (`QuicConnEngineSpec.lean:3183`) and `Step.exhaust` still bound each space's numbers.
2. Confirmed: `TimeFair` (`:3677`) asks for a `.clock` past every deadline while the connection is not closed.
3. Confirmed: `Step.lost` and `Step.probe` (`:2953`, `:2963`) have no timer or threshold premise.
4. Confirmed: `Step.recovery` (`:2934`) constrains only `window` and `flight`; `deadline` is free (Q2-4).
5. Confirmed for quic-conn (the coordinator agrees). Also: `QuicStreamsEngineSpec.lean` has its own `EngineDuties` (the streams duties, a separate definition; brief task 6).
6. Confirmed: `now` is set only by the three `.clock` steps (`:2574`, `:2577`, `:2580`) and by `initial` (`now := 0`).
7. Confirmed: `ackOwed` is set by `discard` (`:1407`), `recordReceive` (`:1779`), `recordSend` (`:1865`) and `initial` (`:2034`).
8. Confirmed: `SendPermit` has no burst term; `RecoveryContract.paced` (`:5211`) is a run property.
9. Confirmed: `RttSpec` `Reference.lean` has `Quic.acknowledgedCount` (`:461`), `Quic.expire` (`:487`), `Quic.arm` (`:508`); `QuicRttTimers.pto_spec` exists (`core/verification/QuicRttTimers.lean:36`).
10. Confirmed: `Step.close`'s `lasting : 3 * s.pto ≤ period` (`:2582`) is a lower bound only.
11. Not checked (HTTP/3 and end-to-end branches).

## Not done (S6/S4)

- Witness 2 (two `.issueId` on a reachable binding): needs a concrete `ConnectionPort` and a client run through `receive`/`processed` (for `authenticated`) and `peerParameters`. Not built.
- Witnesses 3 and 4 at the connection (issue, retire, issue; the failure reissue): need a connection run that reaches `parameters = some p`. Not built.
- `IssueRun` lists one ID per issuing step; a lemma that a step issues at most one ID is not proved (no operation queues two issuing notices).

## Next (brief order, minus liveness)

The coordinator holds S3 and all recovery liveness (TimeFair, TlsFair, ConfirmationFair, CryptoDuty, QuicRecoveryLiveness.lean) until Fable's new design arrives. Do not start it.
1. Gate once infrastructure works.
2. S6/S4 witnesses 2 to 4.
3. Statement-level must-fixes from the reviews (re-confirm first): the second Astra review Q2-1 to Q2-15 in `reviews-62b/findings/rebuild-quic-complete.md` (not yet re-confirmed; no verdicts yet), S2, S5, S8, S13.
4. Memory items: brief items A (forgetting), B (stream rows, decision 10), S7 (endpoint, includes the notice queue admission bound the second review raises).
5. Brief items E, F (close source per decision 10), G.

## Review verdicts this round

- S4: confirmed; fixed at the endpoint (`fresh_never_repeats`, `issue_fresh_discharge`); connection-side witnesses 3 and 4 open.
- S6: confirmed; the contract is inhabited (`IssueWitness.source`) and has a failing instance (`constant_source_fails`).
- Q2-1 to Q2-15: not yet re-confirmed.

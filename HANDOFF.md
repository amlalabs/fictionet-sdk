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

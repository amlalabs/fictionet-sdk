# TLS spec completion: handoff

## Split status (supervisor, iteration 3, 2026-11-18)
The lane runs as a split workflow: forks A (client flight), B (receive) and C
(stability and bounds) work in parallel, fork D is the Rust engine on
rebuild/engine-tls, and a supervisor merges, reviews and decides. The board
is `.fictionet-comp-work/tls-split/board.md`; the decisions are also in the
CRM, crm/ideas/tls-split-decisions.md. The workflow counts this supervisor
round as its iteration 2; the forks and the board call it iteration 3.

**Tip.** 9c46fa2426 plus this handoff: merges 115058d07f (fork C,
2e875e1621), aa7de4af1a (fork A, 1490956d62), 9c46fa2426 (fork B,
36dc7920cb). One conflict, lakefile.lean, both sides' library lines kept. No
proof was dropped or changed in a merge. `lake build --wfail` of all of
engines/tls/verification passes on the merge (4035 jobs; log
tls-split/msgs/sup3-build1.log), with no sorry, admit, axiom, native_decide
or bv_decide. Not pushed.

**Gate.** The last gate that passed is 5adbfe9059 (iteration 1). The gate of
173431b3fbb704f298986ab23bc70b702b25fbf9, started at 21:03 on 2026-11-18,
was still waiting for the Mac lock at 23:20 (process alive, log empty). No
gate of 9c46fa2426 was started: one gate at a time. The next round reads
`force-all/mac-gate-logs/173431b3fbb704f298986ab23bc70b702b25fbf9.log` and,
once that gate has ended, starts one gate of its own tip with
`tls-split/sup-gate.sh <tip>`.

**Proved this iteration.**
- Fork A: `SecretsHeld` on every reachable state and
  `reachable_exporterMaster`, `exporter_enabled` (decision 14); `WalkKept`
  (the invariants lifted over `EventStep`) and `quiet_client_position`, the
  client window of `quiet_reachable` at a QUIC service position with no
  hypothesis on the engine, with the witness `h3_quiet_position` (decision
  17, R6); `h3Service` over `h3Codec` (decision 16); `Prepared` and the new
  `QuicTlsService.fresh`; `serverAuth_stuck` and `noCredential_stuck`, which
  show the server twin as planned is false.
- Fork B: the sent side of the frames is total (R3): `StepChunks` is exact,
  `stepChunks_exists`, `StepChunks.wires_eq`, `sealedWith_wires`,
  `frame_step_no_wire`, `frames_sent`, and the witness
  `earlyClientRun_sentRecords`.
- Fork C: decisions 11 and 12 (`ReadsRecords`, `Skippable`,
  `answerHello_no_read`, `held_no_read`, `skipRun_waits_then_skips`);
  decision 5 (`Abort.held`, `queueAfter`, `Transition.pipeline`,
  `read_abort_wire`, `read_enabled`, the `mHeld` witness); the decision 12
  witness on a held KeyUpdate (`kuAlert_path`); R4 (`ClosesWith`,
  `CancelsWith`); both boundary witnesses of decision 1 by induction
  (`appPath`, `boundary_cancel_then_close`, `boundary_ticket_cancelClose`).
- Fork D (Rust, rebuild/engine-tls 272757bf08, gated there): records are
  opened in place and resealed only when refused for room (review 1907
  must-fix 6); the provider contract gains the `reseal` law.

**Engine definitions changed this iteration** (none is in the Rust yet):
- d5b247a289: `ReadsRecords` gains `¬ (server ∧ phase = .answerHello)` and
  `c.outgoing = []`; `Skippable` loses `.answerHello`.
- ce97b68c56: `Effect.isWire`; `Abort.alert` needs nothing held;
  `Abort.held`; `queueAfter` in `Transition.input`.
- 9275142c98: `Step.exporter` and `StepL.exporter` need
  `c.exporterMaster ≠ []`.
- ae83ee3986: `Prepared`, `QuicTlsService.fresh` (TlsQuicInterface.lean,
  proof side only). The QUIC lane has a note on quic-split/board.md.

**Decisions (board, "Supervisor decision, iteration 3").**
18. A server reads no record until its EncryptedExtensions is sent (review
    2107 must-fix 1; RFC 8446 section 4.2.10). Fork C.
19. A closed write side ends the wait (review 2107 must-fix 2; section
    6.1). With 18: `ReadsRecords cfg c := ¬ OwesFlight cfg c ∧
    c.outgoing = []`. Fork C. Open: the 0.5-RTT data of a server whose
    client closed in its window; fork C builds the run.
20. `SentServerHello` (not a retry) gains `selectedPsk … = none →
    UsableCredential w k cfg c` (sections 4.1.1 and 4.4.3). Fork A.
21. `QuicEvent.aborted` and `EventStep.aborted`, guarded by
    `LocalAbortAllowed` (RFC 9001 section 4.8). The server twin ends with
    its Finished sent, a HelloRetryRequest sent, or an abort. Fork A; the
    QUIC lane reads the change.
22. `Abort.exhausted` gains `c.writeClosed = false`; `Abort.functional`.
    Fork C.
23. No CertificateRequest form of the decision 12 witness.
24. `h3Service` over `h3Codec` is accepted; a transcript-sensitive crypto
    for it stays open (review 2107 must-fix 4). Fork A.
25. The engine does not admit a record before opening it. Two ring rows
    stay must-fix for fork D.

**Open must-fix.**
- R7 (this review, fork C): `ClosesWith`, `CancelsWith` and `ReadFailure`
  do not bind the state that sealed the record.
- R8 (this review, fork C): `read_enabled` assumes the endpoint is outside
  its sending windows; the final theorem is `read_reachable`.
- Review 2107 must-fix 1 and 2 (decisions 18, 19): fork C, then B and D.
- The server twin and the hello phases (decisions 20, 21): fork A.
- Review 2107 must-fix 4 (the h3 fixture's crypto): fork A.
- Review 1907 must-fix 1 (the early environment) and 3 (decision 10);
  TLS-H1 of 14:41, the receive history (`ReadRunOk`, `EarlyTrafficBound`,
  `ReceiveContextBound`, `AcceptedReceiveRunOk`, `connectionRunOk`); review
  2107 item 8, not re-confirmed: fork B.
- R1 (keyed write-stability witnesses), R2 with decision 15 and review 2107
  item 9, check 5: fork C.
- Rust: decisions 5, 10, 11, 12, 14, 18, 19, 22 and review 2107 item 5; the
  translated boundary witnesses; open 64 B (1.11) and bulk 16 KiB (1.05)
  against rustls on ring: fork D.
- S1 to S12, TLS-D1 and TLS-D2 keep the verdicts in
  crm/ideas/tls-complete-opus-20261117.md; not re-examined in this iteration.

**Closed this iteration.** R3, R4 and R6 (client window) of the last round.
Review 1834 must-fix 5, and must-fix 6 with finding 7 on the spec side.
Review 1907 item 7 and the `FreshState` hint; must-fix 6 for the engine's
own work. Review 2107 must-fix 3.

**Remaining, in order, per fork.** The full instructions are on the board.
- A: decision 21 (definitions commit, both boards); decision 20 with the
  fixture repairs; `server_messages_enabled`, the totality of the hello and
  the server twin; the small review items; decision 24 on Sol; the 0-RTT
  mode of the client window.
- B: `ReadRunOk`; the early environment and `EarlyTrafficBound`; decision
  10; `ReceiveContextBound` after fork C's commit for 18 and 19; terminal
  frames; `AcceptedReceiveRunOk`, `connectionRunOk`.
- C: decisions 18, 19 and 22 as one definitions commit, first; R7; R8; R1;
  R2; check 5.
- D: decisions 12, 5 and 14 in the Rust; the phase clause in the form of
  18 and 19 when fork C posts it; the boundary witnesses; the two ring
  rows; `Send`, `SendFlight`, `AbortNegotiation` and the dispatcher.

## Split status of the previous round (supervisor, iteration 2, 2026-11-18)
The lane runs as a split workflow: forks A (client flight), B (receive) and C
(stability and bounds) work in parallel, fork D is the Rust engine on
rebuild/engine-tls, and a supervisor merges, reviews and decides. The board
is `.fictionet-comp-work/tls-split/board.md`; the decisions are also in the
CRM, crm/ideas/tls-split-decisions.md. The workflow counts this supervisor
round as its iteration 1; the forks and the board call it iteration 2.

**Tip.** 173431b3fb plus this handoff: merges c4cda46398 (fork C, which
brings main 5a98eb194c), ba284f6e3a (fork A), 173431b3fb (fork B). One
conflict, lakefile.lean, both sides' library lines kept. No proof was
dropped or changed in a merge. `lake build --wfail` of all of
engines/tls/verification passes on the merge (3987 jobs), with no sorry,
admit, axiom, native_decide or bv_decide. Not pushed.

**Gate.** The gate of 5adbfe9059 (iteration 1) passed: "mac gate exit 0
after 1840 s". One Mac gate of 173431b3fbb704f298986ab23bc70b702b25fbf9 was
started at 21:03 on 2026-11-18 (slot 1, waiting for its lock). Log:
`force-all/mac-gate-logs/173431b3fbb704f298986ab23bc70b702b25fbf9.log`.
Result not known yet; the next iteration reads the log.

**Proved this iteration.**
- Fork A: `AfterEE` is `EarlyWindow` (decision 8); `mainCertRun` with
  `mainCertRun_flight_events` and `mainCertRun_clientVerifyEventOk` (the
  explicit-run half of TLS-H1 17:09); `earlyFlightRun` (EndOfEarlyData under
  the early key, the Finished under the handshake key, the two wires equal
  to `earlyRun`'s inputs 5 and 6); `quiet_client_window` with `EventPath`,
  `QuietAfter`, `quiet_iff`, `OwnEvents`, and the witness `mFinished_quiet`.
- Fork B: `LabeledRun.frames` (TlsReceiveFrames.lean) with the totality of
  the reads (`StepL.readOutcome`, `frameRead_isSome_iff`, `FrameAt.receive`,
  `frames_succ`, `stopped_iff`, `frames_prefix`, `frames_reads`,
  `frames_wires`); `EngineEnvironment.statelessServer` and `receivePolicy`;
  the witnesses `earlyRun_frames` and `earlyRun_frameKeys`.
- Fork C: decision 3 (`FreshOk` in `Supported`, the private-share and
  certificate-key bounds, the negative checks of TlsServiceLaws.lean);
  decision 1 (`recordReserve`, `AlertRoom`, `Step.cancel` once,
  `Step.cancelClose`, and in TlsAlertRoom.lean `reachable_roomAll`,
  `reachable_alert_room`, `reachable_abort_alert`, `Step.cancel_cases`,
  `close_enabled`, `cancel_enabled`, `cancel_then_close`).
- Fork D (Rust, on rebuild/engine-tls, gated there): decision 2 (the engine
  stores no draw counter), decisions 3 and 1 in the Rust, one
  `accepts_epoch` guard, two codec fixes from the differential tests.

**Engine definitions changed this iteration** (all already implemented by
fork D on rebuild/engine-tls):
- 9f09b32a56: `Supported` gains `FreshOk k`; `GroupServicesOk` gains a
  1024-octet bound on the private share; `CertificateServicesOk` gains
  `(k.certKey bytes).length ≤ bytes.length`.
- b8369c20a6: `recordReserve`; `SendRecord.encrypted` has one room premise
  `sequence + recordReserve kind < recordLimit`; `AlertRoom`; `Step.cancel`
  and `StepL.cancel` need `writeCanceled = false` and `AlertRoom … 2`; new
  `Step.cancelClose` and `StepL.cancelClose`.
- bd00ef862d: `EngineEnvironment` gains `statelessServer = false` (proof
  side only, nothing for the Rust).
TlsQuicInterface.lean did not change. The QUIC lane has a note on
quic-split/board.md for `Supported` and the new `Step` case.

**Decisions (board, "Supervisor decision, iteration 2").**
10. Data after the peer's user_canceled (replaces decision 6): the
    record-layer checks of sections 5.1 and 5.4 run first (`shapeChecks`),
    then non-alert content is ignored. The protocol spec's
    `AcceptedReceiveRunOk` gains the section 6.1 clause (`PeerClosing`).
    Fork B; the Rust reorders `classify`.
11. A server reads no record while it owes its hello reply:
    `ReadsRecords` gains `¬ (cfg.side = .server ∧ c.phase = .answerHello)`
    and `Skippable` loses its `.answerHello` case (RFC 8446 section 4.2.10
    names both skip rules by the reply). Fork C lands it with decision 12.
12. Decision 5 amended (review 1907 item 7): `ReadsRecords` also gains
    `c.outgoing = []`, so a peer record is never read while a sealed record
    is held and a required alert is never lost. `Abort.held` then covers
    local failures only. Fork C.
13. `Abort.exhausted` stays, as the fail-closed case of a total relation;
    `reachable_abort_alert` says it is never taken.
14. `Step.exporter` and `StepL.exporter` gain `c.exporterMaster ≠ []`
    (RFC 8446 section 7.5, RFC 5869 section 2.3), with
    `reachable_exporterMaster` so no reachable export is refused. Fork A.
15. The X.509 effective key has no flat cap; its bound is a theorem (leaf
    plus inherited parameters). Fork C, in check 1.
16. The QUIC lane's `h3Service` walk: fork A, as bulk work on Sol.
17. `quiet_reachable`: lift the invariants over `EventStep` first, then the
    server twin and the hello phases. Fork A.

**Open must-fix.**
- R3 (this review, fork B): the sent side of `LabeledRun.frames` has no
  totality. `LabeledRun.chunks` falls back to `[]` and `sealed` to `[]`,
  and nothing proves that every sealed record of a run reaches a frame.
- Review 1907 must-fix 1 (the early environment), 3 (decision 10) and
  4 (decision 11): fork B and fork C.
- Review 1834 must-fix 5 and 1907 item 7 (decisions 5 and 12): fork C.
- Decision 1's two boundary witnesses, R1 (keyed write-stability
  witnesses), R2 (the byte table with every `State` field): fork C.
- TLS-H1 of 14:41, the receive history: `AcceptedReceiveRunOk`,
  `EarlyTrafficBound`, `connectionRunOk` (fork B).
- `quiet_reachable` on a walk, the server twin and the hello phases (fork A).
- Review 1907 item 6: the receive path is slower than rustls 0.23.46 by 6 to
  10 percent on the ring provider (fork A's table); fork D owns the fix.
- S1 to S12, TLS-D1 and TLS-D2 keep the verdicts in
  crm/ideas/tls-complete-opus-20261117.md; not re-examined in this iteration.

**Closed this iteration.** Review 1834 must-fix 2 (9f09b32a56), must-fix 3
(5de224cdce on rebuild/engine-tls), must-fix 6 and finding 7 for the
definitions and theorems (b8369c20a6 to 079821e8fa), speedups 1 and 2.
Review 1907 must-fix 2 (bd00ef862d, 8da002913d), speedup 1 (ef6657e0b6),
quality item 2 (31a644ffac). TLS-H1 of 17:09, the explicit run
(bb18b99156).

**Remaining, in order, per fork.**
- A: decision 14; the walk lifting (decision 17), then the server twin and
  the hello phases; `h3Service` on Sol (decision 16); re-confirm the
  review's `FreshState` finding before the hello phases.
- B: R3 first; then `ReadRunOk`; the early environment and
  `EarlyTrafficBound`; decision 10; `ReceiveContextBound` after fork C's
  decision 11 commit; `AcceptedReceiveRunOk`, `connectionRunOk` and its
  instances; terminal frames after decision 5.
- C: decisions 11 and 12 as one definitions commit, first; decision 5's
  `Abort.held` and `queueAfter`; the boundary witnesses; R1; R2 with the
  X.509 key bound; check 5.
- D: decisions 10, 11, 12 and 14 as their definitions commits are posted;
  the receive-path copies; then `Send`, `SendFlight`, `AbortNegotiation`
  and the endpoint dispatcher.

The sections below are the handoffs of rounds 28 and 27, kept as they were.

## Round 28 handoff (2026-11-18)

## Round 28 (stopped at the coordinator's request; TLS moves to a workflow)
Branch tip: see `git log -1`; this round's commits are 845664d26e, 7a9bccc032,
3d8981c4ea, 1ce3a686a3 and this handoff. Scripts, logs and commit messages
are in `.fictionet-comp-work/tls-r28-scratch/` (`build.sh`, `show.sh` filters
a build log to its errors). Local `lake build --wfail` of the three new
modules is green, with no sorry, admit, axiom or native_decide; every new
theorem uses only propext, Classical.choice and Quot.sound. No engine
definition changed this round. Main is not merged.

Gate: 481f1f592f's gate was still waiting for the Mac lock at the end of
this round too (empty log, process started 17:44). No new gate was started,
so the tip has not been gated.

Done:
- **845664d26e: `ClientMessagesInv`** (TlsClientMessages.lean).
  `MessagesKept` holds of every reachable state (`Reachable.messagesKept`):
  `earlyEnded → LaterPhase`, accepted and not ended `→ ¬ LaterPhase`, the
  request's context is empty, the own certificate type is 0 or 2, and at
  `.clientVerify` (client) `VerifyPromise` (the credential, leaf, request,
  `sigs` list and scheme the sent Certificate promised).
  `reachable_clientMessagesInv` gives Fable's `ClientMessagesInv` in the
  window, with `.clientCertificate` dropped (unreachable).
- **7a9bccc032: `client_messages_enabled`** (TlsClientEnabled.lean), Fable's
  statement exactly, with `OwnMessages` as Fable defines it. Pieces:
  `finished_own`, `endOfEarlyData_own`, `emptyCertificate_own` (section
  4.4.2), `certificateVerify_own` (signed with the promised scheme;
  `CredentialsOk` gives verify and the length bound).
- **3d8981c4ea, 1ce3a686a3: the shape half of `ClientRecordsInv`**
  (TlsClientRecords.lean). `CountersMove`, `SendRecord.counters`,
  `SendChunks.counters` (what records keep of the write keys);
  `RecordsShape` (own-hello suites configured; handshake phases write under
  the handshake key of a configured suite; an early write key is early-epoch
  with a configured suite; none at `.start`, `.retryHello` or a
  `LaterPhase`; after the EncryptedExtensions an early write key means early
  data was accepted) and `RecordsShape.commit` (one message), with the
  `nextPhase_*` order lemmas, `commit_write_client`, `commit_earlyWrite`,
  `commit_suite_cases`, `commit_earlySuite_cases`, `SentHello.earlySuite`.

Statements changed against Fable's plan (not RFC weakenings; engine-side
bookkeeping):
- `ClientRecordsInv` budget: planned `seq + 1025 * owed ≤ 3 * 1025` with
  owed 3/3/2/1; this round's `clientOwed` is 4/3/2/1 against `4 * 1025`
  (`.clientStart` and the server phases 4). Reason: the budget is to be
  proved without first proving that accepted early data has an early write
  key, so EndOfEarlyData is counted as if it could use the handshake key.
  Still below `handshakeRecords` (5 * 1025).
- Early key clause: planned "accepted and not ended → `earlyWrite = some t`
  with room"; the shape proves "an early write key, if any, is early-epoch
  with a configured suite" plus "after the EncryptedExtensions, a key means
  accepted". Existence of the key under accepted early data is not proved;
  `client_flight_enabled` does not need it (EndOfEarlyData goes under
  whatever `writeTraffic` is, and the flight after it under the handshake
  key, since EndOfEarlyData erases the early key).

## Definitions commit dc4065f1f5 (round 27): for the Codex TLS lane and the QUIC lane
Fable's `client_flight_enabled` decision, changes A, B and C, in one commit.
Changed engine definitions (engines/tls/verification):
- `Step.send` (TlsEngineSpec.lean): new premise after `SendChunks`,
  `effects.length ≤ ((w.encode m).length + 16383) / 16384`.
- `Step.sendFlight`: new premise after `SendChunks`,
  `wireEffects.length ≤ ((messages.flatMap w.encode).length + 16383) / 16384`.
- `StepL.send`, `StepL.sendFlight` (TlsRuntime.lean): the same two premises.
- `handshakeRecords : Nat := 5 * 1025` (new).
- `CredentialsOk k cfg` (new): every credential scheme is neither legacy nor
  unallocated, and with a compatible leaf `k.verify s (k.certKey leaf)`
  accepts `k.sign s cred.signingKey content`, which is under 2^16 octets.
- `Supported`: `1 < info.recordLimit` became `handshakeRecords <
  info.recordLimit`, and `CredentialsOk k cfg` is its new last conjunct
  (`Supported.credentialsOk`, TlsHistory.lean).
- `legacySignature`, `unallocatedSignature`: moved above `Supported`,
  unchanged.
- `HandshakeExample.info.recordLimit`: 1024 became 2 ^ 24.
- `EventStep.sent_step` (TlsQuicInterface.lean, a theorem): gains the
  fewest-records premise. `QuicTlsService` and the walk did not change.
- engines/quic-conn/verification/QuicConnEngineSpec.lean did not change: it
  imports only TlsProtoSpec, and the `Step.send` the grep found is QUIC's
  own. No package outside engines/tls imports the TLS engine.
The Rust send path must fragment handshake messages into the fewest
records (`⌈n / 2^14⌉`) and refuse credentials that break `CredentialsOk`
at setup.

Branch rebuild/tls-complete-history. The full history is in the CRM note
crm/ideas/tls-complete-opus-20261117.md. The brief is Fable's
crm/ideas/lane-briefs-fable-20261118/tls.md, corrected for steps 4 and 5 by
crm/ideas/tls-connectionrun-decision-fable-20261118.md, for the A.1 alerts
and the clock by crm/ideas/tls-a1-alerts-tick-decision-fable-20261118.md,
and for `client_flight_enabled` by
crm/ideas/tls-client-flight-decision-fable-20261118.md (CRM 0cea392).
Owner decisions: crm/ideas/lane-decisions-20261118.md.
Scripts, logs and commit messages are in `.fictionet-comp-work/tls-r27-scratch/`:
- `build.sh [module ...]` runs `lake build --wfail` for engines/tls in the
  Lean slice (20 GB cap), after sourcing cand6j-env.sh from the worktree;
- gate with `force-all/mac-gate.sh <commit> engines/tls/verification
  protocols/tls/verification/spec protocols/x509/verification/spec
  protocols/x509/verification protocols/keys/verification/spec
  engines/quic-conn/verification engines/quic-streams/verification
  specs/agreement`.

Local `lake build --wfail` of all of engines/tls/verification is green at
the tip (3912 jobs), with no sorry. TlsProtoSpec.lean did not change. Main
is not merged.

Gates: the gates of a835d3b09b and 0133cddf8f never ran (empty logs; their
processes were still waiting for the Mac lock at 17:50, behind a main
candidate). This round gated 481f1f592f (the definitions commit and the
negative checks) once, at 17:47. Its log is
`force-all/mac-gate-logs/481f1f592f8bd54d725574ba431f8e2ae487bdc4.log`; it
was killed while still waiting for the lock (exit 143 after 3115 s, not by this lane). It was not retried.

## Next, in order (from round 28; supersedes the round 27 list below)
1. Read the gate log of 481f1f592f (still empty at the end of round 28);
   fix any failure; gate the tip once.
2. **`ClientRecordsInv`, the rest** (TlsClientRecords.lean). Still to do:
   - `RecordsShape` over every step: `consume`, `deliver`, `receiveRecord`
     (use `RecordsShape.bumpRead`), `localFlight` (`RecordsShape.commit`
     with `shapeFactsK_of_checks`), `Step.send` (`SendChunks.counters` then
     `.move`, then `.commit` on `sent` with the facts moved by
     `ShapeFactsK.same`), `Step.sendFlight` (shape of `planned`, then
     `sentFlight` from `planned` and `CountersMove c sent`), the
     `SendRecord` steps (`.move` with `SendRecord.counters`), `Reachable`.
   - `RecordsBudget` (flags clear): `HsPhase → write.sequence + 1025 *
     clientOwed phase ≤ 4 * 1025`, and an early write key below its
     suite's record limit. Plan: `Step.send` from a state with an early key
     is EndOfEarlyData (the shape's `AfterEE` clause and `nextPhase`), which
     erases the key; otherwise `SendChunks.counters` gives the sequence
     bound, with `effects.length ≤ 1025` (`encodable_records`) and `owed`
     falling by one per message; flights by induction on `LocalFlight`
     (owed falls by the flight's length, `flight_records`);
     `earlyApplication` keeps `sequence + 1 < recordLimit`; `.close` and
     `.cancel` set a flag; a received ServerHello resets the sequence to 0.
   - `reachable_clientRecordsInv` in the window.
3. **`client_flight_enabled` and `client_flight_enabled_with`**:
   `client_messages_enabled` (done) gives the messages; turn each
   `OwnMessages.cons` into a `Step.send` (EndOfEarlyData) and the flight
   into one `Step.sendFlight` (needs a `LocalFlight` from `OwnMessages`,
   non-boundary messages first), records from `SendChunks.exists_records`
   with the budget, then `flush_path` (`send_any_limit` pattern) and
   `Path.drain`. `ClientOwes` gives the flags.
4. Witness 3 (`client_flight_enabled postSupported mHeld_reachable _`, and
   at `mFinished_reachable`), `mainCertRun`, `earlyFlightRun`.
5. `quiet_reachable` (client window, then the server twin and the hello
   phases). The client window uses `client_messages_enabled` directly.
6. The write half of key stability (`writeAt_stable`; watch `sentFlight`).
7. The early-data runs: `keyedCrypto`, `earlyRun`, its refusal,
   `earlyClientRun`.
8. `r.frames n`, `AcceptedReceiveRunOk`, `EarlyTrafficBound`,
   `connectionRunOk`.
9. Byte bounds (check 1) and work bounds (check 5). Not started.

## Needs Fable
- **Finding 7: a canceled early-data client can run out of alert records.**
  State: client, `earlyAccepted = true`, `earlyEnded = false`,
  `writeCanceled = true`, `earlyWrite = some t` with `t.sequence =
  info.recordLimit` for `k.suite c.earlySuite = some info`. It is reached by
  `recordLimit - 1` early application records (`Step.earlyApplication` keeps
  `sequence + 1 < recordLimit`, so the last one leaves `sequence =
  recordLimit - 1`), then `.cancel`: alerts need only `sequence <
  recordLimit`, and with early data accepted `recordTraffic cfg c 21` is the
  early key, so the cancel alert takes the last record. Then `.close` has no
  `SendRecord` (`sequence < recordLimit` fails) and no other step sends
  close_notify. It needs over 5125 early records under the current
  `Supported`, so no concrete run shows it. Not decided here: it belongs to
  `Obligation`'s second clause.

## Next, in order (round 27, kept for reference)
1. Gate the tip once (the gate of 481f1f592f was killed with exit 143 before it ran).
2. **`ClientMessagesInv` and `ClientRecordsInv`** (Fable's decision, "The
   client-window invariant"). Drop `.clientCertificate` from the phase list:
   it is unreachable (`reachable_not_clientCertificate`). Its phase and
   `response = none` clauses are done (`reachable_window`,
   TlsWindowShape.lean). Still to do: the suite, the early-data lines, the
   request's empty context, `ownCertificateType`, the `.clientVerify`
   promise, and all of `ClientRecordsInv` (its early-write clause reads
   `earlyWrite`, which `SameButWrite` does not keep, so it needs
   `SendRecord`-specific lemmas, not `.same`). The flag lemma is
   done (`Step.writeClosed`, `Step.writeCanceled`), and so are the record
   counts (`encodable_records`, `flight_records`). Model the invariant
   proofs on `NoEarlyRequest` (TlsNoEarlyRequest.lean): `commit` by cases on
   message, side and phase, then `consume`, `deliver`, `receiveRecord`,
   `localFlight`, `step`, `Reachable`. Pass `commit` facts that move across
   `SameButWrite` (`EarlyFacts`, `eoed_of_checks`), not `Good` itself.
3. `client_messages_enabled`, then `client_flight_enabled` and
   `client_flight_enabled_with`. The statement's words (`ClientOwes`, `Own`,
   `sends`, `ClientFlight`) are in TlsClientWindow.lean.
4. Witnesses still to do: witness 3 (`client_flight_enabled postSupported
   mHeld_reachable _` and at `mFinished_reachable`), `mainCertRun`,
   `earlyFlightRun`. Witnesses 1 and 2 are done (below).
5. `quiet_reachable` (client window, then the server twin and the hello
   phases).
6. The write half of key stability (`writeAt_stable`). Watch `sentFlight`,
   which takes `sent.write` when the planned key kept its epoch.
7. `keyedCrypto`, `earlyRun`, the refusal on it, `earlyClientRun`.
8. `r.frames n`, `AcceptedReceiveRunOk`, `EarlyTrafficBound`,
   `connectionRunOk`.
9. Byte bounds (check 1) and work bounds (check 5). Not started.

## Fable's decision, re-checked
- Findings 1 to 3: confirmed in round 25 (`client_flight_enabled_false`,
  `Step.sendFlight_eoed_owed`, `Step.sendFlight_exhausted`).
- Finding 4 (own signature), 5 (signature length), 6 (legacy scheme):
  confirmed in Lean, for any codec, crypto and configuration
  (TlsCredentialsOk.lean): `Step.no_certificateVerify_of_verify`,
  `Step.no_certificateVerify_of_long`, `Step.no_certificateVerify_of_legacy`
  show no CertificateVerify send exists in each case, and
  `not_supported_of_verify`, `not_supported_of_long`,
  `not_supported_of_legacy` show `CredentialsOk` excludes each. The first
  conjunct of `CredentialsOk` stays: nothing else closes finding 6
  (`ChainFits` and `SentCertificate` never test `legacySignature`).
- Finding 7 (a canceled early-data client has no record for close_notify):
  confirmed by reading, not built. With early data accepted and not ended,
  `recordTraffic cfg c 21` is the early write key (`bumpWrite`'s condition
  includes `kind ≠ 21 ∨ (client ∧ earlyAccepted)`). `Step.earlyApplication`
  keeps `sequence + 1 < recordLimit`, so a client that sent records up to
  `sequence = recordLimit - 1` can still `.cancel` (alerts need only
  `sequence < recordLimit`), which moves the early key to `recordLimit`.
  `.close` then has no `SendRecord`, and no other step sends close_notify.
  The state: client, early data accepted, `earlyEnded = false`,
  `writeCanceled = true`, early write sequence `= recordLimit`. It needs
  `recordLimit - 1` early records first (over 5125 under the new
  `Supported`), so no concrete run shows it. It is outside the window
  theorem. Not decided: it belongs to `Obligation`'s second clause (Fable).
- "Not verified" items:
  - `.clientCertificate` unreachable for a client: proved, on both sides
    (`reachable_not_clientCertificate`, TlsNoEarlyRequest.lean).
  - The path from `mHeld` ends in `mAnswered`: proved
    (`mHeld_flight_state`).
  - No witness run used more records than change A allows: confirmed. Every
    witness built with the new premise; all but the large Certificate send
    one record (`SendChunks.one_record`), and the large Certificate uses
    exactly 7 for 100,048 octets (`SendChunks.exists_records`).
  - QuicConnEngineSpec.lean is not among the files change A touches: it
    imports only TlsProtoSpec and its `Step.send` is QUIC's own.
  - The Rust send path was not read this round.

## Review findings
- **TLS-H1 (17:09, signature fits the wire grammar): confirmed, and it does
  not conflict with Fable's decision.** `SentVerify` fixes
  `cv.signature = k.sign …`, `Step.send` and `LocalFlight` need
  `w.encodable`, and `certificateVerifyG.syn` caps the signature at
  `2^16 - 1` octets. Nothing bounded `k.sign`'s length, so a signer of
  65,536-octet signatures that verifies them had no CertificateVerify
  (`Step.no_certificateVerify_of_long`). Fable's change C is the review's
  "evidence at the signing-service boundary": `CredentialsOk` asks both
  `k.verify` acceptance and `length < 2^16` for every credential, scheme and
  content, and the flight construction will use it. The codec boundary is
  checked (the two `certificateVerifyG.syn` examples in
  TlsCredentialsOk.lean). The nonempty-certificate flight with an actual
  signer is witness `mainCertRun` (step 4 above), still to do. Concrete
  provider instantiation stays not checked, as the review says.
- The other items (S1 to S12, TLS-D1 to D3, the 13:18 and 14:41 TLS-H1
  items) keep the verdicts of earlier rounds.

## Done this round (round 27)
- **dc4065f1f5: the definitions commit** (above).
- **9e69e25d50: findings 4 to 6** (TlsCredentialsOk.lean, above).
- **481f1f592f: this file's definitions section.**
- **304cd5dfc1: write flags and records per message** (TlsClientWindow.lean).
  - `FlagsHold.step`, `Step.writeClosed`, `Step.writeCanceled`: a closed
    write side stays closed, a canceled one stays canceled until a fatal
    error (section 6.1). Only `.close`, `.cancel` and `erase` write them.
  - `encodable_records`: a message is at most 1025 records;
    `flight_records`: a flight of `n` messages at most `1025 * n`.
- **0d82d49d49, e79502894d: witnesses 1 and 2** (TlsClientFlightRun.lean).
  - `mHeld_flight`: a `Path` from `⟨mHeld, []⟩` (flush and drain the held
    Certificate record, `.sendFlight [.finished finishedBytes]` in one
    record under the client handshake key at sequence 1, drain) to
    `⟨mAnswered, []⟩`. `mHeld_flight_facts`: every action is `Own`, `sends`
    is that one flight, `ClientFlight` holds, and `mAnswered` is not failed,
    has `clientFinished` and holds nothing.
  - `mFinished_flight`: the run's step 8 from `⟨mFinished, []⟩`, drained,
    to `⟨mAnswered, []⟩`, with its `sends` a `ClientFlight`.
  - TlsClientWindow.lean also has `ClientOwes`, `Own`, `sends` and
    `ClientFlight` as Fable states them.
- **a693e18b06: `.clientCertificate` is unreachable** (TlsNoEarlyRequest.lean).
  `NoEarlyRequest`: accepted early data means the first PSK was selected,
  a main-handshake CertificateRequest means none was, neither holds before
  the ServerHello, and the phase is never `.clientCertificate`. Kept by
  every step (`NoEarlyRequest.step`, `Reachable.noEarlyRequest`).
  `reachable_no_early_request`: no reachable state holds both.
- **742a8fcc6c: `WindowShape`** (TlsWindowShape.lean). Before
  `.clientStart` neither Finished is in, from `.clientStart` to
  `.clientFinished` only the server's, at `.connected` both, and only
  `.connected` has a post-handshake response. Kept by every step.
  `reachable_window`: a reachable endpoint with the server's Finished and
  not the client's is at `.clientStart`, `.clientVerify` or
  `.clientFinished`, with `response = none`.

Axioms of every new theorem: propext, Classical.choice and Quot.sound (or
fewer).

## Statements, before and after
- `Supported`, suite clause: before `1 < info.recordLimit`, after
  `handshakeRecords < info.recordLimit` with `handshakeRecords = 5 * 1025`.
  Not a weakening of any RFC statement: an engine limit under RFC 8446
  sections 4.6.3 (handshake keys are never updated) and 5.5 (the defined
  suites' limits are far above it).
- `Supported`: gains `CredentialsOk k cfg` (sections 4.2.3 and 4.4.3).
- `Step.send`, `Step.sendFlight`, `StepL` twins: gain the fewest-records
  premise. Section 5.1 lets a sender fragment as it likes, so this is the
  engine's choice, not an RFC weakening.
- `EventStep.sent_step`: before, any chunking of the message gave a stream
  step; after, any chunking in the fewest records.
- `client_flight_enabled`: the old form is false (`client_flight_enabled_false`,
  round 25). Fable's form is not proved yet; its witnesses 1 and 2 are.
- Key stability: the read side is proved (round 26); the write side remains.

## Changed engine definitions (for the Codex TLS lane and the QUIC lane)
The definitions commit dc4065f1f5, listed at the top of this file. No
other engine definition changed this round.

# TLS spec completion: handoff (round 25, 2026-11-18)

Branch rebuild/tls-complete-history. The full history is in the CRM note
crm/ideas/tls-complete-opus-20261117.md. The brief is Fable's
crm/ideas/lane-briefs-fable-20261118/tls.md, corrected for steps 4 and 5 by
crm/ideas/tls-connectionrun-decision-fable-20261118.md, and for the A.1
alerts and the clock by crm/ideas/tls-a1-alerts-tick-decision-fable-20261118.md.
Owner decisions: crm/ideas/lane-decisions-20261118.md.
Scripts, logs and commit messages are in `.fictionet-comp-work/tls-r25-scratch/`:
- `build.sh [module ...]` runs `lake build --wfail` for engines/tls in the
  Lean slice (20 GB cap), after sourcing cand6j-env.sh from the worktree;
- gate with `force-all/mac-gate.sh <commit> engines/tls/verification
  protocols/tls/verification/spec protocols/x509/verification/spec
  protocols/x509/verification protocols/keys/verification/spec
  engines/quic-conn/verification engines/quic-streams/verification
  specs/agreement`.

Local `lake build --wfail` of all of engines/tls/verification is green at
the tip, with no sorry. TlsEngineSpec.lean and TlsProtoSpec.lean did not
change this round. Main is not merged.

Gate: round 24's gate of a835d3b09b was still waiting for the Mac lock when
this round started (its log is empty), and still waiting at the end. This
round started one gate of 0133cddf8f (log `tls-r25-scratch/gate1.log`,
`force-all/mac-gate-logs/0133cddf8f3c10833d2e07de19e6e3b5ad205b28.log`);
it was waiting for the lock at the end of the round. 0133cddf8f contains
a835d3b09b. Not retried.

## Needs Fable: `client_flight_enabled` is false as planned

tls.md (correction 2) planned: at every reachable client with
`serverFinished = true`, `clientFinished = false`, not failed, write side
open and canceled-free, and `output.length + (ticketLimit + 6) ≤
outputLimit`, one `.sendFlight messages` input reaches `clientFinished =
true` without failing. TlsFlightEnabled.lean (090c3b4f75) shows three ways it fails:

1. **A held send (reached on a real run).** Section 5.1 and the send
   cursor: `Step.send` may hold all its effects in `outgoing` (`Emit.held`),
   and `Step.sendFlight` needs `outgoing = []` for a client
   (`Step.sendFlight_idle`). On `mainAuthRun`'s first eight steps the client
   then sends its empty Certificate with every effect held (`heldStep`,
   state `mHeld`): it owes its Finished, its output queue is empty, and no
   `.sendFlight` has a transition. `client_flight_enabled_false :
   ¬ ClientFlightEnabled postCodec crypto postConfig`. `Run.reachable_of_fits`
   makes the run's state reachable.
2. **EndOfEarlyData (any configuration; not yet on a run).** Section 4.5:
   with early data accepted, the client sends EndOfEarlyData after the
   server's Finished under the early key, and then its flight under the
   handshake key. EndOfEarlyData is a `boundaryMessage`, so it ends its
   flight: `Step.sendFlight_eoed_owed` (a client at `.clientStart` with
   `earlyAccepted = true` and `clientFinished = false` ends every flight with
   `clientFinished = false`). `earlyClientRun` (item 3 below) would reach
   it if it skipped the `.cancel`.
3. **Record room (any configuration; not reached on a run).** `Supported`
   allows `recordLimit = 2`, and section 4.6.3 updates no handshake key.
   A client that sent its Certificate and CertificateVerify in two records
   has no record for its Finished: `Step.sendFlight_exhausted`. Every
   example crypto has `recordLimit = 1024`, so no example run reaches it;
   a run would need a second crypto with its own `Supported` proof.

A fourth obstacle, found while reading and not checked with a
counterexample: a client at `.clientVerify` must pass its own `cvChecks`,
which asks `k.verify` to accept its own signature under `authenticationKey`.
`Supported` has no law that `k.verify` accepts `k.sign`'s output for the
credential's key.

Strongest true form, proposed (not proved; its shape is a design choice):
add `e.connection.outgoing = []` (or conclude with a `Path` of `.drain` and
`.flush` steps before the flight, which `Step.flush` always allows while
`outgoing ≠ []`); let the conclusion take a `.send .endOfEarlyData` step
first when `earlyAccepted = true ∧ earlyEnded = false` (section 4.5); and
either add a `Supported` clause that the handshake write key has room for a
client's whole handshake (bounded by the credential chain) or a premise
`(writeTraffic cfg c).sequence + n ≤ recordLimit`. The proof then needs a
reachable client-window invariant (phase in `.clientStart ..
.clientFinished`, a handshake write key under `c.suite` with `k.suite
c.suite = some info`, `c.hash = info.hash`), and for `.clientVerify` the
sign/verify law. `quiet_reachable` (QUIC decision, item 6) needs the same
facts and its server twin.

## Done this round
- **090c3b4f75, `client_flight_enabled`** (above): the real-run
  counterexample, `Step.sendFlight_eoed_owed`, `Step.sendFlight_exhausted`,
  `SendRecord.handshake_room`, `SendChunks.handshake_room`,
  `Run.reachable_of_fits`.
- **0133cddf8f, `reachable_early_read`** (TlsEarlyRead.lean): a reachable
  server with `earlyAccepted = true` and `earlyEnded = false` holds the
  early read key; `reachable_early_readTraffic` (readTraffic is that key);
  `reachable_early_window` (the server is in its own flight or at
  `.clientStart`). Invariant `EarlyReadKept`, kept by every step.
- **ef42213164, the early suite.** `EarlyReadKept` also carries the early
  suite, so `reachable_early_suite` (`c.suite = c.earlySuite` in the window,
  RFC 8446 4.2.10 "The selected cipher suite") and
  `reachable_early_trafficSuite` (the receiver's `c.suite` is the read key's
  `trafficSuite`). Round 24's item 3 asked for this fact or an engine
  change to `ReceiveRecord.encrypted`; no engine change is needed.
- **b746c83a14, `handshakeService_quiet`:** `Quiet p ↔ p ∈ [1, 4, 5, 6,
  7, 11]`, the set Fable predicted. 2 and 3 fail on the unreported client
  handshake secret, 8 and 9 on the owed Finished (`LocalTurn`), 10 on the
  unreported client application secret, 12 and up have no state.
  `clientState7` holds no handshake secret (Fable's open check) and the
  server application secret of event 8 (`clientState7_fields`).

Axioms of every new theorem: propext, Classical.choice and Quot.sound.

## Changed engine definitions (for the Codex TLS lane and the QUIC lane)
None. TlsEngineSpec.lean, TlsQuicInterface.lean and TlsProtoSpec.lean are
unchanged this round. TlsQuicServiceExample.lean gained theorems only.

## Statements, before and after
- `client_flight_enabled` (tls.md, correction 2): false as planned
  (`client_flight_enabled_false`); the true form waits for Fable (above).
- `handshakeService_quiet`: proved as Fable stated it.
- `reachable_early_read`: proved as Fable stated it.

## Review findings
Not revisited this round. The findings file's S1 to S12, TLS-D1 to D3 and
the two TLS-H1 items keep the verdicts of earlier rounds.

## Next, in order
1. Read both gate logs (0133cddf8f, and a835d3b09b if it ran).
2. Fable's decision on `client_flight_enabled`, then its proof and
   `quiet_reachable`.
3. Key stability: every state holding a key name holds the same secret,
   `trafficSuite` and hash. Plan: a one-step lemma over `StepL` (names held
   after a step were held before with the same material, or rank higher:
   plaintext < early < handshake < application g), and "failed states hold
   nothing". The early read key now has its suite fact (`EarlyReadKept`);
   the application names need the log's KeyUpdate count to track the
   engine's key changes.
4. `keyedCrypto`, `earlyRun` (seven steps), the refusal on it
   (`ReceiveRecord.early_bad_mac`), `earlyClientRun`, as Fable's A.1
   decision lists. `reachable_early_read` and `reachable_early_trafficSuite`
   discharge the key facts `earlyRun`'s frames need.
5. `r.frames n`, `AcceptedReceiveRunOk`, `EarlyTrafficBound`,
   `connectionRunOk` with `(!fromServerOf cfg)`.
6. Byte bounds (check 1) and work bounds (check 5). Not started.

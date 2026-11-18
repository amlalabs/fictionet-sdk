# TLS spec completion: handoff (round 22, 2026-11-18)

Branch rebuild/tls-complete-history. The full history is in the CRM note
crm/ideas/tls-complete-opus-20261117.md. The brief is Fable's
crm/ideas/lane-briefs-fable-20261118/tls.md, corrected for steps 4 and 5 by
crm/ideas/tls-connectionrun-decision-fable-20261118.md, with the owner's
decisions in crm/ideas/lane-decisions-20261118.md (decision 8 for TLS;
decision 1 for every top theorem). Scripts, logs and commit messages are in
`.fictionet-comp-work/tls-r22-scratch/`:
- `build.sh [module ...]` runs `lake build --wfail` for engines/tls in the
  Lean slice (20 GB cap), after sourcing cand6j-env.sh from the worktree
  (no overrides);
- gate with `force-all/mac-gate.sh <commit> engines/tls/verification
  protocols/tls/verification/spec protocols/x509/verification/spec
  protocols/x509/verification protocols/keys/verification/spec
  engines/quic-conn/verification engines/quic-streams/verification
  specs/agreement`. No local xtask gate.

Local `lake build --wfail` of all of engines/tls (which builds
protocols/tls/verification/spec) is green at the tip. Nothing outside
engines/tls changed this round. Main is not merged.

Gate: 9dee088280 (rounds 18 to 22 up to the TLS-H1 fix, base fc2fde7bed)
was sent to the Mac in one run; its log is
`force-all/mac-gate-logs/9dee08828060f36ee2f18427a6baa976010fdb14.log`
and `tls-r22-scratch/gate1.log`. c869075fbb (ReceivePoint) came after it
and is not gated.

## Done this round
- **5d64d75102, `KeysAgree.peerHandshake` and `peerApplication`** (Fable's
  verdict: keep the round-21 `application` form; add two receive fields).
  Doc: "at each own and each received Finished". New:
  `LabeledRun.clientPeerApplication` (vacuous on a client),
  `Tls.HandshakeHistory.serverFinishedCount` (one server Finished once
  past it, none before), `finishedStage`, `LabeledRun.serverFinishedStep`,
  `noServerFinished`, `noClientFinished`; `keysAgree_of_noFinished` takes
  the no-peer-Finished fact. Instances with real keys: `cvRun` (server
  Finished received at step 6) and `mainAuthRun` (step 7);
  `cvKeysEnvironment` and `mainKeysEnvironment` now carry the server
  handshake secret the client held before that step. `retryRun`,
  `ticketRun`, `certRun` meet the fields because their logs hold no peer
  Finished.
- **9dee088280, TLS-H1 (re-confirmed, fixed).** See verdicts.
- **c869075fbb, `ReceivePoint`** (TlsReceivePoint.lean), the receive twin of
  `CommitPoint`: `ConsumeL/DeliverL/ReceiveRecordL/StepL.receiveAt`,
  `LabeledRun.receiveAt`, `LabeledRun.peerFinishedAt` (the secret a peer
  Finished was checked against is `r.states m`'s), `LabeledRun.stepOf`,
  `LabeledRun.serverFinished_mem`. Witnesses (TlsReceivePointExample.lean):
  `cvRun_peerFinished`, `mainAuthRun_peerFinished`: the check read
  `env.keys.serverHandshake`. No receive step commits a secret-changing
  message before a Finished in the same step (boundary messages end their
  record, `ReceiveHandshake.accept`), so the field is stated at `r.states m`
  as Fable wrote it.

## Verdicts
- Fable's receive fields: re-confirmed against TlsSentEventsRun.lean,
  TlsFinished.lean (`CommitPoint`), TlsEngineSpec.lean:1888 (the server
  Finished erases `serverHandshakeSecret`, so the field must read the state
  before the step, as it does) and `ReceiveHandshake.accept`.
- TLS-H1 holds. The engine's two server SHA-1 rules (`SentCertificate`, the
  server credential choice) forbade a SHA-1 fallback whenever any
  configured nonempty SHA-1-free X.509 chain existed; the protocol
  (`ServerCertificateOk`, RFC 8446 4.2.3) forbids it only when a *valid*
  one exists. The sender proof discarded the validity witness. Fix:
  `Crypto.ownChainValid`, the rules require it of the alternative, and
  `CertificateEnvironment.validChain` equates it with `facts.validChain` on
  configured X.509 chains. Its effect on `client_flight_enabled` is nil
  (a client may always answer with an empty Certificate); it matters for
  the server twin.
- TLS-H2 (shared indexed-event package): not used yet.

## Changed engine definitions (for the Codex TLS lane)
- `Crypto.ownChainValid : List Bytes → Bool` (new field).
- `SentCertificate` (server clause) and the server credential choice
  (~TlsEngineSpec.lean:2205): the SHA-1-free alternative must have
  `k.ownChainValid available.chain = true`.
- Proof side: `CertificateEnvironment.validChain`, `KeysAgree.peerHandshake`,
  `KeysAgree.peerApplication`.
- Nothing in TlsQuicInterface.lean.

## Statements, before and after
- `KeysAgree`: two fields added (above). sentEventsOk unchanged.
- No protocol statement changed.

## Scoping notes for the receive half (checked against the code)
- `AcceptedReceiveRunOk` has `.reject _ | .close => False`, so `r.frames n`
  must end at the first record that is not delivered or dropped.
- `ReceiveRecordL.handshakeAlert` (a server with accepted early data takes
  an alert under the client's handshake key, `alertFallback`) cannot be a
  frame: `ReceiveRecord.deliver` deprotects with `runReadKey` (early).
  Every such alert ends reading (fatal: erase; close_notify: readClosed),
  so the frames end before it and no statement changes.
- `ReceiveFrame.sentRecords` are `SendEv`s; the sent half needs
  `SentRecordsWitnessOk` over every record, which `SendRecord.refines`
  gives per record but not yet as a run.

## Next, in order
1. Read the gate result for 9dee088280; gate c869075fbb onward next time.
2. Server witnesses Fable asked for: a server run that receives a main
   client Finished (extend `ticketRun` with the client Finished record) and
   one that receives a post-handshake client Finished (`cvRun`'s peer).
   Neither run exists yet.
3. The receive half: `r.frames n` from `ReceiveRecordL`, `readCrypto`,
   run-level `recordSeal`/`recordIv`, then `AcceptedReceiveRunOk`,
   `EarlyTrafficBound`, `connectionRunOk` with `(!fromServerOf cfg)`.
4. Byte bounds (check 1), work bounds (check 5), `client_flight_enabled`,
   `handshake_complete`, decision 1 on every top theorem.

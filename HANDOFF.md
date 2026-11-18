# TLS spec completion: handoff (round 20, 2026-11-18)

Branch rebuild/tls-complete-history. The full history is in the CRM note
crm/ideas/tls-complete-opus-20261117.md. The brief is Fable's
crm/ideas/lane-briefs-fable-20261118/tls.md, with the owner's decisions
in crm/ideas/lane-decisions-20261118.md (decision 8 for TLS; decision 1
for every top theorem). Scripts, logs and commit messages are in
`.fictionet-comp-work/tls-r20-scratch/`:
- `build.sh [module ...]` runs `lake build --wfail` for engines/tls in the
  Lean slice (20 GB cap), after sourcing cand6j-env.sh from the worktree
  (no overrides);
- RFC 8701's text is in `tls-r20-scratch/rfc/rfc8701.txt`;
- gate with `force-all/mac-gate.sh <commit> engines/tls/verification
  protocols/tls/verification/spec protocols/x509/verification/spec
  protocols/x509/verification protocols/keys/verification/spec
  engines/quic-conn/verification engines/quic-streams/verification
  specs/agreement`. No local xtask gate.

Local `lake build --wfail` of all of engines/tls (which builds
protocols/tls/verification/spec) and of specs/agreement is green at the
tip. The Mac is still paused for main candidate 8q, so nothing from rounds
18 to 20 is gated. Gate 3ce2061eb7 through the tip in one run when the
coordinator reopens gates. Main is not merged (waits for the QUIC lane's
fit).

## Done this round
- **214dc9d9d7, RFC 8701 GREASE (both directions).** Protocol spec:
  `Grease.values`, `Grease.pskModes`, `IsGrease`, `IsGreasePskMode`,
  `IsGreaseAlpn`. Senders: ClientHello GREASE suites, extensions, groups,
  versions, schemes (section 3.1); CertificateRequest GREASE extensions
  (schemes were already free) and NewSessionTicket GREASE extensions
  (section 4.1); no GREASE value negotiated (sections 3.2, 4.2) in
  `KeyChoiceOk`, `HelloRetryRequestOk`, `EncryptedExtensionsOk`,
  `CertificateVerifyOk`. Receivers: new must-faults with no named alert
  (`HelloVersionFault.grease`, `HelloCommonFault.greaseVersion`,
  `RetryFault.greaseGroup`, `ServerHelloFault.greaseGroup`,
  `ExtBlockFault.grease` for SH/HRR/EE/Certificate,
  `EncryptedExtensionsFault.greaseAlpn`, `CertificateVerifyFault.grease`);
  GREASE in a ClientHello, CertificateRequest or NewSessionTicket is
  unknown (`grease_not_inScope`, `Recognition.not_grease`). Witnesses in
  TlsGreaseExample.lean: `greaseRequest_ok`, `greaseRequest_accepted`,
  `extChecks_grease`.
- **0e87ad70f8, the client Certificate event.**
  `LabeledRun.clientCertificateEventOk`, with `noClientCertificate` (no
  client Certificate in the log before the client's flight passes it) and
  `mem_outstanding_of_noCert`. `CertificateEnvironment` gains
  `oidRecognized` and `matchesFilter`. Witnesses on real runs:
  `cvRun_clientCertificateEventOk` (the chain) and
  `postRun_clientCertificateEventOk` (empty), both post-handshake, in
  `cvEnvironment` (now naming the leaf as the endpoint's own certificate).

## Verdicts
- GREASE (coordinator's call): done. RFC 8701 is now in scope; the round
  19 observation on `CertificateRequestOk` is closed. Note: the
  coordinator's text cites section 3.2 for the CertificateRequest
  permission; in RFC 8701 it is section 4.1 (3.2 is the server receiving a
  ClientHello). The spec cites 4.1.
- New finding (re-confirmed by reading `Supported` and `GroupServicesOk`):
  nothing kept a GREASE value out of the engine's configured groups,
  credential schemes or ALPN list, so the engine could negotiate one
  (RFC 8701 sections 3.2, 4.2). Fixed with `GreaseFree` in `Supported`.
- The engine sends no GREASE, so its existing receive rules already
  reject every server-negotiated GREASE value (they are values it never
  offered). Its per-extension receive checks ignore GREASE
  (`extChecks_grease`).

## Changed engine definitions (for the Codex TLS lane)
- `GreaseFree` (new): no GREASE value in `cfg.groups`, in any credential's
  `schemes`, or in `cfg.alpn`. It is the last conjunct of `Supported`
  (after `CodecExtensions w`); projection `Supported.greaseFree`. The Rust
  config validation must refuse such configurations.
- `SentCertificate`: the oid_filters clause reads the request's filters
  with the protocol grammar (`Tls.ExtIs es Tls.ExtType.oidFilters
  Tls.oidFiltersG fs`) instead of the codec (`ExtIs w es 48 (.filters
  fs)`).
- Proof side: `CertificateEnvironment` has `oidRecognized` and
  `matchesFilter`. Every `Supported` instance carries `GreaseFree`
  (`GreaseFree.withCredentials` for configurations that change only the
  credentials).
- The QUIC lane's copy of these files and its `Supported` instances need
  the `GreaseFree` conjunct.

## Next, in order
1. Gate (see above) when gates reopen.
2. **`LabeledRun.sentEventsOk`.** Dispatch on `e.body` over the event
   theorems. Problems found while scoping it:
   - the client policy: `firstClientHelloOk` gives `senderPolicy` at the
     nowMs of the step that sent the first hello, not `(r.states 0).nowMs`
     as tls.md's `connectionRunOk` statement writes. Define
     `r.clientPolicy` from the step that logged index 0 (unique by
     `logStep_unique`); `secondClientHelloOk`'s step `m` is that step.
   - `ages`: `retryAges ... (r.states n).nowMs ch1` with `n` the step that
     sent the second hello; needs "at most one second hello" from
     `HandshakeHistory` (after a retry, `Next.retry` needs
     `retried = false`).
   - hello, ServerHello and EncryptedExtensions theorems are stated by step
     (`SendsHello`, `Answers`, `SendsEncryptedExtensions`), not by log
     index; each needs the index bridge (`eventStep`, `logStep_unique`).
   - Finished needs `KeysAgree` (tls.md) in place of the per-event key
     equalities; CertificateVerify needs `EngineEnvironment` and
     `SigningEnvironment`; Certificate both of those and
     `CertificateEnvironment`; NewSessionTicket `PskLimits`.
   - the first conjunct (`HandshakeHistory history s ∧ s.Next e next`)
     comes from `cp.replays` and the step's own `Next`.
3. Then tls.md's order: the receive half and `connectionRunOk`, byte and
   work bounds, `client_flight_enabled` (through `flush_path`;
   `SendChunks.exists_records` gives the records), `handshake_complete`,
   decision 1 on every top theorem, delete the stub `clientPolicy` and
   `ClientEarlyDataOk_of_offer`.
4. A main-handshake client Certificate witness (both witnesses this round
   are post-handshake; no labeled run sends a main-handshake client
   Certificate yet).

# TLS spec completion: handoff (round 26, 2026-11-18)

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
Scripts, logs and commit messages are in `.fictionet-comp-work/tls-r26-scratch/`:
- `build.sh [module ...]` runs `lake build --wfail` for engines/tls in the
  Lean slice (20 GB cap), after sourcing cand6j-env.sh from the worktree;
- gate with `force-all/mac-gate.sh <commit> engines/tls/verification
  protocols/tls/verification/spec protocols/x509/verification/spec
  protocols/x509/verification protocols/keys/verification/spec
  engines/quic-conn/verification engines/quic-streams/verification
  specs/agreement`.

Local `lake build --wfail` of all of engines/tls/verification is green at
the tip, with no sorry. TlsEngineSpec.lean, TlsQuicInterface.lean and
TlsProtoSpec.lean did not change this round. Main is not merged.

Gates: round 24's gate of a835d3b09b and round 25's gate of 0133cddf8f
(which contains it) were both still waiting for the Mac lock at the end of
this round, after 85 and 30 minutes. Both logs are empty. No new gate was
started, and neither was retried.

## Next, in order
1. Read both gate logs. Gate the tip once they finish.
2. **Fable's `client_flight_enabled` decision, the definitions commit first**
   (decision file, "Changed definitions"): A, the fewest-records premise on
   `Step.send`, `Step.sendFlight` and their `StepL` twins; B,
   `handshakeRecords := 5 * 1025` and `handshakeRecords < info.recordLimit`
   in `Supported`; C, `CredentialsOk` in `Supported`; the example
   `info.recordLimit` from 1024 to 2 ^ 24; every `Supported` instance
   re-proved (12 in engines/tls: `supported`, `retrySupported`,
   `serverSupported`, `certSupported`, `quicSupported`, `quicServerSupported`,
   `largeSupported`, `spSupported`, `ticketSupported`, `services`,
   `postSupported`, `badSupported`, `pskSupported`). Change A touches 19
   files that build or take apart send steps (`grep -l "Step\.send\b"`),
   including engines/quic-conn/verification/QuicConnEngineSpec.lean. One
   commit, its sha here and to the coordinator, before any proof.
   Fable's order puts counterexamples for findings 4 to 6 before it.
3. Then `ClientMessagesInv`, `ClientRecordsInv` and the flag lemma,
   `client_messages_enabled`, `client_flight_enabled`,
   `client_flight_enabled_with`, the witnesses (`mHeld_flight`,
   `mainCertRun`, `earlyFlightRun`), and `quiet_reachable` (client window,
   then the server twin and the hello phases).
4. The write half of key stability (`writeAt_stable`), the same way as the
   read half below. Watch `sentFlight`, which takes `sent.write` when the
   planned key kept its epoch.
5. `keyedCrypto`, `earlyRun`, the refusal on it, `earlyClientRun` (Fable's
   A.1 decision). `ReceiveRecord.opened` and `ReceiveRecord.early_bad_mac`
   are already proved (TlsReceiveOpened.lean).
6. `r.frames n`, `AcceptedReceiveRunOk`, `EarlyTrafficBound`,
   `connectionRunOk` with `(!fromServerOf cfg)`. `readCrypto_at` (below)
   is the key fact the frames need.
7. Byte bounds (check 1) and work bounds (check 5). Not started.

## Fable's decision, re-checked by reading
- Finding 4 (own signature): confirmed. `Supported` has no clause on
  `k.sign` or `k.verify` (`CertificateServicesOk` covers certificate syntax,
  PSS parameters, X.509 and weak signatures only). `SentVerify` fixes
  `cv.signature = k.sign …` and `cvChecks`' last check asks `k.verify` to
  accept it.
- Finding 6 (legacy scheme): confirmed. `ChainFits` and `SentCertificate`'s
  client branch never test `legacySignature`, `SentVerify` only asks
  `cv.algorithm ∈ cred.schemes`, and `cvChecks`' first check refuses a
  legacy scheme. A credential with `schemes = [0x0401]` therefore passes
  `SentCertificate` and has no CertificateVerify.
- Finding 5 (signature length) and finding 7 (an early-data client that
  cancels may have no record left for close_notify) are not checked yet,
  in Lean or by reading.
- No Lean counterexample was built for findings 4 to 6.

## Done this round
- **77c50d0cd9, c920f23d65, d96e332bc1: key stability, read side**
  (TlsKeyStability.lean, TlsKeyStabilityRun.lean).
  - `LabeledRun.readAt_stable`: if `r.readAt m1 t = some tr1`,
    `r.readAt m2 t = some tr2` and `m1 ≤ m2`, then `SameKey (r.states m1)
    tr1 (r.states m2) tr2`: the same epoch and secret (`keyOf`), the same
    `trafficSuite` and the same `trafficHash`. Only the sequence differs.
  - `LabeledRun.readCrypto_at`: for every `m ≤ n` with `r.readAt m t =
    some tr`, `(r.readCrypto n).decrypt t` is the engine's open with `tr`
    at `r.states m`, and `(r.readCrypto n).iv t` is that key's IV.
  - `StepL.readOut`: every step erases the state or moves the read side as
    `ReadMove` says, and a peer KeyUpdate shows in its log (`peerKU`).
  - `commit_early`, `commit_main`, `commit_shape`: one committed message
    keeps the early suite, hash and key (or drops it) once the first
    ClientHello is past, and keeps the suite, hash and read key (or moves
    it to an application key) once the ServerHello is past.
  - Invariant `ReadShape` (with `FailedEmpty`): the early read key has the
    early epoch; the ordinary one never does; the early read key exists only
    between the first ClientHello and a HelloRetryRequest; a Finished moves
    the phase on; an application read key exists only after the peer's
    Finished; a protected read key means the ServerHello is past.
- TlsEarlyRead.lean: its seven `commit_*` field lemmas that clash by name
  with TlsRuntime.lean and TlsHistory.lean are now `private`, so it can be
  imported with them. No statement changed.

Axioms of every new theorem: propext, Classical.choice and Quot.sound.

## Changed engine definitions (for the Codex TLS lane and the QUIC lane)
None this round. The definitions commit of Fable's decision (above, next
step 2) is the next change both lanes need.

## Statements, before and after
- Key stability (HANDOFF round 25, step 3): proved for the read side as
  planned. The write side remains.
- `client_flight_enabled`: the old form is false (`client_flight_enabled_false`,
  round 25). Fable's new form is not proved yet.

## Review findings
Not revisited this round. The findings file's S1 to S12, TLS-D1 to D3 and
the two TLS-H1 items keep the verdicts of earlier rounds.

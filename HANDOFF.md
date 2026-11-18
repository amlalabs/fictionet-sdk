# TLS spec completion: handoff (round 19, 2026-11-18)

Branch rebuild/tls-complete-history. The full history is in the CRM note
crm/ideas/tls-complete-opus-20261117.md. The brief is Fable's
crm/ideas/lane-briefs-fable-20261118/tls.md, with the owner's decisions
in crm/ideas/lane-decisions-20261118.md (decision 8 for TLS; decision 1
for every top theorem). Scripts, logs and commit messages are in
`.fictionet-comp-work/tls-r19-scratch/`:
- `build.sh [module ...]` runs `lake build --wfail` for engines/tls in the
  Lean slice (20 GB cap), after sourcing cand6j-env.sh from the worktree
  (no overrides);
- gate with `force-all/mac-gate.sh <commit> engines/tls/verification
  protocols/tls/verification/spec protocols/x509/verification/spec
  protocols/x509/verification protocols/keys/verification/spec
  engines/quic-conn/verification engines/quic-streams/verification
  specs/agreement`. No local xtask gate.

Local `lake build --wfail` of all of engines/tls is green at the tip. The
Mac is paused for main candidate 8q (mac-gate.sh exits 75), so nothing from
rounds 18 and 19 is gated yet. Gate 3ce2061eb7, 9d243acc75, b75eac67aa and
every round 19 commit in one run when the coordinator reopens gates.
Protocol spec (protocols/tls) is unchanged this round.

## Done this round
- **6eb7378e39, the 100,048-octet Certificate witness (S10).**
  TlsSendCursor: `SendRecord.fragment_le`, `SendChunks.records_needed`,
  `writeTraffic_bumpWrite`, `trafficSuite_bumpWrite`, `bump_sequence`, and
  the reusable `SendChunks.exists_records` (under a protected write key with
  room, a message of any length has a send in ceil(n / 2^14) records).
  TlsLargeCertificateExample: `largeConfig` (certRun's server, chain of 820
  copies of the X.509 leaf, ticketLimit 0, outputLimit 6);
  `largeCertificate_needs_cursor` (every send of it that emits everything
  at once has more than six effects); `largeCertificate_sent` (a Path from
  the initial endpoint: ClientHello in, ServerHello, EncryptedExtensions,
  then the Certificate in seven held records flushed and drained one at a
  time, ending with an empty queue).
- **07adc163e5, `NegotiationHeld`** (TlsNegotiationHistory): request
  contexts are the log's CertificateRequest contexts; the log holds the
  server's EncryptedExtensions exactly when the phase is past it; the
  negotiated certificate types are the protocol's
  `NegotiatedCertificateType` of it. `LabeledRun.negotiationHeld`.
- **c9a4053d92, the CertificateRequest sender event.**
  `LabeledRun.certificateRequestEventOk`, `Tls.HandshakeHistory.pskOf`,
  `Tls.HandshakeHistory.lastHello`; `CommitPoint.negotiation`. Witness
  `requestRun` / `requestRun_certificateRequestEventOk` (certRun's server
  sends a CertificateRequest after EncryptedExtensions).
- **93359ef07d, the server Certificate sender event.**
  `LabeledRun.serverCertificateEventOk`, `advertised_of_certSigs`, the new
  contract `CertificateEnvironment` (owns, available, signerKeyParameters,
  usesSha1, signingAllowed) with instance `certEnvironment_certificates`.
  Witness `certRun_serverCertificateEventOk` (certRun step 4).

## Verdicts
- S10 (send cursor): closed on a real run (6eb7378e39).
- New finding, CertificateRequest sender (re-confirmed by reading
  SenderChecks against `Tls.CertificateRequestOk`): the engine could send
  an extension type the section 4.2 table does not allow in a
  CertificateRequest, or a malformed oid_filters list. Fixed in the engine.
- New finding, server Certificate sender (re-confirmed against
  `Tls.ServerCertificateOk`): the engine's "signed with advertised
  schemes" and "no SHA-1" choices were conditional on a chain that also
  fits the client's signature_algorithms (`ChainFits`), so a server with a
  fitting SHA-1 chain and a non-fitting chain without SHA-1 could send the
  SHA-1 chain, which the protocol forbids (RFC 8446 section 4.2.3). Entry
  extensions could also echo an unknown type. Fixed in the engine.
- Observation (protocol spec, not changed): `Tls.CertificateRequestOk`
  requires every CertificateRequest extension to be in the section 4.2
  table, which excludes GREASE values that RFC 8701 section 3.2 lets a
  server send. Flag for the owner; the engine now follows the protocol.

## Changed engine definitions (for the Codex TLS lane)
- `SenderChecks` for `.certificateRequest`: two new conjuncts, (1) every
  extension is `Tls.AllowedIn .cr` with `Tls.ExtBodyValid .cr` when in
  scope; (2) oid_filters: unique DER OIDs, well-formed Key Usage and
  Extended Key Usage values, no anyExtendedKeyUsage (RFC 8446 4.2.5).
- `SentCertificate`: three new conjuncts in the `let es` block, (1) server,
  X.509: some configured `ChainSigned` credential implies the sent one is
  `ChainSigned`; (2) server, X.509: some configured X.509 chain with
  `NoSha1` implies the sent one is `NoSha1`; (3) every entry extension is
  `Tls.AllowedIn .ct` with `Tls.ExtBodyValid .ct` when in scope.
- `UsableCredential`: the same two chain clauses as (1) and (2).
- Proof side: `CommitPoint` has a new field `negotiation`;
  `CommitPoint.here`, `LocalFlightL.commitAt`, `StepL.commitAt` take the
  `NegotiationHeld` invariant.
- Examples: `retryExtension` decodes signature_algorithms in a
  CertificateRequest; `certEnvironment` names the leaf as its own
  certificate.

## Next, in order
1. Gate (see above) when gates reopen.
2. **The client Certificate event** (`LabeledRun.clientCertificateEventOk`).
   Plan: same shape as the server case. Needed: the request is
   outstanding (main: `initialRequest` from AuthHeld and no client
   Certificate yet in the log; post: PostHeld's `requests ⊆
   outstandingRequests`), `requestFor` gives `cr.context = c.context`,
   contracts `oidRecognized` (facts implies k) and `matchesFilter` (k
   implies facts) added to `CertificateEnvironment`, the bridge from
   `Tls.ExtIs ... oidFiltersG` to the engine's `.filters` (extIs_of_proto at
   place .cr). Witness: cvRun step 9 (client Certificate) and postRun's
   empty Certificate.
3. `LabeledRun.sentEventsOk` (dispatch on `e.body`), then tls.md's order:
   the receive half and `connectionRunOk`, byte and work bounds,
   `client_flight_enabled` (through `flush_path`; `SendChunks.exists_records`
   gives the records), `handshake_complete`, decision 1 on every top
   theorem, delete the stub `clientPolicy` and `ClientEarlyDataOk_of_offer`.

## Main not merged
Main breaks quic-conn's QuicTlsFit until the QUIC lane's fit lands for the
new interface (3ce2061eb7). This round did not touch TlsQuicInterface.lean.

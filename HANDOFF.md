# TLS spec completion: handoff (round 18, 2026-11-18)

Branch rebuild/tls-complete-history. The full history is in the CRM note
crm/ideas/tls-complete-opus-20261117.md. The brief is Fable's
crm/ideas/lane-briefs-fable-20261118/tls.md, with the owner's decisions
in crm/ideas/lane-decisions-20261118.md (decision 8 for TLS; decision 1
for every top theorem). Scripts, logs and commit messages are in
`.fictionet-comp-work/tls-r18-scratch/`:
- `build.sh [module ...]` runs `lake build --wfail` for engines/tls in the
  Lean slice (20 GB cap), after sourcing cand6j-env.sh from the worktree
  (no overrides);
- gate with `force-all/mac-gate.sh <commit> engines/tls/verification
  protocols/tls/verification/spec protocols/x509/verification/spec
  protocols/x509/verification protocols/keys/verification/spec
  engines/quic-conn/verification engines/quic-streams/verification
  specs/agreement`. No local xtask gate.

## Done this round
- **3ce2061eb7, correction 1 (TLS-D1): the checked QUIC walk.** Local
  `lake build --wfail` of all of engines/tls is green. Mac gate: not run yet
  (the Mac was paused for a main candidate; the coordinator said to gate
  3ce2061eb7 and the later commits in one run when it tells us gates are
  open). The coordinator has the sha and told the QUIC lane.
  - TlsQuicInterface: `RefusedWith`, `EventStep` with every engine check
    (`.took` also needs `w.encodable m`), fatal `.refused` (erases),
    `FreshState`, `receiveLevel` as a theorem, `Walk.refused_last` (nothing
    follows a refusal), `Walk.peerFinished_taken`, `Walk.complete_authentic`,
    `RefusedWith.keyUpdate`, `EventStep.sent_step`, `EventStep.took_receive`.
  - Services re-proved as real handshakes (TlsQuicServiceExample):
    `clientService` and `handshakeService` on `certCrypto`/`certQuicConfig`
    (client connects to 192.0.2.1, trusts the X.509 example anchor, takes the
    new server leaf; client Finished is the engine's verify_data);
    `ticketService`/`plainService`/`sentinelService` on `quicPskConfig` (the
    PSK server over QUIC, so the PSK it selects is configured and the binder
    verifies). New: `handshakeService_authentic` (via
    `Walk.complete_authentic`), the negative example
    `badFinished_not_taken`, `badFinished_refused` (alert 51) and
    `refusedWalk` (the walk delivering the bad Finished where the good one
    was, ending in the refusal).
  - X.509 fixture (protocols/x509/.../X509PathExamples.lean): `serverAddress`,
    `serverAltName`, `serverLeaf` (the example leaf plus a non-critical
    subjectAltName iPAddress 192.0.2.1), `serverConfig`, `serverLeafSyntax`,
    `server_accepts`, `tls_server_leaf_authenticated` (Authenticated as
    `.serverIp 192.0.2.1` under the example anchor).
  - Example codec: `ticketExtension` also decodes the NST early_data sentinel
    (`sentinelParses`), so the 0-RTT ticket passes the engine's NST checks.
- **9d243acc75, decision 8: `serverFor : Bool → ServerPolicy`.** Built
  (engines/tls and protocols/tls/verification/spec). Protocol: the SH and EE
  cases read `serverFor (historyRetry history).isSome`; `EarlyTrafficBound`
  reads `serverFor false`. Engine: `LabeledRun.serverFor b`; `answer_unique`
  now keyed by the flag (no "hellos differ" argument); new
  `HandshakeHistory.noHelloAfter`, `historyRetry_none/_first/_after`,
  `LabeledRun.answer_retry_stable`. The "second hello differs" lemmas at the
  top of TlsServerFor.lean are no longer used by `answer_unique`.
- **b75eac67aa, QUIC round 10 finding (re-confirmed): a ClientHello without
  quic_transport_parameters.** helloChecks (supported_versions, 70) runs
  before quicChecks (109), so a hello missing 43 and 57 is refused with 70
  and the old field (= some 109) excluded it. The ClientHello clause of
  `transportParameters` now asks for a refusal (`∃ a`); new
  `missingTransport_fault` (109 when 57 is the only fault); witnesses
  `refusalService`, `bareService` (109), `versionlessService` (70),
  `bareServices_reject`. Coordinator told. The EE clause is unchanged.

## Verdicts
- TLS-D1: re-confirmed (round 17) and fixed in 3ce2061eb7.
- handshakeService not a real handshake (round 17 finding): confirmed by the
  checked walk (the old witness does not build against it) and fixed.
- New finding while re-proving `ticketService`: the old server walk used
  `quicServerConfig`, which has no PSK, so its ServerHello selected a PSK the
  server does not hold. Fixed with `quicPskConfig`.
- New finding: `installEarly` gave a PSK server an early read key after any
  ClientHello whose first identity it knows, even without early_data, so no
  QUIC server without 0-RTT could meet `noEarlyKeys`. Fixed in the engine
  (below).
- TLS-D2 (position key): addressed by 9d243acc75.

## Changed engine definitions (for the Codex TLS lane)
- `installEarly` (TlsEngineSpec.lean): `earlyRead`/`earlyWrite` are set only
  when the ClientHello carries early_data (`Has ch.exts 42`); the early
  exporter secret and early suite/hash are set as before (RFC 8446 4.2.10).
- TlsQuicInterface.lean: `transportParameters` ClientHello clause (b75eac67aa),
  `RefusedWith` (new), `EventStep.sent/took/refused`
  premises, `FreshState` (new), `QuicTlsService.fresh` uses it,
  `QuicTlsService.receiveLevel` is no longer a field.
- Protocol spec (TlsProtoSpec.lean): `SentHandshakeEventOk`,
  `EarlyTrafficBound`, `ConnectionRunOk` take `serverFor : Bool →
  ServerPolicy`.

## Next, in order
1. Gate 3ce2061eb7, 9d243acc75 and b75eac67aa in one Mac run when the coordinator says
   gates are open.
2. The 100,000-octet Certificate witness for S10 with `outputLimit = 6`: a
   config `{certConfig with credentials := [chain of 820 copies of
   certLeaf], ticketLimit := 0, outputLimit := 6}` (every entry must be
   X.509 for `certificateChecks`), the certRun prefix under it, and
   `send_any_limit` on the Certificate step. A `SendChunks` existence lemma
   for 2^14-octet chunks under the handshake key is the reusable part (also
   needed by `client_flight_enabled`). Note: lengths at or above 128 octets
   stop `decide` in `X509Spec.lengthOctets` (wf `be256`); unfold
   `lengthOctets` and rewrite `be256` once, as `serverLeafDer_length` does.
3. Then tls.md's order: Certificate and CertificateRequest sender events,
   `sentEventsOk`, the receive half and `connectionRunOk` (take
   `r.serverFor` as is), byte and work bounds, `client_flight_enabled`
   (through `flush_path`), `handshake_complete`, decision 1 on every top
   theorem, delete the stub `clientPolicy` and `ClientEarlyDataOk_of_offer`.

## Main not merged
Main breaks quic-conn's QuicTlsFit until the QUIC lane's fit lands for the
new interface (3ce2061eb7).

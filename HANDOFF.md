# TLS spec completion: handoff (round 23, 2026-11-18)

Branch rebuild/tls-complete-history. The full history is in the CRM note
crm/ideas/tls-complete-opus-20261117.md. The brief is Fable's
crm/ideas/lane-briefs-fable-20261118/tls.md, corrected for steps 4 and 5 by
crm/ideas/tls-connectionrun-decision-fable-20261118.md, with the owner's
decisions in crm/ideas/lane-decisions-20261118.md (decision 8 for TLS;
decision 1 for every top theorem). Scripts, logs and commit messages are in
`.fictionet-comp-work/tls-r23-scratch/`:
- `build.sh [module ...]` runs `lake build --wfail` for engines/tls in the
  Lean slice (20 GB cap), after sourcing cand6j-env.sh from the worktree
  (no overrides);
- gate with `force-all/mac-gate.sh <commit> engines/tls/verification
  protocols/tls/verification/spec protocols/x509/verification/spec
  protocols/x509/verification protocols/keys/verification/spec
  engines/quic-conn/verification engines/quic-streams/verification
  specs/agreement`. No local xtask gate.

Local `lake build --wfail` of every module touched this round
(TlsReceivePoint, TlsServerFinishedExample, TlsServerPostAuthExample, and
the modules they import) is green. Nothing outside engines/tls changed.
Main is not merged.

Gate: 9dee088280 passed (round 22). This round gated aa088947bc (round
22's tip, which includes c869075fbb, ReceivePoint) once: it passed (exit 0,
3740 s). The log is in
`tls-r23-scratch/gate1.log` and
`force-all/mac-gate-logs/aa088947bce4879ceabce8caa76059ee61376616.log`.
The two commits of this round (f977c5b12f, 9f4cbe3ed3) are not gated.

## Done this round
- **f977c5b12f, a server run that receives the client's main Finished.**
  `ticketFinishedRun` (TlsServerFinishedExample.lean) is `ticketRun` plus
  one record: the PSK server opens the client's Finished under the client
  handshake key (`clientFinishedStep`, a real `ReceiveRecord.encrypted`
  step) and is connected. `ticketFinishedRun_keys`: `KeysAgree` at step 6
  with the own Finished (step 3) and the peer's main Finished (step 5) on
  real keys. `ticketFinishedRun_peerFinished`: that Finished was checked at
  a state whose client handshake traffic secret is the environment's.
  Shared lemmas in TlsReceivePoint.lean: `LabeledRun.clientFinished_connected`,
  `LabeledRun.clientFinishedStep`, `Tls.Body.finished_of_msgType`,
  `Tls.MainComplete.first` (a complete history has a first client Finished
  with none before it).
- **9f4cbe3ed3, a server run that receives a post-handshake client
  Finished** (the peer of `cvRun`). `postServerRun`
  (TlsServerPostAuthExample.lean, codec `spCodec` = `ticketCodec` plus
  post_handshake_auth in a ClientHello and the client's empty Certificate):
  receive a PSK ClientHello with post_handshake_auth, send ServerHello,
  EncryptedExtensions, Finished, receive the client's main Finished, send a
  post-handshake CertificateRequest with the fresh context `[0]`, receive
  the empty Certificate and the client's Finished under the client
  application key. `postServerRun_keys`: all four `KeysAgree` clauses on
  real keys at step 8. `postServerRun_peerFinished`: the client Finished
  logged after the main handshake was checked at a state whose client
  application traffic secret is the environment's. Shared lemmas:
  `Tls.HandshakeProgress.Next.unique`, `Tls.HandshakeHistory.unique` (a
  history replays to one progress).

## Verdicts
- **Hourly TLS-H1 (20261118-1441), re-confirmed against the code.** The
  round-22 claim "every fallback handshake-key alert ends reading" is
  false. `ReceiveRecord.handshakeAlert` (TlsEngineSpec.lean ~2408) hands
  any authenticated inner alert to `Deliver` after bumping `c.read`;
  `Deliver.canceled` takes description 90, sets `readCanceled`, emits
  `peerAlert 90` and keeps the read side open, so later records (another
  handshake-key alert, early-key records) are still read. The protocol's
  `AcceptedReceiveRunOk` has no such record: `ReadRunOk` fixes each read
  record's key to `runReadKey`, which is `.early` before EndOfEarlyData.
  RFC 8446 Appendix A.1 is the source of the behavior: "clients may send
  alerts that derive from post-ServerHello messages in the clear or with
  the early data keys. If clients need to send such alerts, they SHOULD
  first rekey to the handshake keys if possible." The engine's client does
  that (`recordTraffic`, kind 21 uses `c.write`) and its server reads them
  (`alertFallback`). Not fixed this round: it needs a decision (below).
  The fixture check the finding asks for needs an accepted-early-data
  server run; none exists yet.
- **Fable's frames rule, as planned, is false for such runs.** "Stop at
  the first record that is neither delivered nor dropped" keeps a
  handshake-key alert (it is delivered) as a frame, and that frame fails
  `ReadRunOk`. The strongest true form for the current protocol relation
  stops the frames at the first record that is not a delivered or dropped
  read under `runReadKey` (so also at the first fallback alert), and covers
  the rest by a separate statement.
- TLS-H2 (shared indexed-event package): not used; the receive half did
  not get far enough to need it.

## Decision needed (for Fable / the coordinator)
How the whole-run receive statement covers RFC 8446 Appendix A.1 alerts:
- (a) Add the A.1 read to the protocol's receive relation: while the
  server reads early data, an alert record may be read under the client
  handshake key, advancing the handshake read sequence and leaving the
  early sequence alone. This is RFC text, so it fits "specs as close to
  RFCs as possible", but it changes `ReadRunOk`/`ReceiveContextBound`,
  which the QUIC lane reads (QUIC does not use TLS records, so its fit
  should not change).
- (b) Keep the protocol as it is: `connectionRunOk` covers the frames up
  to the first fallback alert, and a second theorem gives an explicit
  record and alert trace for the fallback record and every read after it.
- (c) Drop the engine's fallback (the server answers a handshake-key alert
  during accepted early data with bad_record_mac). Simplest, but it breaks
  a client that follows the A.1 SHOULD.

## Changed engine definitions (for the Codex TLS lane)
None in TlsEngineSpec.lean or TlsQuicInterface.lean this round. New proof
side only: the lemmas and example runs above.

## Statements, before and after
No statement changed this round.

## Next, in order
1. Gate f977c5b12f..9f4cbe3ed3 (the tip) once.
2. The decision above; then `r.frames n` with the agreed stopping rule
   (one frame per `ReceiveRecordL` record step: `record` from the step's
   wire and state, `received` = `obsEvents (r.labels m)`, `pending` = the
   next state's `incomingFragment`, `sentRecords`/`sentMessages` from the
   send steps since the previous frame). `Tls.HandshakeHistory.unique` and
   `Tls.MainComplete.first` are ready for it.
3. Run-level `readCrypto`, `recordSeal`, `recordIv`: functions of
   `TrafficKey`. The engine's `Epoch.application` carries a tag, not a
   generation, so `.application n` must be resolved by counting KeyUpdates
   (`Tls.historyKeyUpdates`) to the state that held that secret.
4. `AcceptedReceiveRunOk`, `EarlyTrafficBound`, `connectionRunOk` with
   `(!fromServerOf cfg)`; witnesses `acceptedRun`, `certRun` extended to
   connected, `ticketRun` with early data. `postServerRun` and
   `ticketFinishedRun` are server runs that already reach connected.
5. Byte bounds (check 1), work bounds (check 5), `client_flight_enabled`,
   `handshake_complete`.
6. Decision 1 on every top theorem. Audit result: record sequence numbers
   already fail closed at 2^64 (`ReceiveRecord.exhausted`,
   `Abort.exhausted`, `SendRecord.encrypted`'s premise). The clock does
   not: `Step.tick` adds `elapsed` to `nowMs : Nat` with no limit, and
   `randomCounter` is an unbounded Nat. Decision 1 needs `Step.tick` to
   require `c.nowMs + elapsed < 2 ^ 64` plus a refusal step that leaves the
   state unchanged, and the top theorems to take "the clock and counters
   stay below 2^64" on the run. That edits `Step` (23 `Step.tick` uses
   under engines/, 19 `tick` cases in engines/tls), so it is an
   engine-definition change for the Codex and QUIC lanes; not started.

# TLS spec completion: handoff (round 21, 2026-11-18)

Branch rebuild/tls-complete-history. The full history is in the CRM note
crm/ideas/tls-complete-opus-20261117.md. The brief is Fable's
crm/ideas/lane-briefs-fable-20261118/tls.md, corrected for steps 4 and 5 by
crm/ideas/tls-connectionrun-decision-fable-20261118.md, with the owner's
decisions in crm/ideas/lane-decisions-20261118.md (decision 8 for TLS;
decision 1 for every top theorem). Scripts, logs and commit messages are in
`.fictionet-comp-work/tls-r21-scratch/`:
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
engines/tls changed this round. The Mac is still paused for main candidate
8q, so nothing from rounds 18 to 21 is gated. Gate 3ce2061eb7 through the
tip in one run when the coordinator reopens gates. Main is not merged.

## Done this round
- **da4976f39a, hello events by log index.** `Tls.HandshakeHistory.helloCount`
  (one hello, two after a retry), `hellosBefore`; `LabeledRun.helloStep`,
  `helloStep_eq`, `clientPolicy` (policy at the first hello's time),
  `ages` (between the first and second hello's times), `clientPolicy_eq`,
  `ages_eq`; index bridges `logAt`, `helloAt`, `serverHelloAt`,
  `encryptedExtensionsAt` (each message is first in its step);
  `SentHello.clientBound` (`senderPolicy` is `Tls.ClientPolicy.Bound`);
  `clientHelloEventOk`, `serverHelloEventAt`, `encryptedExtensionsEventAt`.
  `EngineEnvironment` gains `clientPskHash`. `LabeledRun.secondClientHelloOk`
  also returns `headHello (r.trace m) = none`. File TlsEventIndex.lean.
- **a4fffae9e6, `LabeledRun.sentEventsOk`** (TlsSentEventsRun.lean), with
  `KeysAgree` (two fields), as Fable decided.
- **e5f11f01ce, witnesses** (TlsSentEventsExample.lean): `cvRun` (client:
  CH, main and post Finished, post Certificate and CertificateVerify, both
  KeysAgree clauses with real keys), `retryRun` (both ClientHellos),
  `ticketRun` (server PSK: SH, EE, Finished with a real key, NST), `certRun`
  (server: SH, EE, Certificate, CertificateVerify).
- **deb755723b,** the stub `clientPolicy`, `ClientEarlyDataOk_of_offer`,
  `mtiImplementation` and `originsFor` are deleted.
- **518b3cde86, main-handshake client Certificate.** `postCodec` also
  decodes `mainRequest` (empty context). `mainAuthRun` (TlsMainAuthExample.lean):
  the server's flight carries a CertificateRequest, the client answers with
  an empty Certificate and Finished. `mainAuthRun_clientCertificateEventOk`
  and `mainAuthRun_sentEventsOk`.

## Statement changes against the decision
- `KeysAgree.application` reads an own Finished (`⟨fromServerOf cfg,
  .finished v⟩`) instead of any client Finished. The structure's doc says
  "at each own Finished"; Fable's text with `false` also bound a server's
  received client Finished, which no theorem reads. A server sends no
  Finished after MainComplete, so its clause is vacuous
  (`LabeledRun.serverApplication`). This makes KeysAgree easier to meet and
  sentEventsOk no weaker.
- `HandshakeEnvironment` does not tie `clientPskHash` to `knownPskHash`
  (checked), so the `clientPskHash` field was added as Fable wrote it.

## Verdicts
- All four of my scoping findings and Fable's two (direction flag
  `!fromServerOf cfg`; `client.Bound env` unproved) re-confirmed against the
  code before applying. The direction flag applies to `connectionRunOk`,
  not yet written.
- `Tls.HandshakeHistory.mainComplete_iff` already existed; I first wrote a
  duplicate and replaced it.

## Changed engine definitions (for the Codex TLS lane)
- None in TlsEngineSpec.lean or TlsQuicInterface.lean this round.
- Proof side only: `EngineEnvironment.clientPskHash` (new field),
  `engineEnvironment` sets `clientPskHash`; `postCodec`'s decoder also
  decodes `mainRequest`.

## Next, in order
1. Gate (see above) when gates reopen.
2. **The receive half and `connectionRunOk`** (tls.md step 5 with Fable's
   correction): define `r.frames n` from `ReceiveRecordL`, prove
   `AcceptedReceiveRunOk`, `EarlyTrafficBound`, then `connectionRunOk` with
   direction `(!fromServerOf cfg)`; its last conjunct is `sentEventsOk` once
   the frame history is shown to be `(hist (r.trace n)).take` of each
   message's index. KeysAgree gains receive-side fields there.
3. tls.md's order: byte bounds (check 1), work bounds (check 5),
   `client_flight_enabled`, `handshake_complete`, decision 1 on every top
   theorem.

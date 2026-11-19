# TLS spec completion: handoff (round 24, 2026-11-18)

Branch rebuild/tls-complete-history. The full history is in the CRM note
crm/ideas/tls-complete-opus-20261117.md. The brief is Fable's
crm/ideas/lane-briefs-fable-20261118/tls.md, corrected for steps 4 and 5 by
crm/ideas/tls-connectionrun-decision-fable-20261118.md, and for the A.1
alerts and the clock by crm/ideas/tls-a1-alerts-tick-decision-fable-20261118.md
(applied this round). Owner decisions: crm/ideas/lane-decisions-20261118.md.
Scripts, logs and commit messages are in `.fictionet-comp-work/tls-r24-scratch/`:
- `build.sh [module ...]` runs `lake build --wfail` for engines/tls in the
  Lean slice (20 GB cap), after sourcing cand6j-env.sh from the worktree;
- gate with `force-all/mac-gate.sh <commit> engines/tls/verification
  protocols/tls/verification/spec protocols/x509/verification/spec
  protocols/x509/verification protocols/keys/verification/spec
  engines/quic-conn/verification engines/quic-streams/verification
  specs/agreement`.

Local `lake build --wfail` of all of engines/tls/verification is green at
the tip, with no sorry. TlsProtoSpec.lean did not change. Main is not merged.

Gate: this round started one gate of a835d3b09b (round 23's tip, which
includes f977c5b12f). It was still waiting for the Mac lock when the round
ended (log `tls-r24-scratch/gate1.log`,
`force-all/mac-gate-logs/a835d3b09b7d8496ee3d812f96978c6846d99719.log`).
Not retried. None of the round-24 commits is gated.

## Done this round
- **ba80ad5874, handshake decoder completeness.** The planned
  `handshake_complete` is false for `Supported` (it admits codecs that
  reject messages they do not implement; `supported_codec_rejects`: the
  example codec rejects EndOfEarlyData). Strongest true forms:
  `handshake_decode_exact` (any Supported codec: exact or rejected, never
  another message, never a remainder, never incomplete) and
  `handshake_complete` under `CodecAccepts`, with the instance
  `grammarCodec` (Supported, accepts every encodable message) and
  `grammarCodec_complete`.
- **a0a5cdc056, 26abfab135, run-level keys.** TlsRunKeys.lean:
  `LabeledRun.readCrypto` (a `Tls.ReadCrypto`), `LabeledRun.recordSeal`,
  `LabeledRun.recordIv` (in the LabeledRun namespace, since the state-level
  `recordSeal`/`recordIv` exist). `.application n` is resolved by counting
  the direction's KeyUpdates (`trafficName`, `peerUpdates`, `ownUpdates`).
  For each name the first state at or before `n` holding it defines the
  function (`readHolder`, `writeHolder`), through the key's own suite
  (`trafficSuite`, the PSK's for the early key). Lemmas: `*_spec`,
  `*_isSome`, `readHolder_eq`, `readCrypto_holder`, `recordSeal_holder`.
  Witness `accepted_readCrypto` on `acceptedRun`.
- **f7391d9f50, the RecordKeyOk check before the engine edit.**
  `EarlyDataExample.handshake_alert_not_ok` (false under the handshake key)
  and `early_alert_ok` (true under the early key). Confirmed.
- **a0f56979f2, every engine-definition change of the decision** (below).
- **a06a1748d0, clock theorems** (TlsClock.lean): `Step.clock`,
  `Step.tick_iff`, `Step.clock_lt`, `reachable_clock`, `Run.clock`,
  `Run.clock_eq`, `EventStep.clock`, `Walk.clock`, `Config.fits_of_zero`,
  the four config instances, the 584-million-year horizon, and
  `connected_tick_limit` on `ticketFinishedRun` (tick to clockLimit - 1
  taken; then 1 refused, 0 taken).
- **2925dd19e4, receive guards** (TlsReceiveOpened.lean):
  `ReceiveRecord.opened`; `ReceiveRecord.early_bad_mac`, proved without
  the planned `server` and `earlyEnded = false` premises (stronger).
- **c920fb5e14, `Quiet` moved from rebuild/quic-complete unchanged** into
  TlsQuicInterface.lean and TlsQuicServiceExample.lean (with
  `handshakeService_not_quiet_zero`, `handshakeService_quiet_one`).

## Changed engine definitions (for the Codex TLS lane and the QUIC lane), a0f56979f2
- Deleted `alertFallback`, `ReceiveRecord.handshakeAlert`,
  `ReceiveRecord.badHandshakeAlert` and the `ReceiveRecordL` twins.
- `ReceiveRecord.badMac`, `ReceiveRecordL.badMac`: no `alertFallback`
  premise.
- `recordTraffic`: `if kind = 21 ∧ ¬ (cfg.side = .client ∧ c.earlyAccepted = true) then c.write else writeTraffic cfg c`.
- `bumpWrite`: condition `(kind ≠ 21 ∨ (cfg.side = .client ∧ c.earlyAccepted = true)) ∧ cfg.side = .client ∧ ...`.
  New lemma `recordTraffic_bumpWrite`.
- New `clockLimit := 2 ^ 64`, `Config.Fits`, `Input.elapsed`.
- `Step.tick`, `StepL.tick`: new first premise `c.nowMs + elapsed < clockLimit`.
- `FreshState`: new conjunct `now < clockLimit` (the QUIC lane gives
  `fresh` in QuicTlsFitReceive.lean its new component).
- Progress theorems take the clock hypothesis: `reachable_takes_arrival`,
  `reachable_no_deadlock` (`clock : ∀ elapsed, input = .tick elapsed → ...`),
  `reachable_drain_then_tick` (`clock : e.connection.nowMs + elapsedMs < clockLimit`).
- `QuicTlsService.Quiet` now lives in TlsQuicInterface.lean (c920fb5e14).

## Statements, before and after
- `handshake_complete` (planned: every encodable message decodes to itself
  under any Supported codec): false; replaced by `handshake_decode_exact`
  and `handshake_complete` under `CodecAccepts` (RFC 8446 section 4).
- `ReceiveRecord.early_bad_mac`: planned with `server` and
  `earlyEnded = false`; proved without them (stronger).
- `reachable_no_deadlock`, `reachable_drain_then_tick`: gain the clock
  hypothesis (decision 1); conclusions unchanged.

## Next, in order
1. Gate the tip once (the a835d3b09b gate may have finished; read its log).
2. `reachable_early_read`: at a reachable server state with
   `earlyAccepted = true` and `earlyEnded = false`, `earlyRead.isSome`.
   Needs an invariant: EarlyParameters gives the selected PSK index 0 and
   early_data in the hello, so `installEarly` installed the key at CH1; only
   HRR, a declining EE, EndOfEarlyData, the client Finished and erase clear
   it, and the first two also clear `earlyAccepted`, the third sets
   `earlyEnded`, and the client Finished needs EndOfEarlyData first when
   early data was accepted.
3. The run-key stability: every state holding a key name holds the same
   secret, `trafficSuite` and hash. Plan: a one-step lemma over `StepL`
   (names held after a step were held before with the same material, or
   have a higher rank: plaintext < early < handshake < application g), plus
   "failed states hold nothing". For early reads also prove the engine's
   `c.suite = c.earlySuite` while reading accepted early data
   (EarlyParameters `p.suite = c.suite`), or change `ReceiveRecord.encrypted`
   to open with `trafficSuite c (readTraffic cfg c)` (engine change).
4. `keyedCrypto`, `earlyRun` (seven steps), the refusal on it
   (`early_bad_mac`), `earlyClientRun`, as Fable's decision lists.
5. `r.frames n`, `AcceptedReceiveRunOk`, `EarlyTrafficBound`,
   `connectionRunOk` with `(!fromServerOf cfg)`.
6. The full `handshakeService_quiet : Quiet p ↔ p ∈ [1, 4, 5, 6, 7, 11]`.
   Needs `requests = []`, `response = none`, unchanged handshake secrets
   and empty application secrets for clientState2..5 (via
   `commit_requests`, `commit_response`), then a case per position
   (0, 2, 3, 8, 9, 10 fail on an unreported secret; 4 to 7 and 11 hold).
   Then `quiet_reachable`.
7. Byte bounds (check 1), work bounds (check 5), `client_flight_enabled`.
   Not started. A concern, not yet checked by a counterexample:
   `client_flight_enabled` as written in tls.md may be false when the
   handshake write key's record room is spent (`Supported` allows
   `recordLimit = 2`, and a client may have sent a large Certificate under
   that key in an earlier step); the true form would then need a record-room premise or an
   `Inv` bound on the handshake write sequence, and `outgoing = []` in
   place of the output-room premise (the send can hold its records).

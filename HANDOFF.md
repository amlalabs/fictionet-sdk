# QUIC complete: handoff (round 6, 2026-11-18)

Branch `rebuild/quic-complete`, worktree `.fictionet-comp-work/quic-complete`. Nothing pushed. Full notes: `crm/ideas/quic-complete-opus-20261118.md` (Round 6 section). Scripts, logs, commit messages: `.fictionet-comp-work/quic-r6-scratch/` (`lean.sh`, `gate.sh`, `sgate.sh`).

## Done this round

- `489776c3e0` merge of main `3b1fbe3413`.
- `5bfc92aaf8` S1 finished: `room_or_eliciting`, `ack_send_ignores_table`, witnesses (`QuicConnTrackedWitness.lean`).
- `be14085e42` merge of TLS `0c9076543a` (shared items S2, S12, S11).
- `0a7c9732a5` QUIC fit of TLS S2, S12, S11 (all three done): `example_send_ok`, `service_ticket_ok`, `ReceiveLevelOk svc run` (walk form), `service_receive_level`, walk services `refusalService`, `hello_receive_level` on `plainService`.
- `3ab1167bc0` S9 (alert substitution) and S10 (`write_level`, `handshake_write_after_application`).
- `7f38c84f99` S11 (streams `room` offset reserve, `ceiling_refuses`, `room_admits_step`, witnesses) and the connection half of S6/S4 (`BoundaryContract.issueFresh`, `issued_once`).

## Gate status

Gates passed for commits up to `3ab1167bc0` (records `verify-runs/1795013225078841079.json`, `1795013873840351525.json`, `1795014072498829662.json`). `7f38c84f99` is NOT yet verified. Its gate (`quic-r6-scratch/g4.log`, record `verify-runs/1795015709874357211.json`) failed only because another lane was rebuilding the shared Aeneas backend, so Mathlib oleans were missing. Rerun the gate once that backend is idle, and fix forward if `QuicStreamsStorage.lean`, `QuicStreamsCapacity.lean` or the `BoundaryContract` change fails.

## Next, in order

1. Check `g4.log`; fix `7f38c84f99` if needed.
2. S6/S4 endpoint half (Fable's decision file): `Crypto.idSpace`, `idsDistinct`, `tokensDistinct`; delete `State.issued` and `record`; `Fresh`, `retry`, `issueId`, `issuePreferred`, restart use `s.next < crypto.idSpace`; `RetryState.index`; `draw_advances`, `fresh_never_repeats` (needs a run invariant: every drawn index is below `next`, each retry index used once), `exhausted_no_issue`, `restart_fresh`; witnesses 1 to 5.
3. S7, then S3 (1A, 1B, `lossyRun`, `silentRun`, `handshakeRun`). For `handshakeRun`, TLS's client walk stops after the handshake secrets; it must be extended to the client Finished (ask the coordinator).
4. Review findings S2, S5 (with Fable's padded client Initial ACK note), S8, S13.
5. Round 2 items 7 to 10.

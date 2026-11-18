# QUIC complete: handoff (round 7, 2026-11-18)

Branch `rebuild/quic-complete`, worktree `.fictionet-comp-work/quic-complete`. Nothing pushed. Full notes: `crm/ideas/quic-complete-opus-20261118.md` (Round 7 section). Scripts, logs, commit messages: `.fictionet-comp-work/quic-r7-scratch/` (`lean.sh`, `gate.sh`, `sgate.sh`, `eplean.sh`, `errs.sh`). The order of work is Fable's brief `crm/ideas/lane-briefs-fable-20261118/quic.md`, with the owner's decisions in `crm/ideas/lane-decisions-20261118.md` (decision 10: row capacity tied to advertised credit, close effect with its source; decision 1 for the top theorems).

## Done this round

- `aa317b9712` merge of main `5d3e2f1069` (clean).
- `e3e4825842` S6/S4 endpoint half (Fable's round-5 decision), built with `lake build --wfail` (quic-endpoint and quic-conn):
  - Spec: `Crypto.idSpace`, `idsDistinct`, `tokensDistinct`; `State.issued` and `record` deleted; `RetryState.index`; `Fresh`, `Operation.retry`, `issueId`, `preferred` use `s.next < crypto.idSpace`; `initialState`/`Reachable.start` lose `issued`.
  - `QuicEndpointIssue.lean`: `draw_advances`, `fresh_never_repeats`, `issued_differ`, `issue_fresh_discharge` (discharges the connection's `BoundaryContract.issueFresh`), `exhausted_no_issue`, `exhausted_no_preferred`, `restart_fresh`.
  - `QuicEndpointIssueWitness.lean`: witness 1 `source` (every `Crypto` field), `constant_source_fails`, witness 5 `exhausted`.
  - quic-conn header rows 9000 5.1 and 10.3.2 cite `issue_fresh_discharge`.

## Gate status: blocked by infrastructure

No gate has passed this round. `7f38c84f99` and the S6 commit are built by `lake build --wfail` only.
- With the shared library (`AENEAS_LEAN=.../deepfix/gate-aeneas/backends/lean`): the gate's aggregate workspace is created from scratch, runs mathlib's post-update hook, and `cache get` fails with "Permission denied" on the now read-only shared mathlib (`lake-workspaces/bfd7d729774abd8f/startup.log`, record `verify-runs/1795018594048560505.json`).
- With the private checkout from `cand6j-env.sh`: `xtask/Lake.lean:334` refuses: "expected the pinned Aeneas Lean library at .../aeneas-private/.fictionet-comp-work__quic-complete/gate-aeneas/backends/lean", because the packages' `lake-manifest.json` files pin `aeneas` at the shared path (records `verify-runs/1795019835709214213.json`, `1795021301938168719.json`).
- After the coordinator's manifest fix (re-sourced env, `MATHLIB_NO_CACHE_ON_UPDATE=1`): three runs (records `1795021389777334651`, `1795022831841633638`, `1795023086980858342`) end "Lake did not complete its protocol". Each time the gate's own Lake scope (xtask `scoped(lake, "16G")`, `xtask/src/main.rs:2371`) is OOM-killed at 16G peak (journal: `run-p3758587` 09:26 after 23 min, `run-p4001793` 09:31 after 4 min, one more after 09:33), mostly single-threaded and while `startup.log` still reads "mathlib: running post-update hooks". The workspace load itself seems to exhaust memory; the cause is not in this lane's code (quic-conn and quic-endpoint build with `lake build --wfail` in about the same tree).
- After the 09:40 Mathlib refresh: one run stopped with no record when the user systemd manager restarted (g11); the next (record `1795025846431073330`) was OOM-killed again in the xtask 16G Lake scope (`run-p360290`, 10:27, 16G peak after 10 min), with `startup.log` empty this time. Stopped here as the coordinator asked; waiting for the xtask cap change.
Rerun `quic-r7-scratch/gate.sh <log> engines/quic-conn/verification engines/quic-endpoint/verification engines/quic-streams/verification engine-quic-shape` once the coordinator fixes this.

## Liveness brief (`crm/ideas/quic-liveness-brief-fable-20261118.md`): claims re-confirmed at `179e092c03`

1. Confirmed: `reserve_strict` (`QuicConnEngineSpec.lean:3183`) and `Step.exhaust` still bound each space's numbers.
2. Confirmed: `TimeFair` (`:3677`) asks for a `.clock` past every deadline while the connection is not closed.
3. Confirmed: `Step.lost` and `Step.probe` (`:2953`, `:2963`) have no timer or threshold premise.
4. Confirmed: `Step.recovery` (`:2934`) constrains only `window` and `flight`; `deadline` is free (Q2-4).
5. Confirmed for quic-conn (the coordinator agrees). Also: `QuicStreamsEngineSpec.lean` has its own `EngineDuties` (the streams duties, a separate definition; brief task 6).
6. Confirmed: `now` is set only by the three `.clock` steps (`:2574`, `:2577`, `:2580`) and by `initial` (`now := 0`).
7. Confirmed: `ackOwed` is set by `discard` (`:1407`), `recordReceive` (`:1779`), `recordSend` (`:1865`) and `initial` (`:2034`).
8. Confirmed: `SendPermit` has no burst term; `RecoveryContract.paced` (`:5211`) is a run property.
9. Confirmed: `RttSpec` `Reference.lean` has `Quic.acknowledgedCount` (`:461`), `Quic.expire` (`:487`), `Quic.arm` (`:508`); `QuicRttTimers.pto_spec` exists (`core/verification/QuicRttTimers.lean:36`).
10. Confirmed: `Step.close`'s `lasting : 3 * s.pto ≤ period` (`:2582`) is a lower bound only.
11. Not checked (HTTP/3 and end-to-end branches).

## Not done (S6/S4)

- Witness 2 (two `.issueId` on a reachable binding): needs a concrete `ConnectionPort` and a client run through `receive`/`processed` (for `authenticated`) and `peerParameters`. Not built.
- Witnesses 3 and 4 at the connection (issue, retire, issue; the failure reissue): need a connection run that reaches `parameters = some p`. Not built.
- `IssueRun` lists one ID per issuing step; a lemma that a step issues at most one ID is not proved (no operation queues two issuing notices).

## Next (brief order, minus liveness)

The coordinator holds S3 and all recovery liveness (TimeFair, TlsFair, ConfirmationFair, CryptoDuty, QuicRecoveryLiveness.lean) until Fable's new design arrives. Do not start it.
1. Gate once infrastructure works.
2. S6/S4 witnesses 2 to 4.
3. Statement-level must-fixes from the reviews (re-confirm first): the second Astra review Q2-1 to Q2-15 in `reviews-62b/findings/rebuild-quic-complete.md` (not yet re-confirmed; no verdicts yet), S2, S5, S8, S13.
4. Memory items: brief items A (forgetting), B (stream rows, decision 10), S7 (endpoint, includes the notice queue admission bound the second review raises).
5. Brief items E, F (close source per decision 10), G.

## Review verdicts this round

- S4: confirmed; fixed at the endpoint (`fresh_never_repeats`, `issue_fresh_discharge`); connection-side witnesses 3 and 4 open.
- S6: confirmed; the contract is inhabited (`IssueWitness.source`) and has a failing instance (`constant_source_fails`).
- Q2-1 to Q2-15: not yet re-confirmed.

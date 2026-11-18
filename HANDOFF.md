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
Rerun `quic-r7-scratch/gate.sh <log> engines/quic-conn/verification engines/quic-endpoint/verification engines/quic-streams/verification engine-quic-shape` once the coordinator fixes this.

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

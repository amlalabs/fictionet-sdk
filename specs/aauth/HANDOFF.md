# AAuth Lean specification handoff

The package pins Hardt AAuth Protocol -11 and R3 -00. It models three-party Person Server authorization with per-call approval for execution, including both a 401 retry and a 202 held invocation. The [clause map](CLAUSES.md) links normative text to Lean definitions or interface requirements. The [ambiguity report](AMBIGUITIES.md) gives all twelve draft questions, their competing readings and the named separating theorems.

## Build and scope

Run `lake build --wfail` from this directory with the checked-in Lean toolchain. The SDK gate selects the package as `specs/aauth` from the repository root. The package has no Rust crate, Aeneas translation, or runtime benchmark, and does not import the shared Aeneas library. Cargo unit tests, clippy, rustfmt and Aeneas translation do not apply to these sources.

The protocol sees parsed JSON, JOSE, HTTP signatures, bytes and scopes through `Formats`. `Interface` supplies authentication, physical body binding, document validation and retrieval, comparison of actual R3 parameters, approval policy, signing and operation execution. Real parser correctness, algorithm behavior, signature security, canonicalization, hash properties, HTTPS and authenticated presentation of consent are adapter obligations. A fetch in the finite witness traverses the resource's signed, PS-only fetch path. The PS state retains the verified challenge, original expiry, operation, approver decision and agent binding for pending issuance without retaining whole input JWTs or variable-size operation sets.

The chosen profile pins the PS and agent provider, uses a fixed R3 class definition, rejects oversize inputs and fails closed when a table is full. Its authenticated resource subject records use issuer and `sub`. An explicit R3 operation request must match the configured class. Vocabulary interpretation and composing documents across definitions are separate. Result retention is configurable for 401 and covers the auth-token lifetime in the default 202 branch. A selectable refusal policy consumes a grant in the same way while changing the repeat response. Token expiry is strict, and received revocations use the authenticated issuer, claimed expiry and configurable retention skew.

The modeled execution path leaves response-release approval (R3 §10.4), authorization refresh automation, browser interaction, contextual account policy, PS-originated revocation sending and cascades, and mission rules beyond digest copying at the scope boundary. A resource-token revocation the PS receives blocks fresh redemption and returns a distinct terminal error on the affected poll. The clause map records the relevant conditions and adaptations. The scheduling model uses finite input lists and monotone timestamps. A live timer step and local agent cancellation are always enabled. Network, person and operation progress depend on their external inputs.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `list_fits_exact` | The bounded list inspection accepts precisely lists within the configured length. |
| `jwt_check_exact` | The common JWT checker succeeds exactly for the selected type, metadata name, algorithm, authenticated envelope and issuer, with strict expiry and the applicable lifetime cap. |
| `challenge_copies_presented_context` | Resource challenges copy the presented PS, subject, mission digest, tenant and token identifier, and use the signing key's thumbprint. |
| `grant_expiry_never_outlives_either`, `saturated_expiry_respects_duration` | Issued grant expiry is at most either input expiry. Saturating machine time arithmetic is bounded by the mathematical issuance time plus duration. |
| `complete_refines_approved_execution` | Execution from a pending proposal requires the stored reference, identity, key, account, expiry, scope and operation binding, plus parameter equality for 401. The parent must be unrevoked, the proposal live and the grant unused. |
| `execution_is_atomic`, `execution_marks_grant_spent` | A fresh execution returns the result and completes its row in the same step. A selected stored proposal creates a consumed record discoverable by its issuer-scoped token ID. |
| `completed_job_cannot_execute`, `spent_grant_cannot_execute`, `live_grant_record_survives_tick` | A completed row cannot execute again, an ID already recorded as used cannot execute a live waiting row, and ticking preserves completed records for grants that remain live within the parent expiry. |
| `revoked_ref_rejected` | A recorded, unexpired matching revocation causes the credential rejection. |
| `resource_delivery_agrees`, `person_delivery_agrees` | Every routed request with an admitted clock value produces a reply of the corresponding role's input type, including logical errors. |
| `server_slot_bound`, `finite_run_memory_bound` | Five role tables together hold at most five times the configured row cap for any finite run. The bound counts retained parsed handles and rows. Adapter storage is outside it. |
| `tick_enabled`, `tick_can_advance`, `scheduling_never_rewinds`, `expired_approval_leaves_queue` | Scheduled time never regresses. From every server state a tick is enabled, a later admitted tick can advance time, and an expired PS approval leaves the queue. |
| `find_work_refines_table`, `work_bound`, `charged_step_bound` | The measured table scan agrees with the actual lookup and inspects at most the configured number of rows. The structural budget annotation for a scheduled step is bounded by the row cap, operation cap, component cap and number of parsed list entries. Adapter computation is outside that budget. |

## Finite witnesses

- `held_call_executes` and `retried_call_executes` derive a class grant from the person token, issue and fetch the per-call proposal, approve it at the PS, then complete the invocation and return its result to the agent.
- `person_call_challenges_then_holds` obtains class authorization after a person-token call and holds the invocation once the agent presents the class token.
- `held_grant_replay_returns_result` and `retried_grant_replay_returns_result` return the cached result on repeat, through the default response policy.
- `expired_person_token`, `wrong_token_audience` and `wrong_token_key` reject each credential at the agent's first check. `replayed_grant_is_gone` verifies the strict replay-refusal profile.
- `resource_rejects_revoked_grant` handles a signed revocation and refuses the grant at the resource. `retry_rejects_different_parameters` refuses a 401 retry whose actual parameters have changed.
- `expired_pending_url_retires` returns the terminal timeout on the first late 202 poll and gone on the next poll.

The synthetic test adapter binds snapshot fields using ordinary equality. Its proofs make no cryptographic claim. See [Ambiguities.lean](AAuth/Ambiguities.lean) for the other concrete distinguishing proofs, including the 40-character R3 sample digest, and the generic conditional theorem that distinguishes digest equality from exact document identity.

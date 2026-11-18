# AAuth Lean specification handoff

The package pins Hardt AAuth Protocol -11 and R3 -00. It models three-party Person Server authorization with per-call approval for execution, including both a 401 retry and a 202 held invocation. The [clause map](CLAUSES.md) links normative text to Lean definitions or interface requirements. The [ambiguity report](AMBIGUITIES.md) gives all twelve draft questions, their competing readings and the named separating theorems.

## Build and scope

Source `../cand6j-env.sh` from the worktree root before each build and gate run. Build with `lake build --wfail` from this directory under the lane's Lean memory limit. Run `cargo xtask verify specs/aauth` from the worktree root with `CARGO_TARGET_DIR` set to the lane's `spec-aauth-target`. The package is Lean-only. The Cargo crate checks, Aeneas translation and runtime benchmark are inapplicable. The default Lake library builds the example module independently of the proof imports.

The protocol sees parsed JSON, JOSE, HTTP signatures, bytes and scopes through `Formats`. `Interface` supplies authentication, physical body binding, document validation and retrieval, comparison of actual R3 parameters, approval policy, signing and operation execution. Real parser correctness, algorithm behavior, signature security, canonicalization, hash properties, HTTPS and authenticated presentation of consent are adapter obligations. A fetch in the finite witness traverses the resource's signed, PS-only fetch path. The PS state retains the verified challenge, original expiry, operation, approver decision and agent binding for pending issuance without retaining whole input JWTs or variable-size operation sets.

The chosen profile pins the PS and agent provider, uses a fixed R3 class definition, rejects oversize inputs and fails closed when a table is full. Its authenticated resource subject records use issuer and `sub`. An explicit R3 operation request must match the configured class. Vocabulary interpretation and composing documents across definitions are separate. The resource chooses 401 or 202 for each invocation under Protocol §6.5.1 and R3 §10.2. Result retention is configurable for 401 and covers the auth-token lifetime in the default 202 branch. A selectable refusal policy consumes a grant in the same way while changing the repeat response. Token expiry is strict, and received revocations use the authenticated issuer, claimed expiry and configurable retention skew.

The modeled execution path leaves response-release approval (R3 §10.4), authorization refresh automation, browser interaction, contextual account policy, PS-originated revocation sending and cascades, and mission rules beyond digest copying at the scope boundary. A resource-token revocation the PS receives blocks fresh redemption and returns a distinct terminal error on the affected poll. A revocation from the agent provider blocks the agent credential on issuance and polling. The clause map records the relevant conditions and adaptations. The scheduling model uses finite input lists and monotone timestamps. A live timer step and local agent cancellation are always enabled. Network, person and operation progress depend on their external inputs.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `list_fits_exact` | The bounded list inspection accepts precisely lists within the configured length. |
| `jwt_check_exact` | The common JWT checker succeeds exactly for the selected type, metadata name, algorithm, authenticated envelope and issuer, with strict expiry and the applicable lifetime cap. |
| `challenge_copies_presented_context` | Resource challenges copy the presented PS, subject, mission digest, tenant and token identifier, and use the signing key's thumbprint. |
| `grant_expiry_never_outlives_either`, `saturated_expiry_respects_duration` | Issued grant expiry is at most either input expiry. Saturating machine time arithmetic is bounded by the mathematical issuance time plus duration. |
| `issue_auth_refines_claims` | An issued token binds the approved identity, agent key, resource audience, requested scope and account. Its claims expire within one hour and no later than either input expiry. The emitted audit derives from the challenge and the authenticated agent. |
| `poll_approval_refines_issuance`, `person_poll_issuance_refines` | Successful deferred issuance requires a stored approval for the same agent, a live unrevoked challenge, and the singleton grant of the approved operation. The issuance removes the pending row. |
| `authorized_claims_are_presented`, `approval_binds_completed_call` | Resource validation returns the claims in the authenticated presentation. When the same typed token is issued on an approved PS poll and accepted for completion, the invocation matches the approval's R3 reference and operation. For 401 the actual parameters pass the comparison against the stored proposal. |
| `complete_refines_approved_execution` | Execution from a pending proposal requires the stored reference, identity, key, account, expiry, scope and operation binding. For 401, it checks the actual parameters against the approved proposal. The parent must be unrevoked, the proposal live and the grant unused. |
| `held_poll_execution_refines` | A fresh result through the public 202 poll entry point requires an authenticated auth token and a live stored proposal selected by the pending location. The value comes from the held call and the post-state marks the grant used. |
| `retried_call_execution_refines` | With a verified per-call token, a fresh result at the public 401 retry entry point requires a live matching proposal. The value comes from the actual call, with parameters checked against that proposal. The post-state marks the grant used. |
| `execution_is_atomic`, `execution_marks_grant_spent` | A fresh execution returns the result and completes its row in the same step. A selected stored proposal creates a consumed record discoverable by its issuer-scoped token ID. |
| `completed_job_cannot_execute`, `spent_grant_cannot_execute`, `live_grant_record_survives_tick` | A completed row cannot execute again, an ID already recorded as used cannot execute a live waiting row, and ticking preserves completed records for grants that remain live within the parent expiry. |
| `revoked_ref_rejected` | A recorded, unexpired matching revocation causes the credential rejection. |
| `resource_delivery_agrees`, `person_delivery_agrees` | Every routed request with an admitted clock value produces a reply of the corresponding role's input type, including logical errors. |
| `server_slot_bound`, `finite_run_memory_bound` | Five role tables together hold at most five times the configured row cap for any finite run. The bound counts retained parsed handles and rows. Adapter storage is outside it. |
| `tick_enabled`, `tick_can_advance`, `scheduling_never_rewinds`, `expired_approval_leaves_queue`, `expired_waiting_job_leaves_queue` | Scheduled time never regresses. From every server state a tick is enabled and a later admitted tick can advance time. An expired PS approval leaves the queue, and an unresolved held resource call leaves its queue once its parent token expires. |
| `find_work_refines_table`, `work_bound`, `charged_step_bound` | The measured table scan agrees with the actual lookup and inspects at most the configured number of rows. The structural budget annotation for a scheduled step is bounded by the row cap, operation cap, component cap and number of parsed list entries. Adapter computation is outside that budget. |
| `fit_visits_bound`, `all_work_refines`, `contains_work_refines` | Bounded list admission visits at most the cap plus one nodes. Metered membership and nested `all` scans agree with the list predicates and bound the visited nodes. |
| `coverage_work_bound`, `narrowing_work_bound` | The metered HTTP covered-component and R3 operation-set checks agree with the actual predicates. Given admitted lists, they inspect at most `(components + 6) * (components + 1)` and `operations * (operations + 1)` nodes respectively. |
| `filter_work_refines`, `tick_visits_bounded` | A metered expiry filter produces the same rows as the transition's filter and visits one node per stored row. A scheduled tick visits at most `4 * entries` rows across all its expiry filters. |

## Finite witnesses

- `held_call_executes` and `retried_call_executes` derive a class grant from the person token, issue and fetch the per-call proposal, approve it at the PS, then complete the invocation and return its result to the agent.
- `person_call_challenges_then_holds` obtains class authorization after a person-token call and holds the invocation once the agent presents the class token.
- `held_grant_replay_returns_result` and `retried_grant_replay_returns_result` return the cached result on repeat, through the default response policy.
- `expired_person_token`, `wrong_token_audience` and `wrong_token_key` reject each credential at the agent's first check. `replayed_grant_is_gone` verifies the strict replay-refusal profile.
- `resource_rejects_grant_at_expiry`, `resource_rejects_grant_for_other_audience`, and `resource_rejects_wrong_grant_proof_key` each reject at the resource's completion endpoint.
- `resource_rejects_revoked_grant` handles a signed revocation and refuses the grant at the resource. `person_server_rejects_revoked_agent` refuses an issuance request after an authenticated agent-provider revocation. `retry_rejects_different_parameters` refuses a 401 retry whose actual parameters have changed.
- `retry_checks_the_approved_proposal` completes a 401 approval with a digest-valued proposal, accepts the original input and rejects a retry that the fixture's inline equality would accept.
- `expired_pending_url_retires` returns the terminal timeout on the first late 202 poll and gone on the next poll.
- `expired_challenge_gets_token_endpoint_error` distinguishes a resource challenge that expired at initial presentation or during consent from a malformed challenge.

The synthetic test adapter binds snapshot fields using ordinary equality. Its proofs make no cryptographic claim. See [Ambiguities.lean](AAuth/Ambiguities.lean) for the other concrete distinguishing proofs, including the 40-character R3 sample digest, and the generic conditional theorem that distinguishes digest equality from exact document identity.

## Remaining verification boundaries

1. The refinement theorems cover the JWT checker, issued auth-token claims, approved PS polls, and both public per-call completion entry points. The completion bridge ties a directly identified issued token to its approved call. A whole-exchange origin theorem requires a contract for the JWT and signed-fetch adapters over finite traces. No conclusion about token provenance or document-byte identity follows from issuer and hash equality alone.
2. The work proofs meter the list primitives and all scheduled tick scans. `charged_step_bound` bounds the scheduler's budget annotation. A theorem summing the scans taken by each request transition is open, as are byte and callback costs. The memory proof likewise counts table rows and abstract retained handles.
3. Parsed-value adapters must establish valid envelope and request bindings, authenticated consent, correctly matched signed fetch responses, and fresh unguessable pending URLs. The abstract stamp does not enforce historic pending URL non-reuse or issuer-wide `jti` allocation.

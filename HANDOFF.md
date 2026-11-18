# DNS engine lane: handoff

Branch `rebuild/engine-dns`, worktree `.fictionet-comp-work/engine-dns`.
Target dir `.fictionet-comp-work/engine-dns-target`. Helper scripts there
(each `cd`s into the worktree before sourcing `cand6j-env.sh`, so
`AENEAS_LEAN` is this worktree's private Aeneas Lean copy, and refuses to
run otherwise): `cargo.sh` (cargo, 12G cap), `aeneas.sh` (`cargo xtask
aeneas`; pass `engine-dns`, or `--check engine-dns`), `lake.sh` (full
`lake build --wfail`), `goals.sh <module>` (one module; errors go to
`goals.log`), `layers.sh` (the layers package), `trace.sh <module>` (one
module of `specs/tracecheck`), `gate.sh` (`cargo xtask verify
engines/dns/verification`). Clippy: run with `--no-deps`. Do not use
`lake-iso.sh` or `goals-iso.sh`: they recreate stale manifests.

The task list is `crm/ideas/lane-briefs-fable-20261118/dns.md` (Fable,
2026-11-18), in its order, with the round-3 header rules of
`crm/ideas/rust-engines-review-fable-20261118.md`.

Input count against the spec's 15 (end of round 10): 10 with two-sided step
theorems (`Lookup`, `PartialRead`, `Established`, `Closed`,
`ConnectFailed`, `AbortConnection`, `ServerIdlePolicy`, `Entropy`, `Drain`,
`Tick`). `Tick` is the first that sends. Missing (no Rust, no theorem):
`message`, `malformed`, `answer`, `replaceZones`, `reduceUdp`.

## Done

Rounds 1-9: see git log (nine inputs, stable slots, Rel, finish/expire/
advance, `Ports.lean` counting argument, UDP and TCP routes, `record`,
`touch`, `send`, `service_udp_spec`, `service_tcp_spec`, `service_one_spec`,
`service_spec`, `advance_service_spec`; Astra DNS-1..3 fixed in round 5).

Round 10 (merged main `64c137f81d`, no conflict):

- `c252878066`, Fable round-9 finding 1 (SenderRules weakened to `z < 4`,
  AD/CD rules unused):
  - Protocol spec: `ServerResponseRules authentic q r := ResponseTo q r ∧
    AdResponseRule authentic r` (RFC 4035 3.1.6, 3.2.3);
    `authentic_none_of_policy` (validates nothing and no configured policy
    means nothing is authentic, so the `fun _ => True` reading is ruled
    out for such a server); `adResponseRule_none_iff` and its decidable
    instance; a decided example.
  - Engine: `OutputResponseWritable` also carries `m.header.z = 0`, so every
    queued and emitted response has Z, AD and CD clear
    (`queued_response_writes`, `emitted_response_writes`,
    `reachable_response_allowed`). `responseMessage_z`, `queryMessage_z`
    (both `rfl`), `adResponseRule_of_z`, `responseWire_serverRules` and
    `reachable_response_serverRules` (the packetized message on the wire
    meets `ServerResponseRules` for every `authentic`), `reachable_query_z`.
  - Client: `classify_adCdDisregarded`, the engine's
    `AdCdDisregarded false` for `classify` (RFC 4035 4.6).
  - Trace check, new file only: `specs/tracecheck/DnsTrace/AdRule.lean`,
    `UdpAnswerConformsNonValidating` (authentic := fun _ => False, for the
    BIND captures, `dnssec-validation no`), `bind16_reply_breaks_ad_rule`,
    `bind01_reply_nonValidating`, `adRuleFailures`. OBSERVED.md points to
    it. Not done: a constructor in `Diagnose.lean`'s `Clause` (that file
    and `Relation.lean` belong to the trace-check lane; the report function
    lives in `AdRule.lean`). The public resolvers validate, and what they
    find authentic needs signature validation, which the spec does not
    model, so they are not checked against the AD rule.
- `c252878066` + `91910e2e56`, step 1 item 7: `ConnectionKeys.lean`
  (spec only): `reachable_keysNodup`, `idleDue_close`, `closeIdleList`
  and its keep/close unfoldings, `loseConnection_quiet`,
  `retainedCredits_closeOne`. `CloseIdle.lean`: `close_if_idle_spec`
  (result = `idleDue`; true gives `closeOne`, false leaves the state),
  `close_idle_loop_spec`, `close_idle_spec`.
- `5cb615f186`, step 1 item 8: `Input::Tick { elapsed_ms }` in Rust,
  refusing with no effect a tick that would carry the clock to
  `CLOCK_LIMIT` (2^62 ms, about 146 million years). `Step.lean`:
  `tick_step` (only `Rel`, reachability, clock bound), `tick_refused`
  (the other side: `Dns.step st (.Tick e) = ok (none, st)` past the
  limit), and `step_refines` (moved from `Refines.lean`) with the Tick case
  and the run hypothesis `ClockFits` (the decision-1 machine limit, true
  for every input but an overflowing tick). Tests drive Tick through
  `Dns::step`; one checks the refusal. The translation has no axioms.

## Verdicts

Fable round-9 check: 1 fixed (`c252878066`, above). 2 fixed
(`tick_refused` + `ClockFits`, `5cb615f186`). 3 open: the run from
`Dns.new` that sends is item 9 below.

Fable round-8 check: 1, 2 fixed in round 9; 3 (no `tick` case, no sending
run) half closed: `step_refines` has the tick case; the run is item 9.

Fable round-7 check: 1 (engine runs never send) closed in principle by
`tick_step`, witnessed by item 9; 2 headline reworded, fields become views
with steps 4-5; 3, 4 (witness and demo runs do not send) open, item 9; 5
fixed in round 8; 6, 7 layers owner.

Astra (`reviews-62b/findings/rebuild-engine-dns.md`): DNS-1, DNS-2, DNS-3
confirmed and fixed in round 5 (rechecked by Fable's brief, correction 8).
DNS-D1 confirmed in part, open, protocol spec (RFC 5452 9.2 MUSTs,
decision-11 correction). DNS-D2 confirmed, open, layers owner (per-query
binding). DNS-D3 confirmed, fixed in `5cb615f186`: `Input::Tick` checks the
clock and refuses fail-closed, with a two-sided refusal theorem; the
constructor-to-query witness is item 9. No new Astra findings this round.

## Open, in the brief's order

9. The run from `Dns.new` that sends (brief Checks 1), then the second run
   (Checks 2), then delete `Witness.lean`'s hand-built state. Plan:
   - Rust config with one source and one listener, agreeing with a spec
     config (reuse `DnsSatisfiable.creditConfig` / `upstream` /
     `pending0` / `drawId` / `drawPort` if the Rust values can match, so
     `DnsSpecTrace.reach_send` and `reach_drain` name the same states).
   - Steps through `step_refines`: `Lookup`, `Entropy`, `Tick 0`, `Drain`.
   - The spec is nondeterministic, so pin the tick's state by inverting
     `ServiceOne` on the concrete state: `absent`/`early` fail (p is listed,
     `next = now`), `awaitEntropy` fails (one draw), TCP constructors fail
     (`tcp = false`), `exhaustedServers` fails (one next server),
     `discardDraw` and `resourceFailure` fail (a `SendAllowed` exists:
     `DnsSpecTrace.sentAttempt_allowed`-style), and every `send` gives the
     same query, because `SendShape` fixes the question, OPT and remote,
     the source address is the only one, and `Drawn` fixes the ID and port.
     Then `s3.output = [query]`, and the drain transition forces the Rust
     drain to return that `Query`.
10. Step 2 `ReduceUdp`, step 3 the closing shape (`viewOf`, `InputFits`
   which subsumes `ClockFits`, `encode`, `rustEngine`, `Covered`), step 4
   messages and Malformed (design in this file and a spike first), step 5
   zones and Answer, step 6 the rest, as the brief says. Corrections 6
   (pinned `Rel` fields become views with their Rust state) and 7
   (`Reachable → attempts' question = current` before the reply side)
   stand.

## For the layers owner

- `UdpProvisioned` (`layers/DnsLayers.lean`) assumes UDP holds a binding
  of every source address on every usable port; the fix is a per-query
  bind in the DNS-over-UDP adapter (owner decision 11). Astra DNS-D2.
- Fable round-7 finding 6: no witness for `reachable_connect_opens`'s
  host hypotheses.
- Fable round-7 finding 7: `witnessUdp` is hand-built and stops at
  `sendResult`; build it by bind transitions once decision 11 lands.

## For the trace-check owner

- Add an `adUnauthenticated` clause to `Diagnose.lean` using
  `DnsTrace.adRuleFailures` (`AdRule.lean`), if the clause list should
  cover server-specific rules.

## Owner decisions (crm/ideas/lane-decisions-20261118.md, all made)

- Decision 1: machine limits as an explicit run hypothesis (`ClockFits`
  now; `InputFits` in step 3), fail closed past them (`tick_refused`).
  The DNS engine spec's `InputBelow` is unchanged, so no other spec
  theorem or lane is touched; the clock limit is 2^62 ms, not 2^64, to
  leave room for deadlines (`Dns::new` refuses a TCP wait at the limit).
- Decision 11: per-query port binding in the layers package; RFC 5452 9.2
  MUSTs in the DNS protocol spec (Astra DNS-D1).

Spec items found, not changed: `ServerRoute` lets a UDP reply go from a
unicast address of another family than the client's when the listener is
not a unicast address (server side, no Rust yet). Spec decision 6 (one
draw slot) left as it is.

## Checks at the end of round 10

cargo test (22 pass), clippy `-D warnings` (`--no-deps`, all targets),
fmt, `cargo xtask aeneas engine-dns` and `--check` (unchanged), no
`^axiom` in the translation, full `lake build --wfail` of the package
(4739 jobs) and of `layers`, `DnsTrace.AdRule` in `specs/tracecheck`,
`#print axioms` on every new theorem (only `propext`, `Classical.choice`,
`Quot.sound`).

Gate (`gate.sh`, record `verify-runs/1795032861007617685.json`, commit
`5cb615f186` of this worktree): did not reach a proof. Lake startup in the
aggregate workspace stopped after Mathlib's post-update hooks with
"expected the pinned Aeneas Lean library at
`aeneas-private/.fictionet-comp-work__engine-dns/gate-aeneas/backends/lean`",
a path that does not exist (the env script's private copy is
`aeneas-private/engine-dns`). Infrastructure, not a Lean error; the lane
brief forbids the Mac gate, so it was not run.

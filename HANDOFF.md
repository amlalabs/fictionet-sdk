# DNS engine lane: handoff

Branch `rebuild/engine-dns`, worktree `.fictionet-comp-work/engine-dns`.
Target dir `.fictionet-comp-work/engine-dns-target`. Helper scripts there
(each `cd`s into the worktree before sourcing `cand6j-env.sh`, so
`AENEAS_LEAN` is this worktree's private Aeneas Lean copy, and refuses to
run otherwise): `cargo.sh` (cargo, 12G cap), `aeneas.sh` (`cargo xtask
aeneas`; pass `engine-dns`), `lake.sh` (full `lake build --wfail`),
`goals.sh <module>` (one module, errors and goals), `layers.sh` (the
layers package), `gate.sh` (`cargo xtask verify engines/dns/verification`).
Clippy: run with `--no-deps`; main's `core/src/domain_names.rs` fails
`clippy::collapsible_if` under `-D warnings` (not this lane's file).

The task list is `crm/ideas/lane-briefs-fable-20261118/dns.md` (Fable,
2026-11-18), in its order, with the round-3 header rules of
`crm/ideas/rust-engines-review-fable-20261118.md`.

Input count against the spec's 15: 9 with two-sided step theorems
(`Lookup`, `PartialRead`, `Established`, `Closed`, `ConnectFailed`,
`AbortConnection`, `ServerIdlePolicy`, `Entropy`, `Drain`), none of which
sends. Missing: `tick`, `message`, `malformed`, `answer`, `replaceZones`,
`reduceUdp`.

## Done

Rounds 1-6: see git log (nine inputs, stable slots, slot-named queue
entries, per-server send counters, Rel, `finish_spec`, `expire_spec`,
`advance_spec`; Astra DNS-1, DNS-2, DNS-3 fixed in round 5; Fable findings
2 and 3 of the round-5 check fixed in round 6).

Round 7 (this round, merged main 5d3e2f1069):

- Correction 1: the stopped round's work committed (`beedb05e97`):
  `isNextAt_iff`, `all_in_round_spec`, `has_route_spec_view`,
  `open_choice_spec`, `DnsSpecTrace.lean`, `OutputValid cfg` with
  `QuerySource`, and the layers changes (`reachable_connect_opens` with
  `openEngine` and SYN-SENT). The layers file did not build; fixed:
  `destination_some` takes the configuration, the witness's 64,513
  bindings are their own irreducible definition (`witnessBound`; the
  inline `finRange (2^16)` filter hit the recursion limit), and the last
  simp of `reachable_connect_opens` is split.
- Step 1 item 1, `Ports.lean` (spec only): `sendShape_udp_exists`,
  `sendShape_tcp_exists` with the brief's statements, the pigeonhole
  `exists_not_mem`, `retryDelay_exists`.
- Step 1 item 2, `First.lean`: `first_next_spec`, `first_next_view` (below
  the count iff the spec lookup has a `NextServer`, and then it names one).
- Step 1 item 3, route part, `Udp.lean`: `fresh_spec` (first half of
  `FreshAttempt`, `KeyFresh`), `usable_port_spec` (`UsablePort`),
  `port_taken_spec` (second half, `PortFree`, `portFree_iff`),
  `udp_source_spec`, `udp_route_spec`, and the two-sided
  `udp_route_view`: for a due UDP lookup holding the draw, `udp_route` is
  none exactly when no `SendAllowed` exists, and a route it returns is
  `SendAllowed` for every `RetryDelay`.
- Step 1 item 3, delay part, `Delay.lean`: `predicted_spec`,
  `udp_delay_spec` (`TimeoutOk`, and below 2^63), `route_delay_spec`
  (`RetryDelay`). `Rel` gained `rttValues` (every remembered RTT is below
  the clock limit), so `udp_delay` cannot overflow.
- `Ports.udp_shape_iff` and `Rel.attemptsWork` (see item 3 below).

Astra findings (`reviews-62b/findings/rebuild-engine-dns.md`): DNS-1,
DNS-2, DNS-3 were confirmed and fixed in round 5 (verdicts below, checked
again by Fable on 2026-11-18, correction 8). Nothing new this round.

- DNS-1, confirmed, fixed: `Config.maxLookups` and `LookupRoom`; the spec
  defaults build an engine.
- DNS-2, confirmed, fixed: `SameFamily` in `SendShape` and `open`;
  `source_for`; tests for both source orders and exhaustion.
- DNS-3, confirmed, fixed: `Output::Query` carries its `Question`.

Checks at the end of round 7: cargo test (20 pass), clippy `-D warnings`
(`--no-deps`), fmt, `cargo xtask aeneas engine-dns` (translation
unchanged, no `axiom` lines) and `--check`, `lake build --wfail` of the
package and of `layers`, both against this worktree's private Aeneas
library. The gate (`gate.sh`, records in `engine-dns-target/verify-runs/`,
naming this worktree at 4a2871841a) failed before building anything:
its combined Lake workspace resolved Aeneas at
`deepfix/gate-aeneas/backends/lean` while `cand6j-env.sh` (changed twice
during the round) now pins the private copy at
`aeneas-private/.fictionet-comp-work__engine-dns/gate-aeneas/backends/lean`.
Rerun it once the env settles.

## Open, in the brief's order

Step 1 (Tick), the rest:

3. UDP: `service_udp` (has_route false -> finish `Exhausted`, which is
   `ServiceOne.resourceFailure`: use `has_route_spec_view`; draw none ->
   `awaitEntropy`; `udp_route_view` none -> `discardDraw`; some -> `send`
   with `route_delay_spec`'s delay). Done for it: `Ports.udp_shape_iff`
   (a `SendShape` exists iff a next server has a same-family source, so
   `has_route_spec_view` decides `resourceFailure` against
   `awaitEntropy`/`discardDraw`), with `hcount := Rel.lookupCount`,
   `hatt := Rel.attemptsWork`, `hports := Rel.ports`.
4. TCP: `tcp_server`, `tcp_connection`, `tcp_route` (iff `SendAllowed`, same
   shape as `udp_route_view`, with `sendShape_tcp_exists`), `start_open`
   against `startOpen`.
5. `lookup::record` against `sentState`'s row update (with `rotate`
   against `nextRound`), `touch`, `send` against `sentState`. `send`
   writes `next := now + delay`; `delay < 2^63` and `now < 2^62` keep it
   in range.
6. `service_one_spec`, `service_spec` (brief statements; the loop name is
   `tick.Dns.service_loop`, check). `absent` and `busyConnection` never
   apply: say why in a comment.
7. `close_if_idle`, `close_idle` against `closeIdle`, with the spec-side
   lemma that losing one connection does not change `idleDue` of another.
8. `tick_step` with `hclock` as a named hypothesis (owner decision 1 is
   not decided; do not change `InputBelow`). Add `Input::Tick { elapsed }`,
   its `inputView` case and `step_refines` case; remove the `dead_code`
   allowance on `tick`.
9. The run from `Dns.new` that sends (brief Checks 1), then the second run
   (Checks 2). Delete `Witness.lean`'s hand-built state once the run
   exists.

Splitting (brief): now that `Ports.lean` and `first_next` are committed,
the UDP path (3), the TCP path (4) and idle closing (7) can go to three
forks in three files; `record`, `send`, `service_one`, `service` and
`tick_step` stay with the main agent.

Step 2 ReduceUdp, step 3 the closing shape (`viewOf`, `InputFits`,
`encode`, `rustEngine`, `Covered`), step 4 messages and Malformed (design
in this file and a spike first), step 5 zones and Answer, step 6 the rest:
as the brief says.

Corrections still standing from the brief: 6 (the pinned `Rel` fields
become views in the commit that adds their Rust state) and 7 (prove
`Reachable -> attempts' question = current` on the spec side before the
reply side).

## For the layers owner

- `UdpProvisioned` (`layers/DnsLayers.lean`) assumes UDP holds a binding
  of every source address on every usable port (64,513 per address); no
  driver builds that, and two source addresses do not fit the witness's
  65,536-socket table. The fix is a bind of the drawn port before each
  send in the DNS-over-UDP adapter (owner decision 11 recommends this).
  The theorem is left as it is.

## Waiting on the owner

- Decision 1 (how a spec admits the Rust's sizes): `tick_step` carries
  `hclock` as a hypothesis until it is decided; `InputBelow` is unchanged.
- Decision 11 (DNS source ports): layers work, above.

Spec items found, not changed: `ServerRoute` lets a UDP reply go from a
unicast address of another family than the client's when the listener is
not a unicast address (server side, no Rust yet). Spec decision 6 (one
draw slot) is left as it is (brief: blocks no proof).

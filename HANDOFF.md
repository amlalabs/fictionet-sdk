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

Input count against the spec's 15 (end of round 8): 9 with two-sided step theorems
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

Checks at the end of round 8: cargo test (21 pass), clippy `-D warnings`
(`--no-deps`, all targets), fmt, `cargo xtask aeneas engine-dns` (only
`Config::portless_source` and `Dns::new` changed, no `axiom` lines) and
`--check`, full `lake build --wfail` of the package at `b1281d0011`
(against the private Aeneas library; `#print axioms` on every new
theorem: only `propext`, `Classical.choice`, `Quot.sound`). `layers` was
not rebuilt (unchanged). The gate: the first two runs refused at startup
because two generated, git-ignored manifests still pointed at this
lane's old `engine-dns-target/lean-backend` copy (from `lake-iso.sh`):
`engines/dns/verification/lake-manifest.json` and the gate's aggregate
`lake-workspaces/c46cf623fa420f5e/aggregate/lake-manifest.json`. Both are
moved aside (to `manifest-backups/engine-dns-r8/` and
`lake-manifest.json.stale-lean-backend`), and `cand6j-env.sh`'s
`stale-manifests.sh` does not catch this case (it only moves manifests
that pin the shared library). Do not use `lake-iso.sh` or `goals-iso.sh`
again. The third run got past startup and was killed (exit 137) mid-build,
when the systemd user manager went away ("Failed to connect to user scope
bus"); no capped build could run after that. Rerun `gate.sh` first next
round; Lake regenerates the package manifest on the first build.

Round 8 (main unchanged at 5d3e2f1069, nothing to merge):

- Fable check of round 7, finding 5 (fixed, `0656dec010`): `Dns::new`
  refuses a source row with port 0 (`Config::portless_source`), `Accepts`
  gains that conjunct, and `accepts_admitted` proves every accepted
  configuration agrees with an admitted spec configuration (no listeners,
  the engine's sources, their addresses as `unicastAddresses`). Tests for
  both source positions and rows past the count.
- Finding 2 (statement fixed in wording, `0656dec010`): the headline of
  `Refines.lean` says "client side, no responses", 9 of 15 inputs, with
  `zones`, `asked`, `nextHandle`, `aliases`, `aliasesAt`, `seen` read as
  the spec's empty values. They become views with step 4 and 5 (brief
  correction 6). `negotiatedIdle = none` is right as it is (the spec only
  ever sets `none`).
- Step 1 item 5, done: `Record.lean` (`rotate_spec` against `nextRound`,
  `count_send_spec`, `record_spec` against `sentState`'s row, `sentRow`),
  `Send.lean` (`touch_spec`, `touch_any`, `rel_touch`, `live_set_at`,
  `credits_set`, `attemptKeys_set_perm`, `map_handle_set`, and
  `send_spec`: `Dns::send` ends related to `sentState` with
  `udpAttempt`, and the spec lookups change at the sending position
  only). `RowOk` gained `noPreferred` (no Rust input sets a preferred
  server yet; see its doc for what step 4 must change: the spec's
  `nextRound` can then put the preferred server in the round twice).

Fable findings of the round-7 check, all verdicts:

1. Narrowed quantifier, engine runs never send: confirmed, open. The fix
   is Tick (step 1 items 3, 4, 6, 7, 8), then the other inputs and the
   `Engine` instance (steps 2, 3, 6). Item 5 is done this round.
2. Pinned `Rel` fields: confirmed. Headline reworded now; the fields
   become views in the commits that add their Rust state (steps 4, 5).
3. `witness`/`witness_steps` not engine-reached: confirmed, open. Closed
   by step 1 item 9 (the run from `Dns.new`: Lookup, Entropy, Tick,
   Drain), after `tick_step`; then `Witness.lean`'s hand-built state goes.
4. `demo_run`/`demo_admit` send nothing: confirmed, open. Same step
   (item 9), on a configuration with one source.
5. Start theorem conditional on an unproved existence: confirmed, fixed
   (above).
6. `reachable_connect_opens` has no witness for its host hypotheses:
   confirmed, open, layers owner (brief: no time on `layers/`). Fix:
   `witness_tcp_connect_opened` from `DnsSatisfiable`'s `tcRun` state and
   a concrete `TcpSpec.Host`.
7. `witnessUdp` hand-built, stops at `sendResult`: confirmed, open,
   layers owner. Owner decision 11 (bind the drawn port per query in the
   layers package) replaces `UdpProvisioned`; build the UDP state by bind
   transitions and conclude the `.userStep (some (.send c))` step then.

Astra decision-review findings (`reviews-62b/findings/rebuild-engine-dns.md`,
second section), verdicts:

- DNS-D1 (RFC 5452 9.2 MUSTs; `EntropyFrom` checks positive support
  only): confirmed in part. `IdealEntropy` itself conditions on the whole
  history and gives every usable (ID, port) the same positive weight, so
  it does not admit a predictable sequence; but `EntropyFrom` only asks
  each draw to have positive weight, which a fixed sequence over usable
  pairs meets, and no theorem ties the sampled draws to the
  distribution. Open: this is a protocol-spec change (owner correction of
  decision 11: the MUSTs go in the DNS protocol spec), not engine work,
  and the engine's choice to consume draws is already exact (`Drawn`).
  Not changed this round.
- DNS-D2 (bind/send failure across the layers boundary): confirmed, open,
  layers owner (decision 11, per-query binding in the layers package).
- DNS-D3 (checked public Tick; fail closed): confirmed, open. `tick` is
  still `pub(crate)`; when `Input::Tick` lands (item 8) it refuses an
  elapsed time that would carry the clock to `CLOCK_LIMIT`, state
  unchanged, with a two-sided refusal theorem (owner decision 1: machine
  limits as a run hypothesis, fail closed past them), and `tick_step`
  takes the clock bound as that hypothesis.

## Open, in the brief's order

Step 1 (Tick), the rest:

3. UDP: `service_udp` (has_route false -> finish `Exhausted`, which is
   `ServiceOne.resourceFailure`: use `has_route_spec_view`; draw none ->
   `awaitEntropy`; `udp_route_view` none -> `discardDraw`; some -> `send`
   with `route_delay_spec`'s delay and `send_spec`). Everything it joins
   is proved: `Ports.udp_shape_iff` with `hcount := Rel.lookupCount`,
   `hatt := Rel.attemptsWork`, `hports := Rel.ports`; `udp_route_view`
   (its `SendAllowed` gives `send_spec`'s `hfresh` from `FreshAttempt`);
   `route_delay_spec` (delay below 2^63); `send_spec` (position `at`,
   slot from `slot_spec`, row from `live_getElem?`); `finish_spec`.
   `udpAttempt` is the attempt for both transports.
4. TCP: `tcp_server`, `tcp_connection`, `tcp_route` (iff `SendAllowed`, same
   shape as `udp_route_view`, with `sendShape_tcp_exists`), `start_open`
   against `startOpen` (needs `opening_count < C`: the lookup's credits are
   at least 3 and `retainedCredits ≤ maxRetained ≤ C`).
6. `service_one_spec`, `service_spec` (brief statements; the loop name is
   `tick.Dns.service_loop`, check). `absent` and `busyConnection` never
   apply: say why in a comment. `send_spec` already gives the frame
   conjunct (`s'.lookups = s.lookups.set at p'`).
7. `close_if_idle`, `close_idle` against `closeIdle`, with the spec-side
   lemma that losing one connection does not change `idleDue` of another.
8. `tick_step` with `hclock` as a named hypothesis (owner decision 1,
   decided 2026-11-18: machine limits are an explicit hypothesis on the
   run, and the engine fails closed past them). Add `Input::Tick
   { elapsed }`, refusing (state unchanged, no output) an elapsed time
   that carries the clock to `CLOCK_LIMIT`; prove that refusal two-sided;
   add the `inputView` and `step_refines` cases; remove the `dead_code`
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

## Owner decisions (crm/ideas/lane-decisions-20261118.md, all made)

- Decision 1: `Engine` gains `supports` and an input domain; the top
  theorem takes the machine limits (clock and counters below 2^64,
  inputs that fit) as a run hypothesis, shown met by the default
  configuration and the witness runs, with the horizon stated; the
  engine refuses past them, two-sided. For DNS: the Tick refusal (item 8)
  and step 3's `InputFits`.
- Decision 11: per-query port binding in the layers package (layers
  owner); the RFC 5452 9.2 MUSTs belong in the DNS protocol spec (Astra
  DNS-D1 above).

Spec items found, not changed: `ServerRoute` lets a UDP reply go from a
unicast address of another family than the client's when the listener is
not a unicast address (server side, no Rust yet). Spec decision 6 (one
draw slot) is left as it is (brief: blocks no proof).

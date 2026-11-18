# DNS engine lane: handoff

Branch `rebuild/engine-dns`, worktree `.fictionet-comp-work/engine-dns`.
Target dir `.fictionet-comp-work/engine-dns-target`. Helper scripts there
(each `cd`s into the worktree before sourcing `cand6j-env.sh`, so
`AENEAS_LEAN` is this worktree's private Aeneas Lean copy, and refuses to
run otherwise): `cargo.sh` (cargo, 12G cap), `aeneas.sh` (`cargo xtask
aeneas`; pass `engine-dns`, or `--check engine-dns`), `lake.sh` (full
`lake build --wfail`), `goals.sh <module>` (one module; errors go to
`goals.log`), `layers.sh` (the layers package), `gate.sh` (`cargo xtask
verify engines/dns/verification`). Clippy: run with `--no-deps`. Do not
use `lake-iso.sh` or `goals-iso.sh`: they recreate stale manifests.

The task list is `crm/ideas/lane-briefs-fable-20261118/dns.md` (Fable,
2026-11-18), in its order, with the round-3 header rules of
`crm/ideas/rust-engines-review-fable-20261118.md`.

Input count against the spec's 15 (end of round 9): 9 with two-sided step
theorems (`Lookup`, `PartialRead`, `Established`, `Closed`,
`ConnectFailed`, `AbortConnection`, `ServerIdlePolicy`, `Entropy`,
`Drain`), none of which sends. `tick` has Rust (`src/tick.rs`, still
`pub(crate)`, not in `Input`) and every piece but idle closing proved.
Missing: `tick`, `message`, `malformed`, `answer`, `replaceZones`,
`reduceUdp`.

## Done

Rounds 1-8: see git log (nine inputs, stable slots, Rel, `finish_spec`,
`expire_spec`, `advance_spec`, `Ports.lean` counting argument,
`first_next_view`, `udp_route_view`, `route_delay_spec`, `record_spec`,
`touch_spec`, `send_spec`; Astra DNS-1..3 fixed in round 5).

Round 9 (merged main `eaa84bddbf`, the Z-bit DNS spec change; no conflict):

- Fable finding 1 of the round-8 check (`131c672ddf`): `accepts_admitted`
  is now stated for every spec configuration an accepted engine
  configuration agrees with, with what the engine does not hold as
  hypotheses (source addresses are unicast addresses; the listener parts
  of `Config.Valid`; `ReplySources`). The existential form is the
  corollary `accepts_admitted_exists`; `new_initial_of_accepts` composes
  it with `new_initial`.
- Fable finding 2 (`131c672ddf`): `RowOk.noPreferred` is gone, replaced by
  `preferredIndex` (a preferred server is one of the lookup's servers).
  Spec change in `DnsEngineSpec.lean`: `nextRound` moves the server sent
  to the front, `e :: old.erase e` (membership in the round, so the RFC
  1035 4.2.1 / 7.2 rule, is unchanged; the old `e :: old` could name a
  preferred server twice). Rust: `lookup::round_place`, `in_round` is
  `round_place < round_count`, `rotate` shifts from the server's place and
  grows the round only when it was not there. `rotate_spec` holds for
  every server, preferred or not, with no `hpref` and no next-server
  premise. `DnsClientCapacity.nextRound_length` re-proved; `layers` and
  the full package build.
- Fable finding 3 (statement level, partly closed): `send_spec` and
  `record_spec` now have users: `service_udp_spec` and
  `service_tcp_spec` compose `udp_route_view` / `tcp_route_view`,
  `route_delay_spec` and `send_spec` into `ServiceOne.send`, and the other
  side (route none: `ServiceOne.discardDraw` with `¬ ∃ SendAllowed`, state
  unchanged but the draw). The `tick` case of `step_refines` and the
  sending run from `Dns.new` are still open (items 7-9 below).
- Step 1 item 3 (`752fa32488`): `ServiceUdp.lean`, `service_udp_spec`
  (resourceFailure / awaitEntropy / discardDraw / send, each with the
  exact premise), `retained_sent`, `sentState_parts`, `row_at`.
- Step 1 item 4 (`4e3531f488`, `02b8a007f8`): `Tcp.lean`
  (`tcp_server_view`: true iff a next server has a client connection;
  `tcp_route_view`: none iff no `SendAllowed`, some is `SendAllowed` with
  `tcpWait`), `ServiceTcp.lean` (`start_open_spec` against `startOpen`,
  retained credits unchanged, room in the open table from the credits;
  `service_tcp_spec`: awaitEntropy / discardDraw / send / waitingOpen /
  open / resourceFailure). `Rel` gained `tcpWait` (the TCP wait is below
  the clock limit, which `Dns::new` checks).
- Step 1 item 6 (`416e4c6aa6`, `0c60212071`): `ServiceOne.lean`,
  `service_one_spec` (early / exhaustedServers / UDP / TCP), and the
  loop: `service_loop_spec`, `service_spec` (Dns::service is the spec's
  `Service` over all lookups). `ServiceOne.absent` and `busyConnection`
  never apply (comment in `ServiceTcp.lean`).
- `b421f73dff`: `advance_live` (spec side: after `advance` every lookup
  is before its deadline with work left; the brief's "conjunct of
  `advance_spec`", as a separate theorem) and `advance_service_spec`
  (advance then service reach `mid` with the spec tick's first premise).

## Verdicts

Fable round-7 check: 1 (engine runs never send) open, closed by items 7-9;
2 (pinned `Rel` fields) headline reworded, fields become views with steps
4-5; 3, 4 (witness and demo runs do not send) open, item 9; 5 fixed in
round 8; 6, 7 layers owner (below).

Fable round-8 check: 1 fixed, 2 fixed (above). 3 partly: `send_spec` and
`record_spec` are now used by the service steps, and the route-none side
is proved; the `tick` case of `step_refines` and the extended
`demo_admit` (`.Entropy`, a tick returning `some (.Query …)`) are open,
items 7-9.

Astra (`reviews-62b/findings/rebuild-engine-dns.md`): DNS-1, DNS-2, DNS-3
confirmed and fixed in round 5. DNS-D1 confirmed in part, open, protocol
spec (RFC 5452 9.2 MUSTs go in the DNS protocol spec, decision-11
correction). DNS-D2 confirmed, open, layers owner (per-query binding).
DNS-D3 confirmed, open: `Input::Tick` with the fail-closed clock refusal
is item 8. No new Astra findings this round.

## Open, in the brief's order

Step 1 (Tick), the rest:

7. `close_if_idle` / `close_idle` against `closeIdle`. Two things the
   proof needs that do not exist yet: (a) connection keys are distinct
   (`(s.connections.map (·.key)).Nodup`), as a `Rel` field or from spec
   reachability (`Establishment` requires fresh keys). Without it the
   spec's `due` list can hold two rows with one key, and the spec closes
   twice where the Rust (`remove` by `KeyIs`) closes once. (b) The
   spec-side lemma the brief names: `loseConnection acc k` followed by
   `enqueue (.close k)` does not change `idleDue` of a connection with
   another key (its attempts, its queued outputs, its activity and the
   clock are unchanged). Rust tests each connection in the current state;
   the spec computes `due` once, so the loop invariant is "the rows left
   to visit are the `due` filter of the original tail".
8. `tick_step`: `advance_service_spec` gives `mid`; `AnswerAll.done` from
   `Rel.asked`; then `close_idle_spec`. Add `Input::Tick { elapsed }` to
   `src/lib.rs`, refusing (state unchanged, no output) an elapsed time
   that carries the clock to `CLOCK_LIMIT` (owner decision 1); prove the
   refusal two-sided; add the `inputView` and `step_refines` cases; remove
   the `dead_code` allowance on `tick`. `bound` (retained credits within
   `maxRetained`) comes from spec reachability, as in the other steps.
9. The run from `Dns.new` that sends (brief Checks 1: one source, Lookup,
   Entropy, Tick 0, Drain gives `some (.Query …)`), then the second run
   (Checks 2). Delete `Witness.lean`'s hand-built state once it exists.
   Closes Fable round-7 findings 3, 4 and round-8 finding 3.

Then step 2 ReduceUdp, step 3 the closing shape (`viewOf`, `InputFits`,
`encode`, `rustEngine`, `Covered`), step 4 messages and Malformed (design
in this file and a spike first; `message` is the input that sets
`preferred`, and `rotate_spec` already covers it), step 5 zones and
Answer, step 6 the rest, as the brief says. Corrections 6 (pinned `Rel`
fields become views with their Rust state) and 7 (spec-side
`Reachable → attempts' question = current` before the reply side) stand.

## For the layers owner

- `UdpProvisioned` (`layers/DnsLayers.lean`) assumes UDP holds a binding
  of every source address on every usable port; the fix is a per-query
  bind in the DNS-over-UDP adapter (owner decision 11). Astra DNS-D2.
- Fable round-7 finding 6: no witness for `reachable_connect_opens`'s
  host hypotheses (`witness_tcp_connect_opened` from `DnsSatisfiable`'s
  `tcRun` state and a concrete `TcpSpec.Host`).
- Fable round-7 finding 7: `witnessUdp` is hand-built and stops at
  `sendResult`; build it by bind transitions once decision 11 lands.

## Owner decisions (crm/ideas/lane-decisions-20261118.md, all made)

- Decision 1: machine limits as an explicit run hypothesis, fail closed
  past them, two-sided refusal. For DNS: the Tick refusal (item 8) and
  step 3's `InputFits`.
- Decision 11: per-query port binding in the layers package; RFC 5452 9.2
  MUSTs in the DNS protocol spec (Astra DNS-D1).

Spec items found, not changed: `ServerRoute` lets a UDP reply go from a
unicast address of another family than the client's when the listener is
not a unicast address (server side, no Rust yet). Spec decision 6 (one
draw slot) left as it is.

## Checks at the end of round 9

See the round report: cargo test, clippy `-D warnings` (`--no-deps`, all
targets), fmt, `cargo xtask aeneas engine-dns` and `--check`, full `lake
build --wfail` of the package and of `layers` against the private Aeneas
library, `#print axioms` on every new theorem (only `propext`,
`Classical.choice`, `Quot.sound`).

The gate (`gate.sh`, records `verify-runs/1795028896077106015.json` and
`1795029058508038599.json`, both naming this worktree at `4121738c5d`)
did not reach a proof. Run 1: two generated manifests again pinned the old
`engine-dns-target/lean-backend` (`engines/dns/verification/lake-manifest.json`
and the aggregate's); moved to `manifest-backups/engine-dns-r9/`. Run 2:
"Lake did not complete its protocol" right after Mathlib's post-update
hooks in the aggregate workspace (`lake-workspaces/c46cf623fa420f5e/
startup.log`), with no Lean error. That is infrastructure, not a proof
failure. The local `lake build --wfail` of the package and of `layers`
both pass. The lane brief says never use the Mac, so `mac-gate.sh` was not
run.

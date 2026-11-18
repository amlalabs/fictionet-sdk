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

Lean gotcha: a `{ x with a := v,` structure update whose fields continue
on the next line after a comma does not parse here. Put the fields on one
line, or one per line with no commas.

Input count against the spec's 15 (end of round 11): 11 with Rust and a
two-sided step theorem (`lookup`, `partialRead`, `established`, `closed`,
`connectFailed`, `abortConnection`, `serverIdlePolicy`, `entropy`, `drain`,
`tick`, `reduceUdp`). Missing (no Rust, no theorem): `message`,
`malformed`, `answer`, `replaceZones`.

## Done

Rounds 1-10: see git log (ten inputs, stable slots, Rel, finish/expire/
advance, `Ports.lean`, UDP and TCP routes, `record`, `touch`, `send`,
service, idle closing, `Input::Tick` with `tick_step`/`tick_refused`, the
AD rule; Astra DNS-1..3 fixed in round 5).

Round 11 (main had not moved, `64c137f81d`):

- `9f6330b132`, step 1 item 9, first run (Fable round-10 findings 1, 2).
  `Witness.lean` no longer holds a hand-built engine state. Runs from the
  translated `Dns.new` with `config` (agrees with `creditConfig`: one
  source, one listener), every step through `step_refines`, each spec
  state forced by inverting the spec:
  - `send_run`: `Lookup`, `Entropy 4660/50001`, `Tick 0`, `Drain` returns
    `Output::Query` with the lookup's question, the draw's ID and port. The
    spec states are `afterSend d`, `afterDrain d` of `DnsSatisfiable`
    (`reach_send`, `reach_drain` are `d = 7500`); `d ≤ 10000`.
  - `idle_run`: `Established` (server connection on the listener at 0),
    `Tick 4999` keeps it, `Tick 1` closes it (`closeIdle` due branch),
    `Drain` returns `Close` for its key; connection count 0 after.
- `c78bb34b19` + `7dfd5f317a`, brief Checks 2 (`TickRuns.lean`):
  - `exhausted_run`: IPv6 server, IPv4 source only: `resourceFailure`,
    the drain returns `Failed { 7, Exhausted }`.
  - `tcp_run`: TCP-first lookup with EDNS: `Tick 0` opens
    (`serviceOne_open_inv`), `Connect` drained, `Established`, a draw,
    `Tick 0` sends on connection 1 with the draw's ID and OPT 4096.
  - `discard_run` (continues `tcp_run`): a draw whose ID is in flight on
    the connection is used up unsent at the retry time (`discardDraw`,
    `pS_no_allowed`, `discard_inv`); `ReduceUdp 1280` admitted by
    `ReduceAllowed`; the next draw is sent with its ID and OPT 1280.
- `7361c89da1`, step 2: `Input::ReduceUdp { handle, size_bytes }`,
  `Dns::reduce_udp`, `lookup::reduce_allowed`, `Dns::reduce_row`
  (one unit of work and two credits, guarded at 0 work). `Reduce.lean`:
  `reduce_allowed_spec`, `reduce_row_spec`, `reduce_udp_spec` (both
  directions), `reduceUdp_step`, `reduceUdp_refused` (no change where
  `ReduceAllowed` fails), `reduceUdp_inv`; `step_refines` has the case.
  Rust test `a_size_fallback_applies_only_where_the_spec_allows_it`.
- `272aad5a21`, step 3 item 1: `View.lean`: `queueContents` with
  `queueContents_of_holds`, `viewOf` (a function), `Rel.view_eq`, `Inv`,
  `rel_iff : Rel cfg st s ↔ Inv cfg st ∧ s = viewOf st`.

## Verdicts

Fable round-10 check:
1. Tick case with a send never met by a run: fixed, `send_run`
   (`9f6330b132`); hand-built witness deleted, stale header gone.
2. Closing branch of `close_if_idle`/`close_idle` unwitnessed: fixed,
   `idle_run` (keep at 4999, close at 5000, `Close` drained, table empty).
3. `tick_step`'s `AnswerAll` and `idleDue_view`'s asked disjunct proved
   only for `asked = []`: open, correction 6, closed by steps 4-5 (when
   `Input::Message` adds the Rust `Asked` row, `Rel.asked`, `zones`,
   `nextHandle` become views; re-prove `idleDue_view` with the held-question
   table and `tick_step` with a real `AnswerAll`).

Earlier Fable checks: round-9 1, 2 fixed, 3 fixed this round
(`send_run`). Round-8 3 closed (`send_run`). Round-7 1, 3, 4 closed
(`send_run`, `tcp_run`); 6, 7 layers owner.

Astra (`reviews-62b/findings/rebuild-engine-dns.md`):
- DNS-1, DNS-2, DNS-3: confirmed and fixed in round 5.
- DNS-D1: confirmed in part, open, protocol spec (RFC 5452 9.2 MUSTs).
- DNS-D2: confirmed, open, layers owner (per-query binding).
- DNS-D3: fixed in `5cb615f186` (checked Tick, two-sided refusal); its
  constructor-to-query witness is `send_run` this round.
- DNS-S1 (new): confirmed and done: `ReduceUdp` on a pending query with
  real credits, from `Dns.new`, with the size change on the next query
  (`discard_run`); `tick_refused` already pairs `tick_step`. `Rel.ports`
  is not a caller assumption: `new_initial` derives it from `Accepts`.
- DNS-S2 (new): confirmed as direction; it is correction 6 and step 5.
  `reduce_row_spec` is the stable-slot row-update lemma to generalize
  for reply updates. Open.
- DNS-S3 (new): agrees with brief step 4 (one parsed-message view, split
  by QR, count `message` only when both sides land). Open.

## Open, in the brief's order

1. Step 1 item 9 remainder: the UDP form of the port refusal (a draw
   whose source port another lookup holds). It needs a second lookup in
   flight at a known retry time; the first UDP send's delay is any value
   in 7500..10000 (`RetryDelay`, no RTT row), so the states after it are
   symbolic. Either prove the steps for symbolic `d`, or do it after step
   4 (a reply writes an RTT row of 0 and makes the delay exactly 2000).
   An unusable draw port (80, or an excluded one) on a fresh UDP lookup
   is concrete and cheap if wanted now.
2. Step 3, the closing shape:
   - item 1 done (`viewOf`, `Inv`, `rel_iff`).
   - item 2: `InputFits` (subsumes `ClockFits`), `encode : (i : Input) →
     InputFits i → Input S` with `encode_view` (needs a name encoder
     `Dns.Name → names.Name` with `nameView (encode n) = n` for names of
     at most 255 octets, and a spec-config to Rust-config map), and
     `rustEngine : Interface.Engine (Option (Dns ...))` with `view :=
     viewOf`.
   - item 3: `Obligations.start` and `refines` for the covered inputs over
     a named `Covered` predicate (11 constructors), reported as partial.
     Owner decision 1 is made: machine limits as an explicit run
     hypothesis, fail closed past them.
   - Then the one Rust commit the brief lists (engine in place, names out
     of `Input::Lookup`, the 320-byte `Output`, the `fresh` and
     `PortTaken` scans) before step 4.
3. Step 4: messages and Malformed (design in this file and a translation
   spike first; DNS-S3). Step 5: zones and Answer (DNS-S2, correction 6).
   Step 6: full `Obligations` over 15 inputs, `wake`, Holds/Room.
4. Correction 7 (`Reachable → attempts' question = current`, spec side)
   stands, before the reply side.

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
  now; `InputFits` in step 3), fail closed past them (`tick_refused`,
  `reduceUdp_refused` for inputs outside `InputBelow`). The DNS engine
  spec's `InputBelow` is unchanged; the clock limit is 2^62 ms.
- Decision 11: per-query port binding in the layers package; RFC 5452 9.2
  MUSTs in the DNS protocol spec (Astra DNS-D1).

Spec items found, not changed: `ServerRoute` lets a UDP reply go from a
unicast address of another family than the client's when the listener is
not a unicast address (server side, no Rust yet). Spec decision 6 (one
draw slot) left as it is.

## Checks at the end of round 11

cargo test (23 pass), clippy `-D warnings` (`--no-deps`, all targets),
fmt, `cargo xtask aeneas engine-dns` and `--check` (unchanged after the
regeneration), no `^axiom` in the translation, full `lake build --wfail`
of the package (4751 jobs) and of `layers` (3784 jobs), `#print axioms`
on every new theorem and run (only `propext`, `Classical.choice`,
`Quot.sound`).

Gate (`gate.sh`, record `verify-runs/1795034586554006869.json`, commit
`272aad5a21` of this worktree): did not reach a proof, same infrastructure
failure as round 10: Lake startup expects the pinned Aeneas Lean library
at `aeneas-private/.fictionet-comp-work__engine-dns/gate-aeneas/backends/lean`,
which does not exist (the env script's private copy is
`aeneas-private/engine-dns`). Not a Lean error; the Mac gate is not used
in this lane.

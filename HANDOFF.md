# DNS engine lane: handoff

Branch `rebuild/engine-dns`, worktree `.fictionet-comp-work/engine-dns`.
Target dir `.fictionet-comp-work/engine-dns-target`. Helper scripts there:
`cargo.sh` (cargo, 12G cap), `aeneas.sh` (`cargo xtask aeneas` with the
gate's pinned Aeneas from `cand6j-env.sh`; pass `engine-dns`), `lake.sh`
(full `lake build --wfail`), `goals.sh <module>` (one module, errors and
goals), `gate.sh` (`cargo xtask verify engines/dns/verification`).
The layers package (`verification/layers`) builds on its own: run
`lake build --wfail` there with the same env.
Clippy: run with `--no-deps`; main's `core/src/domain_names.rs` fails
`clippy::collapsible_if` under `-D warnings` (not this lane's file).

The task list is "## DNS" in
`crm/ideas/rust-engines-review-fable-20261118.md` (Rust first, then in
order), with the round-3 header rules.

## Done

Rounds 1-4: see git log (nine inputs with whole-step theorems, stable
slots, slot-named queue entries, per-server send counters, full-ish Rel,
Tick part 1: `finish_spec`, `expire_spec`, `advance_loop_spec`,
`advance_spec`).

Round 5 (merged main 017a3e635c): the GPT-6.2-Astra findings
(`.fictionet-comp-work/reviews-62b/findings/rebuild-engine-dns.md`), each
re-confirmed against the code, spec and RFC:

- DNS-1, confirmed, fixed. The spec defaults could not build an engine
  (L >= maxRetained - 2W = 65280 and L * A < 64512). Spec change:
  `Config.maxLookups` (default 256; RFC 1035 7.1, RFC 5452 9.2) and
  `LookupRoom` requires `lookups.length < maxLookups`. Rust:
  `Config::max_lookups`, `new` requires `0 < max_lookups <= L` and
  `max_lookups * work_limit + excluded < 64512`, so a usable port is always
  free for a UDP send (the Tick proof relies on this to rule out
  `resourceFailure` for UDP with a same-family source). Rel: `capL`,
  `ports` restated. Test `the_spec_defaults_build_an_engine`
  (`Dns<256, 4, 128, 65536, 65536, 2, 2>`, about 14 MB).
- DNS-2, confirmed, fixed. Spec change: `SameFamily` (RFC 791 3.1,
  RFC 8200 3) in `SendShape` (UDP) and `ServiceOne.open`;
  `resourceFailure` for TCP when no next server has a source of its
  family. Rust: `source_for`, `has_route`, `open_choice`; `udp_source`
  checks family. DnsRoutes `OutputValid` carries family for queries and
  connects; DnsLayers `reachable_query_sendable`. Tests: both source
  orders over UDP and TCP, exhaustion with no compatible source.
- DNS-3, confirmed, fixed. `Output::Query` carries its `Question`, copied
  at the drain (`Dns::emit`); the queue holds `Queued` (slot form).
  `step_refines` reads outputs with `emitView`; `emit_spec`, `drain_step`,
  `drain_query`, `witness_steps` restated and re-proved. Test: a held
  query keeps its question across expiry and slot reuse. Cost: `Output`
  is now about 320 bytes (returned by value only; the queue stays small).

## Open, in the order to do them

1. Tick, rest: `service` loop over `service_one`, one case per
   `ServiceOne` constructor (absent cannot happen; early; send; awaitEntropy;
   discardDraw; open; waitingOpen; exhaustedServers; resourceFailure;
   busyConnection), then `record_spec` (lookup::record = sentState's row
   update), `rotate_spec`, `close_idle_spec` (closeIdle's fold: the spec
   computes `due` once from the start state; the Rust tests each
   connection in the current state; closing one connection does not change
   another's `outstanding`), then `tick_step` and `Input::Tick` wired in
   `Dns::step` with its case in `step_refines` (take `hclock` from the
   driver's clock as a named hypothesis on the Tick input). Add
   `s.lookups.length <= cfg.maxLookups` to `Rel` (from `LookupRoom`) and
   use it with `Rel.ports` to show a free usable port for UDP sends and a
   free ID for TCP (no `busyConnection`, no UDP `resourceFailure` with a
   same-family source). New Rust helpers to prove: `source_for`,
   `has_route`, `open_choice` (TCP: first next server with an open waits,
   else with a same-family source opens, else exhausted). `fresh` and
   `PortTaken` still scan L*A attempts per send.
2. Reply side of Message (`recordRtt` into the `Rtt` slots, `classify`,
   finish, CNAME chase, TCP retry, server removal, classic retry, EDNS
   failure, unrelated and stale), ReduceUdp, server side (ReplaceZones,
   questions, Answer, Malformed). Relation fields still at the spec's empty
   values: `zones`, `asked`, `nextHandle`, and a lookup's `aliases`,
   `aliasesAt`, `seen`.
3. Closing shape: all 15 inputs, Wake on `TimerTable`, the Machines lift;
   layers.
4. Witness runs through the step theorems (UDP lookup to answer, TCP first,
   deadline failure, server query, colliding draw) and the benchmark at
   L = 255, A = 128, S = 4 (send, reply, tick with N idle lookups, expiry of
   k lookups) with `size_of` for `Pending`, `Output`, `Queued`, `Input`,
   `Dns`, on the `bench-support` divan pattern now in main (the bench in
   `benches/engine.rs` is still the old hand-timed one).

Rust-first items still open: building the engine in place (needs a
`const` empty `Queue` in core plus `Dns::init`, or `alloc`; the default
sizes are about 14 MB built by value), and names out of `Input::Lookup`.

Spec items found, not changed: `ServerRoute` lets a UDP reply go from a
unicast address of another family than the client's when the listener is
not a unicast address (server side, no Rust yet). Spec decision 6 (one
draw slot: one query per (entropy, tick) pair across all lookups) is
reported, not changed.

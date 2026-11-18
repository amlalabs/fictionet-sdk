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

Round 6 (merged main 3b1fbe3413). Fable's check of round 5 found three
gaps; verdicts:

- Finding 2 (lookup limit stated, not proved), fixed. `transition_lookupsBounded`
  (DnsClientCapacity): `beginLookup` is the only change that adds a lookup
  and runs under `LookupRoom`; every other transition maps or filters.
  `MemoryBounded.lookups`, `reachable_lookups`, and `MemoryBounded.fields`
  states `lookups.length <= maxLookups`. `Rel.lookupCount` carries it
  (proved in begin, closed, finish, new_starts, the witness).
- Finding 3 (`reachable_query_sendable` weaker than its doc), fixed.
  `udpSend_result` concludes on UDP's `sendResult`: never `familyMismatch`
  from any UDP state, and `.ok a` (the DNS source's address) with UDP's
  send step when the binding is bound, `a` is UDP's and the datagram fits.
  `reachable_connect_opens`: a connect's local address and remote are one
  family, and TCP's `Host.open` makes the record when name, address and
  pair are free.
- Finding 1 (no engine theorem for DNS-2's code), in progress. Rust:
  `source_for` moved onto `Config`, `has_route` and `open_choice` are free
  functions over the row, config (and opening table) instead of `&self`
  methods (smaller translations). Proved in `DnsEngineRust/Service.lean`:
  `source_for_spec` (two-sided against the spec: result < source count iff
  the spec has a source of the remote's family, and then it names one),
  `removed_spec`, `in_round_spec`, `sends_spec`, `eligible_spec`,
  `is_next_spec` (index-level `isNextAt`), `has_route_loop_spec`,
  `has_route_rows` (has_route = some index is `isNextAt` and has a source
  of its family). Not yet done: the bridge `isNextAt` <-> `NextServer` and
  the SendShape side (item 1 below).

## Open, in the order to do them

0. Finish Fable finding 1, in this order:
   a. `isNextAt retry p allIn i` <-> `NextServer cfg (pendView p)
      (servers[i])` for a row with `RowOk`, with `allIn` from
      `all_in_round` (spec: `(eligibleServers cfg p).all (· ∈ p.round)`).
      Pieces: removed bit i <-> `servers[i] ∈ removedView` (needs Nodup and
      S <= 64); `sendCount p i tcp` = the `sentTo` filter count (RowOk
      `udpSends`/`tcpSends` give `sendsTo`; equate `serverAt servers x = servers[i]`
      with `x = i` by Nodup and `sentIndex`); `inRoundAt` <-> `servers[i] ∈ round`
      (`roundIndex`, Nodup). `preferred`: add a RowOk field bounding the
      preferred index by the server count (Rust sets it `None` in begin and
      record), or prove `serverAt` out of range is never a server. Then
      `all_in_round_spec` (its loop takes every field of the row).
   b. `has_route st slot all_in = ok false` iff `¬ ∃ e a d, SendShape cfg s p e a d`
      for a due UDP lookup with a next server. The `true` side needs a free
      usable port and fresh ID: `Rel.ports` + `Rel.lookupCount` + each row's
      attempts <= workLimit give at most maxLookups * workLimit in-flight
      ports below the 64512 usable ones minus the excluded ones.
   c. `open_choice` (translation `tick.open_choice_loop`, also takes every
      field): `Nothing` iff `¬ ∃ e l, NextServer cfg p e ∧ l ∈ cfg.sources ∧
      SameFamily l e` with no next server waiting on an open; `Open l e`
      gives `l ∈ cfg.sources ∧ SameFamily l e ∧ hasOpening s e = false`
      (use `source_for_spec`'s last conjunct).
   d. Then `service`, `tick`, `Input::Tick` in `step_refines` (item 1).

1. Tick, rest: `service` loop over `service_one`, one case per
   `ServiceOne` constructor (absent cannot happen; early; send; awaitEntropy;
   discardDraw; open; waitingOpen; exhaustedServers; resourceFailure;
   busyConnection), then `record_spec` (lookup::record = sentState's row
   update), `rotate_spec`, `close_idle_spec` (closeIdle's fold: the spec
   computes `due` once from the start state; the Rust tests each
   connection in the current state; closing one connection does not change
   another's `outstanding`), then `tick_step` and `Input::Tick` wired in
   `Dns::step` with its case in `step_refines` (take `hclock` from the
   driver's clock as a named hypothesis on the Tick input). Use
   `Rel.lookupCount` (done in round 6) with `Rel.ports` to show a free usable port for UDP sends and a
   free ID for TCP (no `busyConnection`, no UDP `resourceFailure` with a
   same-family source). The helpers `source_for`, `has_route` and
   `open_choice` are item 0. `fresh` and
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

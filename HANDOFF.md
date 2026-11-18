# DNS engine lane: handoff

Branch `rebuild/engine-dns`, worktree `.fictionet-comp-work/engine-dns`.
Target dir `.fictionet-comp-work/engine-dns-target`. Helper scripts there:
`cargo.sh` (cargo, 12G cap), `aeneas.sh` (`cargo xtask aeneas` with the
gate's pinned Aeneas from `cand6j-env.sh`; pass `engine-dns`), `lake.sh`
(full `lake build --wfail`), `goals.sh <module>` (one module, errors and
goals), `gate.sh` (`cargo xtask verify engines/dns/verification`).
Clippy: run with `--no-deps`; main's `core/src/domain_names.rs` fails
`clippy::collapsible_if` under `-D warnings` (not this lane's file).

The task list is "## DNS" in
`crm/ideas/rust-engines-review-fable-20261118.md` (Rust first, then in
order), with the round-3 header rules.

## Done

Rounds 1-3: see git log (nine inputs with whole-step theorems, stable
slots, slot-named queries, per-server send counters; Tick written in
Rust, not wired).

Round 4 (merged main e186a5e884):
- Fable findings on round 3, all fixed by strengthening:
  1. `Run.lean`: `demo_start` now comes from `new_initial` with
     `Admitted demoCfg`; `demo_admit` admits a lookup with one valid
     server (forced to `beginLookup`, `st1.lookups.count = 1`), a second
     lookup with the same handle (forced to `duplicateHandle`), and
     `Closed` keeps the row related.
  2. `Witness.lean`: a spec-reachable state (`reach_sent`: lookup, send,
     reply writes the RTT row, a second lookup sent with the RTT-based
     delay) and an engine state with `Rel` for it: the lookup in slot 1 at
     list position 0, the queued `Query` naming slot 1, one RTT row,
     `sent_count = 1`, `udp_sends[0] = 1`. `witness_steps` runs
     `closed_step` and `drain_query` from it.
  3. `question_spec` holds for every slot (`nameView_root`); `drain_step`
     says a drained output names a live slot; `drain_query` states the
     whole claim: the drained query's `Dns::question` is the spec query's
     question.
- Rel invariants (HANDOFF item 1 of round 3): `QueryLive` now also says the
  lookup in the query's slot holds a transmission with the query's route
  and ID; `Rel.keys`: the (route, ID) of all transmissions are distinct.
  Kept through the nine steps.
- Tick, first part (`Tick.lean`): `finish_spec` (the engine's drop by
  `QueryFor(slot)` is `clearQueries`, via `keep_iff`), `expire_spec`,
  `advance_loop_spec`, `advance_spec` (clock bound `hclock` named).

## Open, in the order to do them

1. Tick, rest: `service` loop over `service_one`, one case per
   `ServiceOne` constructor (absent cannot happen; early; send; awaitEntropy;
   discardDraw; open; waitingOpen; exhaustedServers; resourceFailure;
   busyConnection), then `record_spec` (lookup::record = sentState's row
   update), `rotate_spec`, `close_idle_spec` (closeIdle's fold), then
   `tick_step` and `Input::Tick` wired in `Dns::step` with its case in
   `step_refines` (take `hclock` from the driver's clock as a named
   hypothesis on the Tick input). `service_one` finishes through
   `finish_spec` (positions shift: the service loop stays at `at` after a
   finish, same shape as `advance_loop_spec`). The spec's `Service` is a
   relation over the list as it was after `advance`: a lookup finished
   earlier in the pass is `absent` later. `fresh` and `PortTaken` still scan
   L*A attempts per send.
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
   k lookups) with `size_of` for `Pending`, `Output`, `Input`, `Dns`, on the
   `bench-support` divan pattern now in main.

Rust-first items still open: building the engine in place (needs a
`const` empty `Queue` in core plus `Dns::init`, or `alloc`), and names out
of `Input::Lookup`.

Spec decision 6 (one draw slot: one query per (entropy, tick) pair across
all lookups) is reported, not changed.

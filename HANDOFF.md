# HTTP/3 engine: handoff

Branch `rebuild/engine-http3` in this worktree. Nothing pushed. Main
(769771ef41) is merged in (624c3d8ab3); the HTTP/3 spec did not change in
that merge, so nothing here needed moving to core definitions.

## What exists

- `engines/http3/src/lib.rs`: the engine core. One event at a time
  (`Http3::handle(Event) -> bool`), commands and notifications pulled with
  `pop_lower` / `pop_upper`. Rows in core's `Table`, commands in
  `src/deque.rs`, notifications in core's `Queue`. Events it does not take
  (frames, field sections, QPACK instructions, messages, push, GOAWAY,
  application request/data/headers) have no `Event` variant. FIN/RESET/STOP
  on a request row are refused.
- Translation: `engines/http3/verification/FictionetEngineHttp3*`, no axioms.
- Proofs: `Http3Deque.lean`, `Http3EngineRefines/*.lean`; concrete run in
  `Http3EngineRun.lean`.

## Proved (for every related state and every engine event)

- `Http3EngineRefines.handle_refines` (Handle.lean): for `Rel c s a` and
  `EventRel ev e`, `Http3.handle s ev = ok (b, s')` with `b = true →
  ∃ a', Http3Engine.Step c a e a' ∧ Rel c s' a'` and `b = false → s' = s`.
- `ready_spec`: the engine's readiness check is true exactly when the spec
  connection is live, there is room for two commands and two notifications,
  and `InputReady c a e` holds.
- `starts` (constructor related to `Http3Engine.initial`, or refusal of a
  config breaking `ConfigValid`), `pop_lower_refines`, `pop_upper_refines`
  (the spec's drain steps).
- `Http3EngineRun.run`: the built engine on the spec's example config is
  related to the initial state, and `Http3.handle s .SendOpportunity`
  returns `(true, s')` as a `Step` to a related state.
- Only `propext`, `Classical.choice`, `Quot.sound`.

## Not finished (in this order)

1. The SM-shape `Machines.Refines` lift (the brief's Holds and Room on the
   translated state) over `starts`, `handle_refines` and the drains.
2. A longer concrete run (critical stream opening, allocation) through
   `handle`.
3. Everything outside this engine's event set (frames, QPACK, messages,
   push, GOAWAY, application sends), and the byte adapter over the codec
   (`protocols/http3` `ReadStreamHeader` / `ReadFrame`).

## Lean patterns that cost time here

- A Rust `match` or `if` whose arms set different fields, followed by more
  code, translates to a tuple `let (x, y) ← match …`. Put such a match in
  its own `&mut self` helper (`set_pending`, `clear_pending`,
  `complete_allocation`, `clear_available`, `spend_ticket`); the helper's
  translation is a plain `match` returning `self`.
- Nested `{ { s with … } with … }` and the state a helper returns differ in
  elaboration (`__src` lets); name the state with a `def` (`ticketed`) or
  `show` the expected `do` block before `rw`.
- Never `rw`/`simp` with a lemma whose statement contains a `match`.
- `fun e => by cases e, …` and `by tac, …` inside `⟨…⟩` swallow the comma;
  parenthesise.
- In a refusal branch, `exact ⟨false, s, rfl, took_refused⟩`; no need to
  restate the failed condition.
- The Lean lock is `lean-slot-c.lock`, shared with other lanes;
  `engine-http3-target/lake.sh <log> <targets>` wraps the build and
  `engine-http3-target/err.sh <log> <file:line>` prints one error.
- Clippy: `cargo clippy -p fictionet-engine-http3 --all-targets --no-deps
  -- -D warnings` (core has lints of its own on 1.99 that are not this
  lane's).

## Numbers

`engine-http3-target/bench.sh` (perf stat difference of two iteration
counts, `taskset -c 2`, 128 rows): unknown-stream data chunk 123
instructions per event; whole peer unidirectional stream (open, type, two
chunks, FIN, retire) 1592 per stream; connection startup through the three
critical streams with every command and notification taken 3348 per
connection; one local unidirectional allocation (request, answer,
abandonment, with the three queue items taken) 1421 per allocation.

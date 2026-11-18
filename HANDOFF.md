# DNS engine lane: handoff

Branch `rebuild/engine-dns`, worktree `.fictionet-comp-work/engine-dns`.
Target dir `.fictionet-comp-work/engine-dns-target`. Helper scripts there:
`cargo.sh` (cargo, 12G cap), `aeneas.sh` (`cargo xtask aeneas` with the
gate's pinned Aeneas from `cand6j-env.sh`; pass `engine-dns`), `lake.sh`
(full `lake build --wfail`), `goals.sh <module>` (one module, errors and
goals), `gate.sh` (`cargo xtask verify engines/dns/verification`).

The task list is "## DNS" in
`crm/ideas/rust-engines-review-fable-20261118.md` (Rust first, then in
order), with the round-3 header rules.

## Done

Rounds 1-2: see git log (nine inputs with whole-step theorems; Tick written
in Rust, not wired).

Round 3:
- Merged main 4d4f8eb6c6 (no DNS file changed on main).
- Rust first:
  1. Sizing. `new` no longer asks `L >= max_retained`. It asks
     `max_retained <= L + 2 * work_limit`. Fable's bound
     `max_retained / (2W + 1)` is unsound: a lookup's reservation is
     `2 * remaining + 1`, and sends, opens and server removals spend work,
     so a lookup can hold a single credit. The provable bound is "each
     lookup holds at least one credit and admission needs `2W + 1` free",
     so at most `max_retained - 2W` lookups. Test
     `the_lookup_table_holds_every_lookup_the_credits_admit`.
     NOT done: building the engine in place. The crate forbids `unsafe`,
     has no `alloc`, and core's `Queue::new` is not `const`, so there is no
     way to construct without a by-value return. Options: a `const` empty
     queue in core plus `Dns::init(&mut self, config)`, or `alloc`.
  2. Stable slots (`src/slots.rs`, `Slots<T, N>`: rows never move, a `u16`
     order array). Lookups and the RTT cache live in slots.
     `verification/DnsEngineRust/Slots.lean` proves `slot`, `free`,
     `take_free`, `find` (first match position), `any`, `remove_at`
     (eraseIdx of the live list, order stays a permutation) and `new`.
  3. `Output::Query` carries the lookup's slot, not the question;
     `Dns::question(slot)` reads it (`question_spec`). NOT done: names out
     of `Input::Lookup` (the request still carries its 256-octet name).
  4. Per-server send counters (`udp_sends`, `tcp_sends`); `RowOk` ties them
     to the log (`sendsTo`).
  5. `Rel` now reads lookups through the slots (`live`), the RTT cache
     (`rtts`), `preferred` and `removed` through `pendView` (no longer
     pinned in `RowOk`), and the output queue with each query's question
     from its slot (`outView rows`), with `QueryLive` (a queued query names
     a live slot). Still the spec's empty values: `zones`, `asked`,
     `nextHandle` (no server-side Rust) and a lookup's `aliases`,
     `aliasesAt`, `seen` (no CNAME-chase Rust).
- All nine step theorems, `step_refines`, `holds_spec`, `new_starts`
  re-proved; new `new_initial` (spec `Initial` under `Admitted`),
  `question_spec`. `step_refines` still covers 9 of the 15 spec inputs
  (no Message, Malformed, Answer, ReplaceZones, ReduceUdp, Tick).
- `CLOCK_LIMIT` is 2^62 (a clock, a wait and an RTT-based delay sum
  without overflow).

## Open, in the order to do them

1. Before Tick, strengthen `Rel` for `finish`'s `clearQueries`: (a) every
   queued `Query { route, id, slot }` has an attempt with that route and ID
   in the lookup in `slot`; (b) the (route, id) keys of all live attempts
   are distinct (FreshAttempt). With (a)+(b), dropping by `QueryFor(slot)`
   is the spec's filter by the lookup's attempts. Both are preserved by
   the nine steps (lose drops the queries and attempts of one key; begin
   adds a row with no attempts).
2. Tick (`tick.rs`, still `pub(crate)`): `finish_spec`, `advance_spec`
   (expire loop, positions shift on removal), one case per `ServiceOne`
   constructor, `record_spec`, `rotate_spec`, `close_idle_spec`; the clock
   bound `now + elapsed < CLOCK_LIMIT` as a named hypothesis on Tick. Then
   add `Input::Tick` and its case in `step_refines`. Per-row plan from the
   round-2 notes still holds; `eligible` is now one counter read.
   `fresh` and `PortTaken` still scan L*A attempts per send.
3. Reply side of Message (needs RTT updates through `recordRtt`; the
   `Rtt` slots are in place), ReduceUdp, server side (ReplaceZones,
   questions, Answer, Malformed), closing shape (all inputs,
   Wake on `TimerTable`, Machines lift), layers.
4. Witness runs and the benchmark at L = 255, A = 128, S = 4 (send,
   reply, tick with N idle lookups, expiry of k lookups) with `size_of`
   for `Pending`, `Output`, `Input`, `Dns`. The bench never ticks yet.

Spec decision 6 (one draw slot: one query per (entropy, tick) pair across
all lookups) is reported, not changed.

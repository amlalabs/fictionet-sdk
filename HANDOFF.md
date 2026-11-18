# DNS engine lane: handoff

Branch `rebuild/engine-dns`, worktree `.fictionet-comp-work/engine-dns`.
Target dir `.fictionet-comp-work/engine-dns-target`. Helper scripts there:
`cargo.sh` (cargo, 12G cap), `aeneas.sh` (`cargo xtask aeneas` with the
gate's pinned Aeneas from `cand6j-env.sh`), `lake.sh` (full `lake build
--wfail` under slot-b), `goals.sh <module>` (one module, errors and goals).

## Done

Round 1 (4780d7a1e8, 3f8f5bee04): see git log. Inputs Lookup, PartialRead,
Established, Closed, ConnectFailed, AbortConnection, ServerIdlePolicy,
Entropy, Drain, each with its `*_step` theorem; `step_refines`,
`new_starts`, `holds_spec`, `demo_run`.

Round 2:
- Merged main 769771ef41 (2e24afec1f). No DNS spec file changed on main;
  the DNS verification built unchanged after the merge.
- Rust (`engines/dns/src`):
  - `Config<P, X>` now carries every spec `Config` field the client side
    reads: `udp_minimum`, `no_history`, `retry_limit`, `tcp_wait`,
    `server_idle`, `sources` (P rows), `excluded` ports (X rows);
    `usable_port` (`UsablePort`), `udp_delay` (`RetryDelay` with no RTT
    sample). `Dns<L, S, A, C, Q, P, X>`.
  - `Dns::new` also refuses: `work_limit > A` (a lookup's rows hold all its
    sends), the spec ranges of udp_minimum/no_history, zero retry limit or
    tcp wait, `tcp_wait >= 2^63` (`CLOCK_LIMIT`), counts over their tables,
    and `L*A + excluded_count >= 64512` (every transmission row's source
    port and every excluded port fit the ports from 1024 up, which makes a
    fresh port always exist: the Tick proof's pigeonhole).
  - `Output::Query { route, id, question, opt }` (`queryMessage`);
    `Output::uses` is now true for a TCP query.
  - `Pending.sent: [Sent; A]`, `sent_count`: the exact `sentTo` log.
  - `table.rs`: tests `Uses`, `PortIs`, `Expired`, `OpeningTo`, `ClientTo`,
    `Transmission` (on attempts and on lookups), `FromPort`, `PortTaken`,
    `OnTcp` on lookups, `QueriesOf` (`clearQueries`).
  - `drop_outputs<K: Test<Output>>` replaces `drop_writes`; `queued_any`.
  - `lookup.rs`: `sends`, `removed`, `eligible` (`eligibleServers`),
    `in_round`, `all_in_round`, `is_next` (`NextServer`), `first_next`,
    `rotate` (`nextRound`), `record` (`sentState` for the row).
  - `tick.rs`: `Transition.tick` written in full: `advance` (`expire`,
    `finish`), `service` / `service_one` / `service_udp` / `service_tcp`
    (send, awaitEntropy, discardDraw, open, waitingOpen, exhaustedServers,
    resourceFailure), `start_open`, `send`, `touch`, `close_idle` /
    `close_if_idle`. NOT yet an input: `Dns::tick` is `pub(crate)`,
    `#[allow(dead_code)]`, called only by the tests, until its proof is
    done. Then add `Input::Tick { elapsed }` back (it was removed so that
    `step_refines` stays a theorem about every input the engine takes).
  - Tests: send with a draw, unusable/taken draws used up, deadline and
    used-up work, shared TCP open then send on the connection, idle close.
- Lean (`DnsEngineRust`):
  - `Rel` has the new `Agrees` fields, `capA`, `capS`, `ports`, `clock`
    (`now < 2^63`), `rows : RowOk` per live row (servers Nodup, attempts ≤
    sends, sends + remaining ≤ workLimit, round indices in range and
    Nodup, log indices in range, preferred none, removed 0) and `handles`
    (lookup handles Nodup). `pendView` has `sentTo`; `outView` has Query.
  - `Loops`: `drop_outputs_spec`, `queued_any_spec` (generic over the test).
  - `Connections`: `uses_spec`, `uses_test`, `filter_outView`; loss keeps
    `RowOk` and the handles.
  - `Refines`: `begin_step` proves the new row's `RowOk` and handle
    freshness; `Accepts` mirrors every check of `Dns::new`; `new_starts`.
  - `Run`: demo config with the new fields.
- Checks at commit 5d1ffba586: cargo test (13), clippy `--no-deps -D
  warnings`, fmt, `cargo xtask aeneas` and `--check`, `lake build --wfail`
  (no sorry), and `cargo xtask verify engines/dns/verification`
  (`engine-dns-target/verify-runs/1795000015729855852.json`, sdk path =
  this worktree, no theorem or translation axioms).
- Bench (release, `perf stat` instructions:u, difference of 1.1M and 0.1M
  iterations): reject 349, busy 232, churn 343 instructions per operation.
  Add a `tick` workload once Tick is an input.

## Open, in the order to do them

1. The Tick proof, then wire `Input::Tick`. Plan (per piece, each a
   theorem about the translated function, then chained):
   - `expire`/`finish`: `finish` at row `at` = spec `finish s p (.failed w)`
     with `p = pendView row`: `QueriesOf` test = clearQueries' predicate
     (needs `Transmission` test ↔ route/id equality via `same_spec`),
     `table.remove` by `HandleIs` = the spec filter (no Nodup needed), credits
     `- (2*remaining+1)`, enqueue room from retained ≤ maxRetained.
   - `advance_loop`: invariant "processed prefix kept ++ unprocessed
     suffix"; spec side is the fold over the filtered snapshot; handles
     Nodup make `filter (handle != p.handle)` remove exactly row `at`.
     Opening filter by `Expired`. `expireAsked` is identity (asked = []).
     Carry `retainedCredits ≤ maxRetained` (finish does not raise it).
   - After advance every live row has `now < deadline` and `remaining > 0`;
     carry this through `service` for the rows not yet serviced.
   - `service_one`: branch by branch onto `ServiceOne` constructors.
     `lookup` helpers ↔ spec: `eligible` ↔ `e ∈ eligibleServers` (servers
     Nodup, removed = 0, `sends` = filter length of the log), `is_next` ↔
     `NextServer` (preferred = none), `first_next < count` ↔ `∃ e, NextServer`.
     Existence of `SendShape` for await/discard: a usable port unused by
     other lookups (pigeonhole: `L*A + excluded < 64512` ports ≥ 1024) and a
     fresh ID (fewer than 65536 rows). `¬ SendAllowed` for discard: the
     loops in `udp_route`/`udp_source`/`tcp_route`/`tcp_connection` are
     exhaustive over next servers × sources (UDP route is determined by the
     source address, the server and the drawn port) or × client
     connections (TCP).
   - `record`/`rotate` ↔ `sentState`'s row update and `nextRound`
     (round stays Nodup: with preferred none, the server is not in the old
     round unless the round was complete).
   - `close_idle`: `close_if_idle` checks ↔ `idleDue` (activity + idle ≤ now
     without overflow; outstanding via `OnTcp` on lookups and
     `queued_any (Uses)`), removal by `KeyIs` = loseConnection's filters
     (outputs/lookups unchanged since the connection is idle). Connection
     keys need a Nodup invariant (Establishment gives fresh keys): add it
     to `Rel` for the loop index argument.
   - `step_refines` Tick case needs `st.now + elapsed < 2^63` (the clock
     stays below `CLOCK_LIMIT`); state it as an explicit hypothesis on the
     Tick input.
2. `Input::Message` / `Input::Malformed` (reply path and server admission).
   Its TC path sets `preferred`: then `RowOk.preferred` and the round
   capacity argument change (a preferred server may repeat in the round).
3. `Input::Answer`, `Input::ReplaceZones`.
4. `Input::ReduceUdp`.
5. Layers: codec decode/encode, TCP framing.
6. SM/Holds/Room/Wake and `Machines.Refines`/`Starts`; `wake` should use
   core's `TimerTable`.

Performance notes: `eligible` counts the send log (O(work_limit) per
server) on the service path of a due lookup only; `close_if_idle` scans the
output queue by rotation only for a connection otherwise idle. Per-server
send counts would make eligibility O(1) but need a relational `Rel` for
`sentTo`.

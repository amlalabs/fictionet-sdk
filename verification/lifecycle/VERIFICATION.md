# Connection lifecycle: what was modeled and found

This pass covers the `Connection` contract in
`src/stdlib/network/connection.rs` and one TCP connection's life in
`src/stdlib/network/tcp/engine.rs` (close, orphan, half-close, reset, unread
data). The model is under `verification/lifecycle/`, with the commands to run
it in its [README](README.md). The TCP connection's life checks clean; no
code in `tcp.rs` or `connection.rs` changed for it.

## The serving engine's model and proofs, retired

This pass also modeled the serving engine in `src/stdlib/services/serve.rs`
(`Core.tla`, four configurations) and proved its pure parts with Kani
(`kani/ServeProof.rs`). It found two bugs there, the idle clock running
under deferred work and a cancelled region handing a connection off, each
fixed with a test. The engine has since been deleted: every service runs as
a layer stack on the stream and datagram runners in
`src/stdlib/services/stack/`. `Core.tla` and its configurations went with
the code they modeled, and so did `ServeProof.rs`; git history keeps both.
Their obligations now live with the code that replaced the engine:

| Engine obligation | Where it is checked now |
| --- | --- |
| `Core.tla`'s idle, write and end rules (`IdleNeedsQuiet`, `WritableEndHeard`, `EndingTerminates`) | the stream exploration in `explore/src/stream.rs` (`cargo xtask explore stream`), over the real runner: the idle limit ends input only after the whole limit with nothing moving, nothing held and no wait for memory, the write limit gives up only after the whole limit with output held and none of it taken, every run ends, and the end goes out after every byte is written |
| Bug 1, the idle clock under deferred work | the runner's `waiting` excludes running work; `stack_harness::the_idle_clock_restarts_after_work` in `tests/it` |
| Bug 2, a cancelled region handing a connection off (`ObservedCancel`) | the stream and datagram runners return a cancel that landed while the stack ran unless the stack gave up; `stack_cancellation::a_cancelled_region_hands_no_connection_off` in `tests/it`. The stream and datagram explorations cancel the run's region at every point where every task waits, and check that the run then ends cancelled |
| `timers_are_armed_once_and_the_earliest_is_due` (`arm`, `due`) | the timer harnesses in `verification/layer/kani/mod.rs` over `layer::Timetable`, the table a driver keeps every timer of its stack in: `arm` refuses a time not later than now and leaves the table as it was, `take_due` hands out the timer due first and takes it out, and a terminal stack's table is empty |
| `charges_sum_to_the_budget_and_never_pass_its_limit` | moved to `verification/layer/kani/mod.rs`, over the same `Budget` and `Charge` |
| `connections_are_counted_up_to_the_maximum` | moved to `verification/layer-runtime/kani/admission.rs`, over `services::stack::Counted`, which port servers count connections with |
| `a_wake_is_seen_once_and_not_after_close` (`WakeHandle`) | `WakeHandle` is gone: a stack waits for something from outside as work, which the runner polls with `Jobs::poll`. That work is never polled once its owner ends: `verification/layer/tla/Children.tla` (`NoCancelledPoll`, which `Children_without_workownership.cfg` breaks, and `CancelledWorkLeaves`) and `verification/runtime/tla/JobContext.tla`, and `cancelled_work_drops_before_another_poll` in `stack/job.rs`. A Kani harness over `Jobs::poll` was tried; Kani 0.68 stops with an internal error in its intrinsics pass on the region code `Jobs::poll` reaches, so it is not kept |

## One TCP connection: `Conn.tla`

[`Conn.tla`](tla/Conn.tla) is one `TcpConnection`
from the moment `accept` or `connect` handed it out until its `Conn` is
removed: the smoltcp state, whether smoltcp still names the peer (so a RST
can go out), unread and unacknowledged bytes as booleans, the `Conn` flags
`rst`, `fin`, `shut`, `orphaned`, `retired`, `released`, the handle, membership in
`conns`, `orphans` and `time_wait`, what `hold_until_gone` keeps, the
FIN-WAIT-2 orphan timer, and `stopped`.

The connection's state now lives in `TcpLayer`
(`src/stdlib/network/tcp/engine.rs`), and the handles in `tcp.rs` reach it
only through the layer's commands and events. The model's actions map onto
both:

World admission and service limits use the public `transport::Retirement`
boundary. `GoneWatch` delegates that boundary to the same operations below;
the transport holds admission guards independently of application lifetime.
The custom transport admission test in `world/net/hosts.rs` checks refusal,
reset, and releasing the peer count at retirement without a TCP application.
The TCP factory also exposes `tcp::EndpointState` for facade readiness
queries. The default implementation delegates them to the same `TcpLayer`
operations; stopping delivers `PacketEvent::Ended` to that layer. A custom
implementation must preserve the documented retirement contract. This model
checks the standard implementation, not arbitrary replacement code.

| Model | Rust |
| --- | --- |
| `Read`, `Write`, `Shutdown` | `TcpConnection::poll_read` (credit for the child, then its data), `poll_write` (a write within the send buffer's credit), `poll_shutdown` (the child's `End`) |
| `Drop`, `ResetHandle`, `WatchReset`, `Hold` | `TcpConnection`'s `Drop` (`TcpControl::Abort` first if bytes that came up are unread, then closing the child), `reset` (`Abort`, then the drop); `GoneWatch::reset` (`Abort`) and `hold_until_gone` (`TcpControl::Hold`); the layer takes `Abort` and `Hold` only while the connection is not gone |
| `Orphan`, `AbortSocket`, `CloseIfDrained`, `Remove` | `TcpLayer::orphan` (closing a child), `abort` (which lets go of what was held), `close_if_drained`, `remove_conn` |
| `Release` | `TcpLayer::refresh` for an open child whose socket reached TIME-WAIT or closed on its own: `Conn::released`, what was held let go, `TcpNotice::Gone` |
| `PeerData`, `PeerAck`, `PeerFin`, `PeerRst` | `TcpLayer::ingress` after smoltcp's `process`: the flags it sets, `held.clear()` and `TcpNotice::Gone` on a RST or on LAST-ACK's final ACK, `close_if_drained` after every segment |
| `Timeout`, `Egress`, `TimeWaitExpires` | smoltcp's timeout (an abort), the RST going out, TIME-WAIT's expiry |
| `Housekeeping`, `ExpireOrphans`, `GivesUpDue`, `EvictTimeWait` | the orphan loop and TIME-WAIT cap of `TcpLayer::housekeeping`; `TcpLayer::expire_orphans` and `gives_up` |
| `Stop` | `Shared::stop`, which stops the layer (`TcpLayer::stop`, which lets go of what every connection held) |
| `Gone` | `poll_gone` ready: stopped, removed, `rst`, `retired` or `released`, as `TcpLayer::gone` reads it; `TcpNotice::Gone` wakes the watches |

What is checked:

- `Bookkeeping`: `orphans` and `time_wait` agree with the `orphaned` and
  `retired` flags and with `conns`; a dropped handle's live connection is an
  orphan; nothing is held or listed once removed.
- `HeldOnlyWhileCounted`, `ResetReleases`, `RetireReleases`: what
  `hold_until_gone` keeps is never kept while the connection is gone, and a
  reset by either side or retirement releases it.
- `GoneMeans`, `CountedUntilDone`: the gone watch is ready only once the
  transport is done with the connection (stopped, removed, reset, or in
  TIME-WAIT or closed), and what is held is let go only then, never when
  the handle is dropped while the connection is still closing.
- `StopCleans`: a stopped endpoint has no orphan or TIME-WAIT state, and a
  handle dropped after the stop leaves nothing.
- `FinAfterDrain`: a FIN goes only after every queued byte is acknowledged.
- `DropResetsUnread`, `DropClosesRead`: dropping the handle resets a
  connection with unread bytes and closes one without them, as the doc of
  `TcpConnection` says.
- `OrphanWatched`, `OrphanRemoved`, `HeldReleased`: once the handle is
  dropped, the gone watch is eventually ready, the connection is eventually
  removed, and what it held is eventually released, whatever the peer does.
- `GoneWhateverTheHandle`: a connection in TIME-WAIT or closed is
  eventually gone and lets go of what it held, whether or not the handle is
  ever dropped.

| Config | Generated | Distinct | Result |
| --- | ---: | ---: | --- |
| `Conn.cfg` | 2,476 | 754 | all five invariants and ten properties hold |
| `Conn_without_orphantimer.cfg` | 2,126 | 630 | `OrphanRemoved` violated: drop, the FIN acknowledged, the peer sends data forever and never closes |
| `Conn_without_resetunread.cfg` | 39 | 24 | `DropResetsUnread` violated at the first drop |
| `Conn_without_release.cfg` | 2,062 | 576 | `GoneWhateverTheHandle` violated: no release for an open handle, as before `773c5c1a3`; the socket times out and the handle keeps the item for ever |
| `Conn_without_abortreleases.cfg` | 22 | 17 | `HeldOnlyWhileCounted` violated: `abort` keeps the item, as before `2124865df`; a drop with unread bytes resets and the item stays |
| `Conn_without_countuntilgone.cfg` | 68 | 36 | `CountedUntilDone` violated: the drop lets go while the connection is in FIN-WAIT-1 |

These are the counts of the rerun at `e2858ccc4` with two workers. The
count at which TLC finds a safety violation depends on the worker count; the
runs recorded before, with four, found the same three violations at 76/40,
80/48 and 144/66.

The model described the layer before `773c5c1a3` and `2124865df` until
`45342c5f3`, which added `released` and the release rules; the
[TCP layer model](../tcp-layer/README.md) checks the same rules through the
port, with both kinds of connection and the listener. The layer's struct was
`State` when the model was written and is `TcpLayer` now; the audit at
`e2858ccc4` renamed it in the model's comments and brought the model's line
references to the current tree (`Retirement for GoneWatch` at tcp.rs 2092,
`Host::controls` at 1159 with `offer_controls` at 1456, `Shared::stop` at
1603, `Host::stop` at 1542, `TcpLayer::stop` at engine.rs 1852). Every
action still maps onto the code it names: `orphan` (engine.rs 924), `abort`
(899), `close_if_drained` (891), `remove_conn` (875), `refresh`'s release
(1979), `ingress`'s flags (1278, 1295), `expire_orphans` (1720), the orphan
loop and TIME-WAIT cap of `housekeeping` (1807, 1837), `stop` (1852),
`gone` (2363), and the `Abort` and `Hold` controls (2174, 2191).

### What `Conn.tla` leaves out

Segment validation, sequence numbers, windows, out-of-order data and
retransmission are smoltcp's: a peer event in the model is one smoltcp
accepted. Acknowledgements are whole, so a peer that acknowledges a byte at
a time, or holds a zero window and answers every probe, is not in the model;
its orphan would wait as a Linux orphan does in the same case. The handshake,
the listener's backlog and SYN cookies are outside (they are
`verification/tcp-port-zero/` and `verification/mptcp/Listener.tla`'s).
Data arriving for an orphan in FIN-WAIT-2 is buffered and acknowledged until
the orphan timer removes the connection; Linux resets such a connection. The
model keeps the code's behavior.

Read against the code at `e2858ccc4`, the model also folds away these,
none of which a property of the model can see:

- `TcpNotice::Gone` is an event in the code and a predicate (`Gone`) in the
  model. The code can say it twice for one child: `abort` says it again when
  `orphan` finds unread bytes in a connection already gone, `AbortPeers` and
  `StreamCommand::Reset` call `abort` without the `gone` check, and the
  `refresh` that runs after `stop` marks every open child `released` and says
  it once more (the model's `Release` needs `~stopped`). The one consumer,
  `Routes::route` (tcp.rs 1345), wakes the watches of that id, so a second
  notice does nothing.
- The handle's drop sends `TcpControl::Abort` and then closes the child;
  `orphan` on the aborted socket still sets `Conn::shut` and calls
  `close_if_drained`, a no-op on a closed socket. The model's abort branch
  leaves `shut` as it was. Nothing reads `shut` after a reset.
- A drop with bytes unread only at the handle, on a connection that timed
  out and was released, sends an `Abort` the layer refuses as gone; `rst`
  stays false in the code where the model's `Drop` sets it. No RST can go
  out either way: the socket forgot the peer when its own RST went.
- A `Hold` or `Abort` the transport refuses (`Admit::Blocked`) waits in
  `Host::controls` and is offered again by `pump`; the model takes every
  control at once. While a `Hold` waits there, its item is kept although the
  connection may have become gone, until the next `pump` offers it and the
  layer drops it; `Shared::stop` drops the queue.
- smoltcp's timeout fires only while the socket `waits_for_answer`: in
  FIN-WAIT-1, CLOSING and LAST-ACK always, in ESTABLISHED and CLOSE-WAIT with
  bytes to send or keepalives on, in FIN-WAIT-2 only with keepalives on. The
  model's `Timeout` takes a live handle to have keepalives on, the default,
  so `WF(Timeout)` makes an idle ESTABLISHED connection with a live handle
  time out eventually. The liveness properties start from a dropped handle
  or from TIME-WAIT/CLOSED, where that disjunct plays no part.

## Connection contract

`connection.rs` holds traits, the `ConnError` mapping and the `ConnInfo`
a stack factory is given; it has no state of its own. Its contract is what
`Conn.tla`'s reads and writes and the stream runner's model assume: `Ok(0)`
on read is the peer's half-close, `poll_gone` is ready on a reset, and a
write after shutdown fails.

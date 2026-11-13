# Literal TCP port zero verification

The Rust explorations run with `cargo xtask explore tcp-port-zero`.
They call the production socket, TCP layer and host preparation code.
The socket and wire Kani harnesses remain beside this document.

## Socket lifecycle

[`tcp_port_zero_socket.rs`](../../explore/src/tcp_port_zero_socket.rs)
explores the socket's whole closed graph over ports zero, one and 65535,
specific and wildcard listeners, and active opens. Packets pass through
the real parser, admission and processing paths. Handshake, reset, close,
abort and TIME-WAIT expiry exercise the eleven TCP states. As in the closed
model, a socket that is not open listens or connects again on any
endpoint, any number of times, and a listener a reset restored takes
another passive handshake. Each connection starts from the same initial
sequence numbers, and time moves a millisecond on every move, so the
graph closes without a depth cutoff.

| Former property | Rust check |
| --- | --- |
| `TypeOK` | Typed choices and socket state, with the expected phase checked after each action. |
| `ListenerProvenance` | The actual retained listener equals the requested specific or wildcard listener while listening; active origins retain no passive listener. Admission also checks wildcard addresses and reuse. |
| `ConnectionIdentity` | Live connections retain the local and remote endpoints requested by the caller or accepted from the passive SYN. |
| `Admission` | Every reached state checks the public admission method over the finite endpoint and control domain, independently of the socket's stored listener. |
| `PassiveResetRestores` | A valid handshake reset restores the passive listener, including port zero. |
| `ActiveResetCloses` | A valid reset closes an active open. |

The former nonzero-reset configuration enables a mutation behind the
`explore` feature in the production socket's reset guard. It requires a
nonzero listener port before restoring the listener after a handshake reset.
The same check must reject it specifically for `PassiveResetRestores`.
There were no configurations whose names contained `_without_` in this area.

## Port ownership and preparation

[`tcp_port_zero_binding.rs`](../../explore/src/tcp_port_zero_binding.rs)
drives the real `TcpLayer` through its command API. Its read-only
`bindings()` projection exposes owners, reservation counts and the cursor;
the projection is combined with the fixed-time command environment in its
state key.

| Former property | Rust check |
| --- | --- |
| `AllocationTypes` | Typed commands and endpoints; the actual allocator cursor remains in the ephemeral range. |
| `ReservationConservation` | Actual reservation counts equal actual listener and outgoing connection owners. |
| `ExclusiveReservation` | No listener shares a local port with an outgoing connection. |
| `EphemeralSource` | Every outgoing source belongs to the real ephemeral range. |
| `AvailableMeansAllocatable` | A connect selects the first free candidate in the real cyclic range, or refuses when none is free. |
| `LiteralDestination` | The resulting outgoing connection retains the destination requested by the caller, including zero. |
| `PreparationTypes` | Typed declarations, preparation results and listener ownership. |
| `ListenerOwnership` | Installed services and temporary preparations own their actual listeners. |
| `NoPrematurePublish` | Preparing a declaration does not publish its service before commit. |
| `RejectedReleasesListeners` | A rejected preparation releases temporary listeners and preserves installed services. |

The allocation environment supplies seven commands, starting at either end
of the real ephemeral range, over ports zero, one, 49152 and 65535.
It includes listener release, actual outgoing connection removal, occupied
ports, wraparound and literal destinations. This is a finite environment,
not an explorer depth cutoff or a compressed production allocator.
The separate cursor-selection step makes eight search edges. Seven allocator
commands reach the former allocation run's reported depth of seven, without
claiming closure of the much larger production allocator graph.

A separate exhaustion exploration fills all 16,384 ephemeral ports using
real listener commands, checks refused connects, then frees each boundary
port and checks successful allocation. Preparation starts, as the model
did, with no services, and makes four installations one after another on
the same machine: each is any declaration sequence of length one through
three over the four ports, or a retry of a rejected one's fresh ports.
Every installed subset is reached, and every declaration is tried after
it, rejected or committed. A transparent
TCP layer wrapper observes actual listener ownership. Public preparation
and commit callbacks observe whether publication precedes completion and
whether rejection releases temporary listeners on the same live machine.
The actual installed service set is queried through `Handle::tcp_served`
after each operation. Inside synchronous `add_host`, the network lock
makes the service map unavailable to public observers: the intermediate
publication check observes commit callbacks, while service-map equality
is checked at the API boundary. Routes and real peer traffic are outside
this exploration.
The public host API does not expose separate prepare and publish operations,
so a caller cannot write a control that publishes half a host through that
API. No such control is claimed.

## State identity and scope

The socket key reads `Socket::empty_state`, available with the `explore`
feature. It includes the actual listener and connection tuple, sequence and
window state, receive FIN, retransmission and delayed ACK timers, RTT
estimator, congestion controller, settings and option state. The projection
asserts that packet storage and reassembly are empty and that timestamp
and segment callbacks are absent. This environment never registers wakers,
enqueues payload, installs callbacks or changes its unlimited budget and
pool. Buffer capacities are retained, while empty allocation identity is
irrelevant to its future calls. This projection is not a general socket
snapshot for payload workloads. The mutation setting is retained too. The
context's address, MTU and initial sequence function are fixed for every
state; its only changing value is the time.

Every instant the socket holds is read relative to now: its timers, its RTT
sample, the peer's last timestamp and its delayed ACK. The socket compares
its instants only with each other and with the time it is given, so a shift
of time changes nothing it does. The challenge ACK limit is only compared
with now, so one at or before now reads as now. Keep-alive and the zero
window probe arm at the instant zero to mean "at once"; the projection
asserts that keep-alive is off, and the probe needs payload.

The remaining socket key fields are the current requested bindings, origin,
the peer's sequence number and the acknowledgement it sends, the expected
phase, and whether the socket closed before its SYN was acknowledged.
While no connection is open these are reset to their initial values, as
the next connection starts them again. No input path and no absolute time
is in the socket key, so equal keys merge different histories, including
a listener restored by a reset with the listener it was. A test checks
that those two step alike under every choice.

The allocation key retains actual bindings and deadline, the fixed entropy
selection, a command counter and whether the last command released a
listener. That last field determines the exhaustion environment's next
choices. It retains no command history. Listener insertion orders merge
before a subsequent successful connection to literal port zero; a test
checks that shared successor as well as the equal keys.

This allocation equivalence is restricted to commands at drained driver
boundaries, with unlimited budget, fixed time, no incoming packets, no
listener callbacks and no payload. Outputs are consumed without inspecting
their bytes. Child handles are used only to remove the connection owning
their local port, so their internal slot identities do not distinguish
future allocation choices. Socket sequence numbers, packet identification,
empty storage capacity and cookie secrets cannot affect port ownership in
this environment. Advancing time, delivering packets, constraining budget,
or observing outgoing bytes would require a richer key. The entropy branch
is nevertheless retained because it determines the initial cursor and
sequence source.

Preparation likewise keys the current observed ownership, declaration and
publication state, the lab state and how many installations are left,
rather than the path of earlier requests. Calls finish synchronously
before another choice, and installed sharing callbacks always refuse
subsequent sharing. There are no arriving connections or packets. The
allocation clock stays at zero.

These are safety checks. Like the model, they make no liveness claim, and
they do not establish arbitrary payload behavior, every traffic sequence
or behavior against real peers.
The search must finish with its expected verdict; reaching its state or
depth ceiling fails the command. The finite environments replace abstract
model closure with checks on executable code, so their bounds matter.

## Removed model correspondence and bounds

The two removed modules and all four configurations were read from the
parent of the commit that replaced them. They remain deleted. Their exact
finite domains and completed historical runs were:

| Configuration | Domain and enabled checks | Generated | Distinct | Depth |
| --- | --- | ---: | ---: | ---: |
| `Socket.cfg` | Ports `{0, 1, 65535}`, two addresses, nine listeners including wildcard addresses, 36 connection tuples, eleven phases; `OptionReset = TRUE`; four invariants and both reset action properties. | 18,192 | 1,072 | 7 |
| `Socket_nonzero_reset.cfg` | Same domain, `OptionReset = FALSE`, only `PassiveResetRestores`; expected violation after listen on zero, SYN, reset. | 323 | 273 | The counterexample has three actions. |
| `Binding_allocation.cfg` | Ports `{0, 1, 49152, 65535}`, ephemeral ring `<<49152, 65535>>`, both starting cursors; five allocation invariants and `LiteralDestination`. | 1,506 | 288 | 7 |
| `Binding_preparation.cfg` | The same ports and ring; all declaration sequences of lengths one through three, persistent installed services, four preparation invariants. | 233,258 | 9,986 | 14 |

The successful runs closed their graphs with empty queues, without depth
cutoffs or state constraints. The reset control counts above are the
historical single-worker run. Neither socket configuration imposed fairness
or claimed liveness, and both disabled deadlock checking.

`Socket.tla`'s `phase`, `listener` and `tuple` map to the real socket's
`state`, `listen_endpoint` and `tuple`, now read directly in its structural
key. Its independent `origin` and `requested` map to the exploration's
origin and requested endpoint fields. `Listen` and `Connect` map to
`Choice::Open`; `PassiveSyn` and `ActiveSyn` to `Choice::Syn`;
`ReceiveAck`, `ReceiveFin` and `ReceiveReset` to `Ack`, `Fin` and `Reset`;
`Close`, `Abort` and `Expire` to the corresponding choices. Reset dispatch
is performed immediately inside an action. `Listen` and `Connect` are
offered again whenever the socket is closed or in TIME-WAIT, as the
model's `~Open` guard offers them, so rebinding after every close and
repeated passive handshakes after a reset are in the graph. The table
above maps every invariant and action property, including the one
negative configuration.

Like the model's, the socket graph is closed: the search ends because
every state it reaches was reached before, not at a depth. Two of the
model's actions have no separate Rust step. Reset dispatch happens inside
the action that queues it, and the model's ACK and close actions that
leave the phase unchanged are not offered. The Rust exploration instead
checks actual packet parsing, sequence validation and dispatch for empty
packets with fixed initial sequence numbers and 64-byte buffers.

In `Binding.tla`, `listening`, `clients`, `reserved` and `cursor` map to
`Bindings::listeners`, `clients`, `reservations` and `next_port`.
`Listen`, `DropListener`, `Connect` and `RemoveClient` map to production
listen, unlisten, connect and child-close commands. The real allocator has
16,384 ephemeral ports; seven commands plus separate full-range exhaustion
replace closure over the model's two-port ring. `installed`, `held`,
`pending`, `request`, `position`, `phase` and `before` map to service and
listener observations, preparation callbacks and the current declaration
sequence. `Begin`, `Prepare`, `Commit` and `Finish` run inside synchronous
host installation, one after another on the same machine, as the model's
`Begin` follows `Finish`. Four installations reach every installed subset
and try every declaration sequence after it; intermediate publication is
observed through callbacks rather than separate environment steps. No
negative binding configuration existed.

## Kani

[`SocketProof.rs`](SocketProof.rs) calls the production socket for every
pair of 16-bit ports and both origins, with fixed sequence numbers and
64-byte buffers. [`Wire.rs`](Wire.rs) checks minimum-segment round trips
and checksums, and port renaming on arbitrary 24-byte segments. Each has
a negative control. These harnesses do not cover arbitrary payload sizes
or arbitrary addresses.

Each harness is attempted once with a 60-second deadline and a 4 GiB cap:

```text
cargo xtask kani --memory-gib 4 --timeout-secs 60 smoltcp tests <harness>
```

The deadline includes Kani compilation and verification, after the xtask
build and slot acquisition. A timeout or memory-limit termination has no
verdict. The controls must fail on the assertion for their named property;
an unrelated error does not count as a successful control.

All Cargo commands use the lane's target directory and TMPDIR, eight build
jobs, and `systemd-run --user --scope -p MemoryMax=16G`. The Kani runner
places its child in a separate 4 GiB scope with swap disabled.

| Harness | Unwind | This run |
| --- | ---: | --- |
| `wire::tcp::port_proofs::every_port_pair_roundtrips_and_checksums_are_required` | 13 | Passed; verification 16.20 s, compilation 8.55 s. |
| `wire::tcp::port_proofs::every_port_pair_without_a_single_bit_flip` | 13 | Expected corruption assertion failed; verification 9.26 s. |
| `wire::tcp::port_proofs::renaming_ports_preserves_packet_validation` | 15 | No verdict at 60 s. |
| `wire::tcp::port_proofs::renaming_ports_without_the_checksum_refilled` | 15 | No verdict at 60 s; control remains open. |
| `socket::tcp::test::handshake_reset_preserves_only_passive_listeners` | 17 | No verdict at 60 s. |
| `socket::tcp::test::handshake_reset_without_port_zero_listeners` | 17 | No verdict at 60 s; control remains open. |

The native socket exploration independently covers its finite port domain
and rejects the wrong production reset guard. It does not replace the open Kani
claim over every pair of 16-bit ports. No Kani budget was raised and no
harness was retried.

## Validation and removed files

With the state keys above, `cargo xtask explore tcp-port-zero` completed
with the following results on November 13, 2026. It runs the test
profile; the search ceilings are one million states and 100,000 choices
per path. None reached a ceiling.

| Exploration | States | Transitions | Time | Verdict |
| --- | ---: | ---: | ---: | --- |
| Allocation, seven commands | 207,263 | 626,164 | 15.0 s | Holds |
| Full ephemeral range | 27 | 32 | 0.461 s | Holds |
| Host preparation, four installations | 4,062 | 229,444 | 182 s | Holds |
| Socket lifecycle, closed graph, key audited | 4,105 | 286,704 | 313 s | Holds |
| Nonzero reset guard control | 1,297 | 59,066 | 20.0 s | Expected `PassiveResetRestores` violation |

Every exploration now has more transitions than states: paths that reach
the same state share its successors. Before the keys read state, each
had one transition fewer than its states, an enumeration of scripts. The
allocation count grew because it now runs seven commands instead of four.
The socket graph closed with 4,105 states against the model's 1,072:
the Rust states hold the real sequence numbers, timers and dispatch the
model abstracted. The socket exploration runs with `audit`, which replays
every state that merged with a kept one and requires the same choices,
and the same key and verdicts after each of them.

Host preparation reaches 4,062 states against the model's 9,986 because
one Rust step is a whole installation, where the model took one step to
begin, one per declaration prepared, one to commit and one to finish.
Every model state lies within three installations: at most two build any
installed set, since one installs up to three ports, and the third is
the one under way, whose steps the callbacks observe. The Rust
exploration runs four, so it reaches past the model's depth of 14.
The control's path is a specific listener on port zero, a passive SYN,
then a reset. Counts and timings describe this run; tests assert behavior
and verdicts, not these numbers.

The replacement removes `Socket.tla`, `Binding.tla`, `Socket.cfg`,
`Socket_nonzero_reset.cfg`, `Binding_allocation.cfg` and
`Binding_preparation.cfg`. No trace emitter or xtask subcommand belonged
only to these models. Kani sources remain. No real peers were run.

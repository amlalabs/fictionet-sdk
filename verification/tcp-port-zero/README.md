# Literal TCP port zero verification

The Rust explorations run with `cargo xtask explore tcp-port-zero`.
They call the production socket, TCP layer and host preparation code.
The socket and wire Kani harnesses remain beside this document.

## Socket lifecycle

[`tcp_port_zero_socket.rs`](../../explore/src/tcp_port_zero_socket.rs)
explores finite connection episodes with ports zero, one and 65535,
specific and wildcard listeners, and active opens. Packets pass through
the real parser, admission and processing paths. Handshake, reset, close,
abort, TIME-WAIT expiry and socket reuse exercise the eleven TCP states.

| Former property | Rust check |
| --- | --- |
| `TypeOK` | Typed choices and socket state, with the expected phase checked after each action. |
| `ListenerProvenance` | Admission is checked against the listener requested by the caller, including wildcard addresses and reuse. Active opens admit only their connection tuple. |
| `ConnectionIdentity` | Live connections retain the local and remote endpoints requested by the caller or accepted from the passive SYN. |
| `Admission` | Every reached state checks the public admission method over the finite endpoint and control domain, independently of the socket's stored listener. |
| `PassiveResetRestores` | A valid handshake reset restores the passive listener, including port zero. |
| `ActiveResetCloses` | A valid reset closes an active open. |

The former nonzero-reset configuration is a Rust adapter that closes a
passive listener on port zero after reset through the public socket API.
The same check must reject it specifically for `PassiveResetRestores`.
There were no configurations whose names contained `_without_` in this area.

## Port ownership and preparation

[`tcp_port_zero_binding.rs`](../../explore/src/tcp_port_zero_binding.rs)
drives the real `TcpLayer` through its command API. Its read-only
`bindings()` projection exposes owners, reservation counts and the cursor;
the projection is not used alone as a state key.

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

The allocation environment supplies four commands, starting at either end
of the real ephemeral range, over ports zero, one, 49152 and 65535.
It includes listener release, actual outgoing connection removal, occupied
ports, wraparound and literal destinations. This is a finite environment,
not an explorer depth cutoff or a compressed production allocator.

A separate exhaustion exploration fills all 16,384 ephemeral ports using
real listener commands, checks refused connects, then frees each boundary
port and checks successful allocation. Preparation explores each of the
16 installed subsets and every declaration sequence of length one through
three over the four ports, followed by a retry after rejection. A transparent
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

The private socket and driver types do not expose complete structural
equality. Keys retain the complete typed replay history as well as observed
production state. Identical histories from the fixed initial state encode
identical private buffers, timers, queues and entropy; different histories
are never merged merely because their endpoints agree. This deliberately
keeps more states than a structural key. The allocation clock stays at
zero; socket time is advanced only by the explicit expiry action.

These are bounded safety checks. They do not establish liveness, arbitrary
payload behavior, every traffic sequence or behavior against real peers.
The search must finish with its expected verdict; reaching its state or
depth ceiling fails the command. The finite environments replace abstract
model closure with checks on executable code, so their bounds matter.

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
and rejects the wrong reset adapter. It does not replace the open Kani
claim over every pair of 16-bit ports. No Kani budget was raised and no
harness was retried.

## Validation and removed files

`cargo xtask explore tcp-port-zero` completed with the following results.
It runs the test profile; the search ceilings are one million states and
100,000 choices per path. None reached a ceiling.

| Exploration | States | Transitions | Time | Verdict |
| --- | ---: | ---: | ---: | --- |
| Allocation | 15,767 | 15,766 | 0.590 s | Holds |
| Full ephemeral range | 33 | 32 | 1.52 s | Holds |
| Host preparation | 2,577 | 2,576 | 2.61 s | Holds |
| Socket lifecycle | 15,265 | 15,264 | 1.51 s | Holds |
| Nonzero reset control | 6,595 | 6,595 | 0.750 s | Expected `PassiveResetRestores` violation |

The control's path is a specific listener on port zero, a passive SYN,
then a reset. Counts and timings describe this run; tests assert behavior
and verdicts, not these numbers.

The five exploration tests pass, as do 277 existing socket tests, 22 wire
tests and 11 xtask tests. The socket suite retains its two preexisting
ignored RFC checks. Clippy passes with warnings denied and all targets
for `fictionet-explore`, `fictionet`, `smoltcp` and `xtask`.
Scoped rustfmt passes. Workspace-wide rustfmt reports an existing issue
in `tests/support/web_fixture.rs`, which this change does not touch.
Documentation builds for all four crates, with existing link warnings
outside the new code.

The replacement removes `Socket.tla`, `Binding.tla`, `Socket.cfg`,
`Socket_nonzero_reset.cfg`, `Binding_allocation.cfg` and
`Binding_preparation.cfg`. No trace emitter or xtask subcommand belonged
only to these models. Kani sources remain. No real peers were run.

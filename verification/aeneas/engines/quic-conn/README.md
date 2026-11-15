# QUIC connection

The connection packet machinery and the phase proofs are implemented. The TLS
integration is unfinished: `engines/src/tls.rs` accepts and emits TLS records,
keeps traffic secrets private, and has no raw handshake interface. RFC 9001
sections 4.1 and 8 require raw handshake messages, traffic secrets, and the
transport parameters extension. No record adapter or second TLS implementation
has been added. The TLS neighbor defined here cannot yet be wired to that engine.

There were no previous connection files to delete. No deletion commit was made.
The existing recovery crate was added as a dependency. Cargo also synchronized
the lock entry for the already declared DNS and Modbus test dependencies.
No protocol parser, other engine implementation, script, or registry was changed.

`Connection<B, A, H>` has three packet number spaces. The world supplies the byte
buffers, the packet AEAD and the hash implementation. Its initial key schedule
uses those generic primitives. The world chooses the connection identifiers;
the connection never replaces them. It retains bounded CRYPTO receive buffers,
bounded unacknowledged writes, and a bounded sent packet table. Outputs are
derived from these tables and flags, without an output queue. TLS and recovery
are separate machines, owned and connected by the world.

The implementations are:

| Neighbor | Input implementation | Output implementation |
| --- | --- | --- |
| UDP | `SM<Network<B>>` | `Source<Datagram<B>>` |
| TLS | `SM<Handshake<B, H>>` | `Source<HandshakeEvent<B>>` |
| Application | `SM<Command>` | `Source<Event>` |
| Recovery | `SM<fictionet_quic::recovery::Output>` | `Source<fictionet_quic::recovery::Input>` |

Every input stream is drained. Writes consume previously granted credit;
exceeding credit closes the connection. Receive bytes are released only within
read credit. Malformed or unauthenticated packets are dropped and counted.
Authenticated protocol errors enter closing. Closing and draining have one
deadline; entering draining preserves an existing closing deadline. Draining
and closed connections emit no datagrams. Close packets bypass congestion and
sent-record capacity, while still respecting the server amplification limit.

Public Rust names added under `fictionet_engines::quic_conn`:

- `Connection`, with `new`, `state`, and `dropped`.
- `Settings`, with `role`, `local_id`, `peer_id`, `initial_id`, `send_capacity`,
  `sent_capacity`, and `closing_period`.
- `State`: `Handshaking`, `Active`, `Confirmed`, `Closing`, `Draining`, `Closed`.
- `Error`: `Capacity`, `Encoding`, `Protection`, `Protocol`, `CryptoBuffer`,
  `Credit`, `Keys`, `Exhausted`.
- `Network`: `Datagram(B)` and `Buffer(B)`.
- `Datagram`, with `bytes` and `length`.
- `Handshake`: `Secrets { space, read, write }`, `Write { space, bytes }`,
  `Read { space, more }`, `Buffer(B)`, `Complete`, and `Alert(u8)`.
- `HandshakeEvent`: `Writable { space, more }` and
  `Crypto { space, offset, bytes, length }`.
- `Command`: `Close { error }`.
- `Event`: `Established` and `Closed { error }`.
- `Role` and `Space` are reexports of existing recovery types.
- The module `quic_conn` is the only addition to the engine crate root.

The implementation currently supports version one with the 16-byte-key,
32-byte-hash QUIC cipher suite, eight-byte identifiers, and fixed 1200-byte
outgoing datagrams. The receive capacities bound lifetime CRYPTO offsets per
space. Packet numbers are reserved before encryption, including failed
encryption, and never reset on key installation or discard. The encryption
usage limit is checked separately. Overlap preserves the first received byte.

The specification follows RFC 9000 sections 8.1, 10.2, 12.3, 12.5 and 19.6,
and RFC 9001 section 4.1. A client moves from handshaking to active after TLS
completion, then to confirmed on HANDSHAKE_DONE. A server completes directly
to confirmed. A local close enters closing; a peer close enters draining;
expiration of either period enters closed. Closed is permanent. Irrelevant
phase signals leave the phase unchanged. The specification also gives separate
relations for packet reservation, first-byte-preserving insertion, contiguous
CRYPTO delivery, read credit, key installation, and amplification-limited
transmission. Frame permissions distinguish connection close and handshake
confirmation at the application encryption level.

Theorems checked on `QuicState.lean`, generated from the actual Rust `state.rs`:

- Every phase transition terminates and follows an allowed specification edge.
- Arbitrary finite phase histories refine specification histories.
- The send and delivery gates match the specified phases.
- Draining is silent, and closed is permanent.
- Every packet number reservation terminates, advances exactly once, or refuses
  an exhausted space without wrapping.
- Reservations refine the RFC packet-number bound and successor relation.
- Arbitrary finite histories of reservations are strictly increasing and never
  reuse a number, as long as the allocator cursor is threaded through the run.
- The packet-number-reuse control violates the independent trace property.
- An overlapping byte keeps its first value; a new byte keeps its input value.
- Successful byte delivery requires presence and room and advances one offset.

Not proved:

- Refinement of the complete `Connection` input/output implementations to
  `MachineStep`, including buffer ownership, table bounds, and termination.
- The complete engine's `NoNumberReuse` property connecting actual encrypted
  datagrams to reservation histories.
- The complete engine's `CryptoDelivery` property for arbitrary packet traces,
  including reassembly, read credit, parsing and cryptographic authentication.
- The recovery exchange, congestion accounting, amplification limit, and
  close deadline against arbitrary recovery and clock traces.
- Cryptographic primitive correctness or arbitrary buffer implementation laws.
- End-to-end TLS handshake, transport parameter negotiation, and interoperability
  with an independent QUIC endpoint.
- Performance bounds or benchmark measurements.

The full connection passes Charon extraction. The first Aeneas attempt rejected
returns in nested loops; the relevant loops were rewritten. The next attempt
failed on the imported codec layout trait's generic associated type:

```text
[Error] Unimplemented
Source: 'codec/src/layout.rs', lines 32:0-32:16
Compiler source: symbolic/SymbolicToPureTypes.ml, line 392
```

Only the successful state translation is checked in. The larger extraction and
failed translation output remain ignored build artifacts. There are no assumed
theorems or unfinished proofs in the checked proof target. The specification's
`NoNumberReuse`, `CryptoDelivery`, and `MachineStep` remain explicit targets for
the complete connection proof.

Reproduce the checked translation from the repository root:

```sh
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-quic-conn-target
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G /home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon rustc --preset=aeneas --error-on-warnings --start-from crate::transition --start-from crate::sending --start-from crate::receiving --start-from crate::reserve --start-from crate::accept_byte --start-from crate::deliver --dest-file verification/aeneas/engines/quic-conn/.lake/quic_state.llbc -- --crate-name quic_state --crate-type lib --edition=2024 engines/src/quic-conn/state.rs
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G /home/souvik/tools/aeneas/bin/aeneas -backend lean -no-progress-bar -warnings-as-errors -abort-on-error -dest verification/aeneas/engines/quic-conn verification/aeneas/engines/quic-conn/.lake/quic_state.llbc
```

The ten Rust properties cover protected CRYPTO under loss, duplication and
reordering; packet-number exhaustion and the actual packet-protection reuse
control; overlap and read credit; over-credit writes and excessive offsets;
invalid tags; close/drain behavior; closing under congestion; and credit
restoration using the existing real recovery implementation, and CRYPTO
retransmission on a probe outside the congestion window. The plan names no
independent endpoint for this connection property. No QUIC endpoint
interoperability was run.

Remaining implementation work includes the raw TLS boundary and QUIC transport
parameters, key updates and negotiated ACK-delay handling. Retry, version
negotiation, connection identifier management, stream frames and path management
are not implemented here. Unrecognized frames currently close the connection.
The closing period is supplied by the world and must cover three current probe
timeouts; this relationship is not enforced by the connection.

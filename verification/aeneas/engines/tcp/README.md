# TCP engine and proof boundary

The engine has two neighbors. Its implementations are `SM<Segment<B>>`,
`SM<Command<B>>`, `Source<Segment<B>>` and `Source<Event<B>>` for
`Tcp<B, R, S>`, with `B: AsRef<[u8]> + From<Vec<u8>>`, `R: Source<u64>`
and `S: TcpSocket`. The socket defaults to the vendored smoltcp socket.
The random source supplies a fresh seed when a socket is created. Segments
are complete, reassembled IPv4 or IPv6 packets. Time is in microseconds;
the smoltcp clock saturates at its signed representation limit.

The address-pair table holds each new SYN until an application decision or
the pending deadline. Acceptance creates and listens on a smoltcp socket
and feeds it the original SYN. Acceptance alone does not count a completed
handshake. Pending requests and unfinished sockets count as half-open.
The inbound connection limit includes terminal entries until their last
application event and network reply are consumed. Local opens are unlimited.
Names are never reused, including after exhaustion of the name space.

The table generates application events and dispatched packets on demand,
with independent round-robin cursors. A single immediate-reply slot stops
network pulls until drained. Injection treats the supplied segment as an
arrival on its named connection; it is dropped and counted when that reply
slot is occupied. The retained SYN can be accepted while the slot is full:
processing a validated initial SYN in LISTEN does not require an immediate
reply. Ordinary socket dispatch generates its SYN-ACK later.

Send and receive buffers belong to each socket. Outstanding write credit
plus the socket's send queue cannot exceed its send capacity. Writes beyond
credit reset only that connection. Read credit gates application delivery;
End follows all delivered bytes. Terminal events are emitted once. Explicit
read grants saturate, and a command for a retired name has no effect.

## Public Rust names

* Module `tcp`; types `Tcp`, `Conn`, `Endpoint`, `Segment`, `Syn`, `Settings`,
  `Limits`, `Command` and `Event`; trait `TcpSocket`.
* `Tcp::{new, dropped, completed_handshakes, half_open}` and `Settings::default`.
* `Segment::bytes`; `Syn::{local, remote, header, ttl, mss, options, options_len}`.
* `Settings::{receive_buffer, send_buffer, ttl, mss, timeout, transport}`;
  `Limits::{half_open, connections, pending_timeout, mtu}`.
* `Command::Open { local, remote, settings }`, `Accept { conn, settings }`,
  `Reject { conn }`, `Write { conn, bytes }`, `Read { conn, more }`,
  `Close { conn }`, `Reset { conn }`, `Inject { conn, segment }`.
* `Event::Request { conn, syn }`, `Established { conn, local, remote }`,
  `Writable { conn, more }`, `Data { conn, bytes }`, `End { conn }`,
  `Reset { conn }` and `Closed { conn }`.
* `TcpSocket::{new, listen, connect, state, process, dispatch, rst_reply,
  poll_at, send_capacity, send_queue, recv_queue, write, read, finished,
  close, abort, forget}`. Its documented laws require RFC transitions,
  ordered unique delivery, bounded queues and exact read/write counts.
  It is implemented directly for the existing smoltcp socket type.

## Specification

`Spec.lean` follows [RFC 9293](https://www.rfc-editor.org/rfc/rfc9293.html),
especially its sequence-space rules and event-processing sections. It names
CLOSED, LISTEN, SYN-SENT, SYN-RECEIVED, ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2,
CLOSE-WAIT, CLOSING, LAST-ACK and TIME-WAIT, plus application admission's
PENDING state. The lifecycle relation covers opening, admission, handshake,
close, simultaneous close, reset, retransmission and timeout. Segment guards
express checksum, modular sequence-window, SYN acknowledgment and FIN checks.
It separately states bounded out-of-order retention, contiguous delivery,
byte conservation, full lifecycle refinement and eventual delivery obligations.
It does not yet specify the entire table scheduler or every smoltcp algorithm.

## Proved theorems

On the actual Aeneas translation of the accounting used by the engine:

* Only the first synchronized observation can mark a completed handshake.
* The established marker is permanent.
* A grant gives exactly the additional room and preserves send capacity.
* A write succeeds exactly within credit and consumes exactly its length.
* A read succeeds exactly within credit and consumes exactly its length.
* Read grants saturate instead of wrapping.
* Pulling the immediate reply returns its packet and clears that slot.
* Establishment is announced before credit, without granting any credit.
* A notified reset cannot produce another application event.
* Exhaustion refuses name allocation without wrapping or changing the machine.

On the specification: sends require ESTABLISHED or CLOSE-WAIT; contiguous
delivery preserves byte conservation; conservation implies prefix delivery.
These specification theorems are not whole-engine delivery theorems.
The accounting theorem audit reports only Lean's standard logical axioms.
The driver theorems also name opaque declarations for imported buffers,
collections, timers, addresses and socket context operations. No equations
about those opaque operations have been added. There are no proof holes.

## Not proved

* The complete engine refines every RFC lifecycle and segment-processing rule.
* Byte conservation through smoltcp and the engine under arbitrary loss,
  reordering and duplication, including sequence-number wrap.
* Eventual delivery under fair network service and application read credit.
* Whole-table credit, admission, name uniqueness, fairness and timer invariants.
* Panic freedom of every engine path and its imported dependencies.
* A throughput or allocation bound measured by a dedicated benchmark.

## Extraction and checks

`TcpEngine.lean` translates the production constructor, both input drivers,
both output drivers and their helpers. Extraction roots are
`crate::tcp::Tcp::new`, `{impl fictionet_core::SM for crate::tcp::Tcp}` and
`{impl fictionet_core::Source for crate::tcp::Tcp}`.
The smoltcp implementation of `TcpSocket`, smoltcp itself
and ordinary collections remain opaque. Required representation types
are included, and derived ordering methods are opaque. The socket trait
is a parameter in the translated engine; smoltcp is tested as its concrete
implementation, without translating that implementation.

Charon uses preset `aeneas` and errors on warnings; Aeneas uses Lean,
errors on warnings and aborts on error. It warns that imported operations
have unknown definitions; those are explicit opaque declarations in the
translation. The crate name is `tcp_engine`. Dependencies were built with
`nightly-2026-09-17` and Charon's printed sysroot. The Charon binary is
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon`;
the Aeneas binary is `/home/souvik/tools/aeneas/bin/aeneas`.

Build the translation, specification and proofs with `lake build` here.
Run `cargo test -p fictionet-engines` from the workspace with the assigned
target directory and systemd scope. The TCP tests use a separate smoltcp
socket as the peer for both IP families. They exercise byte preservation
in both directions under finite loss, reordering and duplication, admission
and handshake counting, pressure on reassembly, credit isolation, unread
data and FIN ordering, active opens, name exhaustion and reply backpressure.

Before the first implementation commit, the stream test's transport input
was corrected to retain unpulled packets instead of discarding them when
the reply slot blocked a pull. Its byte-preservation assertion was unchanged.

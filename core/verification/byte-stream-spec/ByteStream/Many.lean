module

public import ByteStream.Service

@[expose] public section

/-!
Many streams: what crosses between a provider of many connections or
streams (TCP's connections, QUIC's streams) and the layer above it
(sockets, HTTP/3, SSH's channel users). These are types only; this file
states no rule.

Down: open and listen, and each stream's byte-stream command
(`Service.Command`) naming its slot. Up: the slot an open or listen made
(the provider names it: RFC 9293 3.9.1.1, "OPEN (...) -> local connection
name"), opened, and each stream's byte-stream event (`Service.Event`). There is no accept and no backlog here; those are the
socket layer's.

RFC 9293 3.9.1 fixes it for TCP: OPEN, active and passive, SEND, RECEIVE,
CLOSE and ABORT, and the TCP-to-user signals. RFC 9000 2.4 and 3 fix it for
QUIC. Each provider adds its own facts: TCP the socket pair, QUIC the stream
ID, which says who opened the stream and whether it is one-way (RFC 9000
2.1).

A stream's buffers come from whoever opens it: two are handed over with
`open` or `listen`, and handed back with `closed`. The provider has no
buffer pool of its own.

Type parameters are the provider's own: `Slot` the slot a command or event
names, `Endpoint` what an open or listen names (for TCP, RFC 9293 3.9.1.1's
local and foreign sockets), `Peer` what an opened stream is (for TCP, its
socket pair), `Buffer` a buffer, and `Info` the answer to STATUS.

The Rust is the crate `fictionet-interface-streams`, constructor for
constructor.
-/

namespace ByteStream.Many

/- RFC 9293 §3.9.1.1, verbatim:

  Format: OPEN (local port, remote socket, active/passive [, timeout]
  [, Diffserv field] [, security/compartment] [, local IP address] [,
  options]) -> local connection name
-/

/-- A command to the provider.
* `open`: open a stream to the endpoint, with its receive and send buffers;
  for TCP the active OPEN. The provider answers with the slot it made
  (`named`) or with the buffers back (`refused`).
* `listen`: wait for a stream to the endpoint, with its receive and send
  buffers; for TCP the passive OPEN, a record in the LISTEN state. Answered
  as `open` is.
* `stream`: a byte-stream command for the stream on the slot.
* `status`: STATUS on the slot (RFC 9293 §3.9.1.5). -/
inductive Command (Slot Endpoint Buffer : Type) where
  | «open» (endpoint : Endpoint) (receive send : Buffer)
  | listen (endpoint : Endpoint) (receive send : Buffer)
  | stream (slot : Slot) (command : Service.Command)
  | status (slot : Slot)

/-- An event from the provider.
* `named`: the answer to an `open` or `listen`: the slot the provider made
  for it, "-> local connection name" (RFC 9293 3.9.1.1). The opens and
  listens are answered in the order they were given.
* `refused`: the answer to an `open` or `listen` that made no slot, "error:
  insufficient resources" (RFC 9293 3.10.1), with its two buffers back.
* `opened`: the stream on the slot is open, a listening slot got its stream
  or an open finished, and `peer` is what it is in the provider's facts.
* `stream`: a byte-stream event of the stream on the slot. Its reset is
  `readFailed` or `failed`, its stop-sending `writeFailed`, its end `ended`.
  Its `closed` comes up as the event `closed` below, never here.
* `closed`: the stream on the slot is disposed of after `close` or `abort`,
  and its two buffers are handed back.
* `status`: the provider's answer to STATUS on the slot, `info` in its own
  facts (for TCP, RFC 9293 §3.9.1.5's "send window", "number of buffers
  awaiting acknowledgment", "number of buffers pending receipt" and the
  rest).
* `writable`: the stream on the slot has room for `room` more octets in
  its send buffer: "a SEND later elicits some kind of SIGNAL or
  pseudo-interrupt from the serving TCP endpoint" (RFC 9293 §3.9.1.2). -/
inductive Event (Slot Peer Buffer Info : Type) where
  | named (slot : Slot)
  | refused (receive send : Buffer)
  | opened (slot : Slot) (peer : Peer)
  | stream (slot : Slot) (event : Service.Event)
  | closed (slot : Slot) (receive send : Buffer)
  | status (slot : Slot) (info : Info)
  | writable (slot : Slot) (room : Nat)

end ByteStream.Many

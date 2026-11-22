module

@[expose] public section

/-!
Many streams: what crosses between a provider of many connections or
streams (TCP's connections, QUIC's streams) and the layer above it
(sockets, HTTP/3, SSH's channel users). These are types only; this file
states no rule.

Down: open and listen (`Opening`), and each stream's calls (RFC 9293
3.9.1's SEND, RECEIVE, CLOSE and ABORT, and STATUS) naming its slot
(`Command`). Up: the slot an open or listen made
(the provider names it: RFC 9293 3.9.1.1, "OPEN (...) -> local connection
name"), opened, and what the provider tells of each stream: how many
octets are ready to read where they sit, its reports, and refused calls.
Received octets are read in place: they stay in the stream's receive buffer
until the reader says with RECEIVE how many it took. Octets to send are
written in place: the writer puts them in the free room of the stream's send
buffer, after the octets it holds, and says with SEND how many it wrote.
`ByteStream.Service`,
the byte-stream interface, is a separate interface; an adapter converts a
stream of this one into it. There is no accept and no backlog here; those are the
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
socket pair), `Buffer` a buffer, `Info` the answer to STATUS, `Params`
SEND's parameters, `Report` the provider's signals and `Error` its errors.

The Rust is the crate `fictionet-interface-streams`, constructor for
constructor.
-/

namespace ByteStream.Many

/- RFC 9293 §3.9.1.1, verbatim:

  Format: OPEN (local port, remote socket, active/passive [, timeout]
  [, Diffserv field] [, security/compartment] [, local IP address] [,
  options]) -> local connection name

   RFC 9293 §3.9.1.2, verbatim:

  Format: SEND (local connection name, buffer address, byte count,
  URGENT flag [, PUSH flag] [, timeout])

   RFC 9293 §3.9.1.3, verbatim:

  Format: RECEIVE (local connection name, buffer address, byte count)
  -> byte count, URGENT flag [, PUSH flag]
-/

/-- A call on one stream, RFC 9293 §3.9.1's.
* `send count params`: SEND of the first `count` octets of the free room of
  the stream's send buffer, which the caller wrote there, with SEND's other
  parameters `params` (for TCP: URGENT, PUSH, timeout). The SEND's "buffer
  address" is that room, so the call carries its "byte count".
* `receive count`: RECEIVE of the first `count` ready octets, which the
  caller has read where they sit in the stream's receive buffer: the call
  says how many it took, and their room is free again.
* `close`: CLOSE, "I have no more to send" (§3.9.1.4).
* `abort`: ABORT (§3.9.1.6). -/
inductive Call (Params : Type) where
  | send (count : Nat) (params : Params)
  | receive (count : Nat)
  | close
  | abort

/-- What the provider tells of one stream.
* `readable ready`: `ready` octets are ready to read, where they sit in the
  stream's receive buffer (§3.9.1.3, the RECEIVE's "byte count").
* `report r`: one of the provider's signals to the user, in its own terms
  (for TCP, `rfc/tcp`'s `Report`: closed normally, aborted (reset),
  connection closing, the ICMP and other ERROR_REPORTs, urgent).
* `refused e`: a call on the stream answered with an error and not
  serviced (§3.10), in the provider's terms (for TCP, `rfc/tcp`'s
  `CallError`). -/
inductive Notice (Report Error : Type) where
  | readable (ready : Nat)
  | report (r : Report)
  | refused (e : Error)

/-- An opening: a new stream, with its receive and send buffers. The
provider answers with the slot it made (`named`) or with the buffers back
(`refused`), in the order the openings were given.
* `open`: open a stream to the endpoint; for TCP the active OPEN.
* `listen`: wait for a stream to the endpoint; for TCP the passive OPEN, a
  record in the LISTEN state. -/
inductive Opening (Endpoint Buffer : Type) where
  | «open» (endpoint : Endpoint) (receive send : Buffer)
  | listen (endpoint : Endpoint) (receive send : Buffer)

/-- A command on a stream the provider named.
* `stream`: a call on the stream on the slot (`Call`).
* `status`: STATUS on the slot (RFC 9293 §3.9.1.5).
* `set`: the settings of the stream on the slot, in the provider's terms.
  For TCP, the per-connection settings RFC 9293 requires a way to set:
  "there MUST be a way for an application to disable the Nagle algorithm
  on an individual connection (MUST-17)" (§3.7.4), "An application MUST
  (MUST-21) be able to set the value for R2 for a particular connection"
  (§3.8.3), keep-alives "on or off for each TCP connection (MUST-24)" and
  their interval, which "MUST be configurable (MUST-27)" (§3.8.4), "The
  application layer MUST be able to specify the Differentiated Services
  field for segments that are sent on a connection (MUST-48)" (§3.9.1.9),
  "The TTL value used to send TCP segments MUST be configurable (MUST-49)"
  (§3.9.2), and disabling ERROR_REPORT calls (SHLD-20, §3.9.1.8). -/
inductive Command (Slot Params Settings : Type) where
  | stream (slot : Slot) (call : Call Params)
  | status (slot : Slot)
  | set (slot : Slot) (settings : Settings)

/-- An event from the provider.
* `named`: the answer to an `open` or `listen`: the slot the provider made
  for it, "-> local connection name" (RFC 9293 3.9.1.1). The opens and
  listens are answered in the order they were given.
* `refused`: the answer to an `open` or `listen` that made no slot, "error:
  insufficient resources" (RFC 9293 3.10.1), with its two buffers back.
* `opened`: the stream on the slot is open, a listening slot got its stream
  or an open finished, and `peer` is what it is in the provider's facts.
* `stream`: what the provider tells of the stream on the slot (`Notice`).
* `closed`: the stream on the slot is gone, and its two buffers are handed
  back.
* `status`: the provider's answer to STATUS on the slot, `info` in its own
  facts (for TCP, RFC 9293 §3.9.1.5's "send window", "number of buffers
  awaiting acknowledgment", "number of buffers pending receipt" and the
  rest).
* `writable`: the stream on the slot has room for `room` more octets in
  its send buffer: "a SEND later elicits some kind of SIGNAL or
  pseudo-interrupt from the serving TCP endpoint" (RFC 9293 §3.9.1.2). -/
inductive Event (Slot Peer Buffer Info Report Error : Type) where
  | named (slot : Slot)
  | refused (receive send : Buffer)
  | opened (slot : Slot) (peer : Peer)
  | stream (slot : Slot) (notice : Notice Report Error)
  | closed (slot : Slot) (receive send : Buffer)
  | status (slot : Slot) (info : Info)
  | writable (slot : Slot) (room : Nat)

end ByteStream.Many

# Where Fictionet's IP departs from, or chooses within, the RFCs

The spec in `Ip/Spec/` states the RFCs. This file lists every place the
implementation in `layers/ip` knowingly does something the RFC text does not
require, or picks one reading of text that allows several. Each entry is a
profile clause: the top theorem states the stack meets the RFC spec with
these clauses in place of the RFC rules they name.

Each entry: what the implementation does, the RFC text, which kind of entry it
is, why, and whether it is meant to go away.

Kinds:
- **Departs:** behavior the RFC text does not allow.
- **Adds a limit:** a bound or extra rule the RFC does not state.
- **Chooses:** the RFC leaves the behavior open; this is the option taken.
- **Reads:** the RFC text is ambiguous; this is the reading the spec and the
  implementation share.

## Source-routed datagrams are dropped

- **Does:** an IPv4 datagram that arrives carrying a Loose or Strict Source
  Route option (131 or 137) is dropped, completed route or not, with no ICMP
  message. No reply is sent along a reversed route.
- **RFC 1122 3.2.1.8(c):** "A host MUST support originating a source route
  and MUST be able to act as the final destination of a source route. If host
  receives a datagram containing a completed source route (i.e., the pointer
  points beyond the last field), the datagram has reached its final
  destination; the option as received (the recorded route) MUST be passed up
  to the transport layer (or to ICMP message processing). This recorded route
  will be reversed and used to form a return source route for reply
  datagrams".
- **Kind:** Departs.
- **Why:** Linux hosts drop them (`accept_source_route` 0 by default;
  `ip_rcv_options` drops a datagram with a source route option when it is
  off). A reply sent along a route the sender chose lets an off-path host
  receive it.
- **Goes away:** no.

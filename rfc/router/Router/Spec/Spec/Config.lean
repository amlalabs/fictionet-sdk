import Ip.Spec.ProtoSpec

section

/-!
# An IP router that forwards one packet

What RFC 1812 (Requirements for IP Version 4 Routers), RFC 8200 (IPv6), RFC
4443 (ICMPv6) and RFC 4291 (IPv6 addressing) require of a router that
receives one packet on one interface and then forwards it, delivers it to
itself or discards it, and of the ICMP and ICMPv6 messages it originates for
it. The packet formats, the header and option rules, the TTL rules, the
option steps and the ICMP and ICMPv6 message rules are `rfc/ip`'s
(`IpProtoSpec`); this file states only what a router adds and uses those
definitions as they are.

## The router this spec describes

A router with `ports` interfaces. The RFCs leave its configuration to it, so
the spec takes it as configuration (`Config`), never as a choice per packet:

* the routes, a list of (prefix, port) for each family (`Config.routes4`,
  `Config.routes6`);
* its own addresses: the interfaces are unnumbered and the router has one
  IPv4 address, its router-id (RFC 1812 4.2.2.2, 4.3.2.4, 5.2.5), and one
  IPv6 unicast address, besides the link-local address each interface must
  have (RFC 4291 2.1);
* for each port, the outgoing link's MTU, the router's storage for packets
  waiting on that interface (in packets), and the router-id of the neighbor
  at the other end of the line, when the router knows it (RFC 1812 5.2.4.2);
* the configuration switches RFC 1812 allows, with the defaults it requires
  (`Switches`, `Switches.rfcDefaults`);
* the ICMP error rate limit, a token bucket (`Conforms`).

Two facts arrive with each packet, the way `rfc/ip`'s arrival carries the
link-layer classification: how the frame was addressed at the link layer
(RFC 1812 3.2) and whether the router's packet memory, which it shares with
the world, has room for a packet it originates (`Arrival`). Neither is the
router's choice.

## How the rules are stated

`Arrives cfg st a dec st'` says that decision `dec` for arrival `a` in state
`st` is one the RFCs allow, and that `st'` is the state after it. A decision
names its fate (forwarded, delivered to the router, or discarded and why), the
packets it puts on each port's storage, the packets it removes from storage
for congestion, and what it originates. Every fate has the condition the RFCs
give for it, so a router cannot discard a packet the rules require it to
forward, and every ICMP message the RFCs require is required: a decision that
sends none is allowed only when no message the rules allow could be sent
(`MustReport4`, `MustReport6`), which is when the RFC 1812 4.3.2.7 and RFC
4443 2.4(e) restrictions forbid it, the rate limit is spent, the router's
memory or the outgoing storage has no room, or no route leads back.
`Hands cfg st p w st'` is a neighbor taking packet `w` from port `p`'s storage.
Where several reasons to discard hold at once and the RFCs fix no order
between them, any of them is allowed; the orders the RFCs do fix are kept:
header validation before anything else (RFC 1812 5.2.1 (1)), the local
delivery decision before the TTL (5.2.1 (3), 4.2.2.9).

## MUST and MUST NOT index

Requirements stated by `rfc/ip` and used here as they are, such as the header
fields' meaning, the option steps and the ICMP message formats, are in its
own index; this index lists what the router rules add.

| RFC section | Mandatory requirement | Definition stating it |
| --- | --- | --- |
| 1812 5.2.2; 5.2.1 (1) | Verify the header first (length, checksum, version, header length, total length); silently discard a packet that fails | `Passes5`, `Header4Discard`, `Ipv4Rules` |
| 1812 5.2.2 | The Parameter Problem a router MAY send for a bad header length or total length, and only then | `Validation4Causes`, `Ipv4Rules` |
| 1812 5.2.2 | A packet the link truncated below Total Length MUST be discarded (the forwarder could not send it: a forwarded datagram is the received one with the forwarding changes) | `Truncated4`, `Header4Discard` |
| 1812 4.2.2.5 | Verify the checksum on every packet; discard bad ones | `Passes5` |
| 1812 4.2.2.3, 5.2.5 | Never drop a packet merely for its reserved bits; pass them through unchanged and copy them into fragments; never set them in originated datagrams | `RouterMayDiscardFor`, `Forwarded4`, `withReserved`, `Sends4` |
| 1812 4.3.3.5 | Generate Parameter Problem for an error no other message covers | `MustReport4` with `HeaderCauses4` |
| 1812 5.2.3, 5.2.4.1 | The local delivery decision: own address, limited broadcast, joined multicast groups; advance an unexpired source route past the router's own addresses; route on the IP Destination Address | `Classify4`, `SourceRouteAdvance` |
| 1812 5.3.5.1 | Limited broadcasts MUST NOT be forwarded and MUST NOT be discarded | `Classify4`, `Local4` |
| 1812 4.2.2.11 | Silently discard a locally delivered datagram with an invalid source or source {0, 0} | `Local4` |
| 1812 5.3.4 | Never forward a packet received as a link-layer broadcast or multicast unless its destination is IP multicast | `Forward4` (`a.link`) |
| 1812 5.2.1.3, 5.3.10 | A router that runs no multicast routing never forwards IP multicast | `Classify4`, `Ipv6Rules` |
| 1812 5.2.4.2, 5.2.4.3 | Local/remote decision; next hop by Basic Match then Longest Match; any of the longest matches | `nextHops4`, `NextHop4` |
| 1812 4.3.3.1, 5.2.4.3 | No route at all: discard and generate Destination Unreachable code 0 (Bad Source Route when the destination came from a source route) | `Forward4` (`.noRoute`) |
| 1812 5.2.4.3 | A strict source route whose next address is not adjacent: discard and reply Bad Source Route | `Forward4` (`.sourceRoute`) |
| 1812 5.3.1, 4.2.2.9; 791 3.1, 3.2 | Decrement TTL by at least one when forwarding; never forward TTL zero; expiry discards and requires Time Exceeded code 0 to a unicast or broadcast destination's source; never check TTL except when forwarding; never discard for a predicted expiry | `Ipv4TtlForward`, `Ipv4TtlExpires`, `Forward4` (`.ttl`) |
| 1812 5.2.7.3 | Generate Time Exceeded code 0 when discarding for expired TTL | `Forward4` (`.ttl`) |
| 791 3.1, 3.2; 1812 4.2.2.5 | Recompute the header checksum after changing the header | `Forwarded4` |
| 1812 5.2.6, 4.2.2.7; 791 3.2 | Support fragmentation; never reassemble before forwarding; a DF packet over the MTU is discarded with code 4 carrying the next-hop MTU (1191 4); one with a part that would have no Fragment Offset (791 3.1) is discarded in silence | `Out4`, `Forward4` (`.tooBig`) |
| 1812 5.3.13.1, 5.3.13.3; 4.2.2.6 | Unrecognized options and Stream ID pass through unchanged | `RouterForwardedOptions` |
| 1812 5.3.13.4 | Support source routes in forwarded packets; a discard-all switch MUST NOT be on by default | `RouterForwardedOptions`, `Switches.sourceRouteDiscard`, `Switches.rfcDefaults` |
| 1812 5.3.13.5 | Support Record Route in forwarded packets; an ignore switch defaults to recording | `RouterForwardedOptions`, `Switches.recordRouteIgnore` |
| 1812 5.3.13.6 | Support Timestamp in forwarded packets; flag 3 stamps when the next address is the router's; an ignore switch (flags 0 and 1) defaults off | `RouterForwardedOptions`, `Switches.timestampIgnore` |
| 1812 4.2.2.2, 5.2.1 (2) | Addresses inserted into options are the router-id on an unnumbered interface | `RouterForwardedOptions`, `SourceRouteAdvance` |
| 1812 5.3.7 | Martian filtering switch defaults to performing the checks | `Martian4`, `Switches.martianChecks` |
| 1812 5.3.8 | Source address validation, if enabled, silently discards; disabled by default | `Switches.sourceValidation`, `Forward4` |
| 1812 5.3.6 | A packet beyond the storage capacity is discarded, it or another; never otherwise | `Arrives`, `Fits`, `Discard.congestion` |
| 1812 4.3.2.2; 4.2.2.9 | Initialize the TTL of originated ICMP; never originate TTL zero | `Sends4`, `Config.Valid` |
| 1812 4.3.2.3 | The returned header and data are identical to what was received | `Icmp4Quote` (through `Icmp4ErrorResponse`) |
| 1812 4.3.2.4, 4.2.2.11 | An originated datagram's source is one of the router's addresses; on unnumbered interfaces the router-id | `Sends4`, `ctx4` |
| 1812 4.3.2.5 | An ICMP error's TOS is the provoking packet's or zero; a reply's precedence is the request's | `ErrorTos4`, `Local4` |
| 1812 4.3.2.7 | Never send an ICMP error about an ICMP error, a bad header, an IP or link broadcast or multicast, an invalid source, a noninitial fragment, or a silently discarded packet; these take precedence | `Icmp4ErrorSuppressed`, `Icmp4ErrorResponse`, `Error4` |
| 1812 5.2.7.1 | Be able to generate Destination Unreachable; code 4 in the RFC 1191 form | `Forward4`, `Icmp4ErrorFor` |
| 1812 5.2.7.2 | Never generate Redirect unless forwarded out the arrival interface, the source is on the next hop's logical subnet, and no source route: with unnumbered interfaces never | `ctx4` (`arrivalNetwork`), `Forward4` |
| 1812 4.3.3.6; 1122 3.2.2.6 | Echo server: reply from the specific destination with all the data, the reversed source route, the request's precedence | `Local4`, `EchoReplyFor` |
| 1812 4.3.3.9 | Never answer an Address Mask Request before knowing the mask: unnumbered interfaces have none | `Local4` (no Address Mask Reply is originated) |
| 6864 4.2, 4.3 | Originated non-atomic datagrams do not repeat an Identification within one lifetime | `Sends4` (`Ipv4IdentificationUnique`) |
| 8200 3; 4443 3.3 | Decrement Hop Limit by one; a packet with Hop Limit zero or decremented to zero is discarded with Time Exceeded code 0 | `Ipv6Forward`, `Ipv6Rules` (`.ttl`) |
| 8200 4 | Extension headers are not processed in transit, except Hop-by-Hop when configured | `ipv6TransitErrors`, `Config.inspectHopByHop` |
| 8200 4.5, 5; 4443 3.2 | Routers never fragment; Packet Too Big against the outgoing link MTU | `Ipv6Forward`, `Ipv6Rules` (`.tooBig`) |
| 8200 5 | Every link MTU is at least 1280 | `Config.Valid` |
| 4291 2.5.2, 2.5.3, 2.5.6, 2.7 | Never forward unspecified or loopback addresses, link-local beyond the link, multicast beyond its scope | `Ipv6MustNotForward`, `outLink6` |
| 4291 2.1, 2.8 | Every interface has a link-local address; a router recognizes the host addresses and All-Routers | `Config.Valid`, `nodeAddrs` |
| 4443 2.2 | The source of an originated ICMPv6 message | `Icmp6SourceAddress` |
| 4443 2.4(c), (e) | Quote as much as fits 1280; the restrictions take precedence | `Icmp6ErrorResponse` |
| 4443 2.4(f) | Limit the rate of originated ICMPv6 errors | `Conforms`, `RateAllows`, `Error6` |
| 4443 3.1 | No ICMPv6 message for a packet dropped for congestion | `Arrives` (a `Discard.congestion` originates nothing) |
| 4443 3.1 | A point-to-point packet for the arrival link's subnet is not returned onto it | `Ipv6PointToPointLoop` |
| 4443 4.1, 4.2 | Echo responder: all data, same identifier and sequence | `Local6`, `Icmp6EchoReplyFor` |
| 8200 4.5 | The router's own fragmented packets carry an Identification unique among those sent recently | `Sends6` |

## SHOULD and SHOULD NOT index

| RFC section | Recommendation | Definition stating it |
| --- | --- | --- |
| 1812 5.2.2 | Respond to a truncated packet with Parameter Problem at Total Length | `Cause4.truncated` (allowed, not required) |
| 1812 5.2.2 | A packet not for the router with a strict source route: Parameter Problem at the destination | `Cause4.strictNotOurs`, `Forward4` (allowed) |
| 1812 5.2.4.1 | Discard a packet with two source routes, Parameter Problem at the second | `RouterMayDiscardFor` (allowed) |
| 1812 4.2.3.1 (2) | Silently discard packets to 0.0.0.0; if kept, treat them as broadcasts | `Classify4` (both allowed) |
| 1812 5.3.4 | Silently discard a link-layer broadcast that is not IP broadcast or multicast | `Local4` (allowed) |
| 1812 5.3.7 | Do not forward martians | `Martian4` (with the switch on, required) |
| 1812 5.3.2 | Consider TOS when forwarding | `nextHops4`: every route has the default TOS, so Weak TOS prunes nothing |
| 1812 4.3.2.3 | Quote as much as possible up to 576 octets | not required (`Icmp4Quote` asks for the header and eight octets) |
| 1812 4.3.2.5 | Error precedence 6 or 7; TOS of the provoking packet; a reply's TOS is the request's | not required (`ErrorTos4` allows the TOS or zero) |
| 1812 4.3.2.6 | Errors carry the reversed source route | not required |
| 1812 4.3.2.8 | Be able to limit the rate of every ICMP error | `Conforms` (one bucket for every error) |
| 1812 4.3.3.3, 5.3.6 | Never originate Source Quench | `Icmp4Encodes` refuses it (RFC 6633 3 MUST NOT) |
| 1812 4.3.3.6 | Echo Record Route and Timestamp updated in the reply | not required |
| 1812 4.3.3.7 | Neither originate nor answer Information Request | no Information Reply is originated |
| 1812 5.2.7.1 | The code that best matches the reason | `Forward4` names the cause |
| 4443 3.1 | Destination Unreachable for an undeliverable packet; code 0 for no route | `Ipv6Rules` (`.noRoute`, allowed) |
| 4443 3.4; 8200 4 | Parameter Problem for header errors, as `Ipv6Error.AllowedReport` says | `Ipv6Rules` (`.header`) |
| 4443 4.2 | Echo Reply to a multicast request | `Local6` (allowed) |

## Left out, with the reason

* Routing protocols, router discovery (RFC 1812 4.3.3.10, RFC 1256), IGMP,
  BOOTP relay, SNMP and the other application-layer chapters: protocols a
  router runs beside forwarding, each with its own specification. The routes
  here are static configuration (RFC 1812 5.2.4: the FIB). RFC 1812 4.3.3.10
  requires the router part of Router Discovery on networks where the router
  supports IP multicast or broadcast; its advertisements list "The sending
  router's IP address(es)" (RFC 1256 section 3) on the interface, which
  unnumbered interfaces do not have.
* Multicast forwarding (RFC 1812 5.2.1.3: "not mandatory, and is provided as
  an example only"; 5.3.10 SHOULD). This router runs no multicast routing
  protocol, so it is not a multicast router and forwards no IP multicast.
* Directed broadcasts (RFC 1812 5.3.5.2): the interfaces are unnumbered, so
  the router has no attached network prefix; "Routers cannot determine that
  a message is unicast or directed broadcast apart from this knowledge", and
  a directed broadcast to a remote prefix is forwarded as the unicast it looks
  like.
* Redirects (RFC 1812 4.3.3.2, 5.2.7.2): "Routers MUST NOT generate a Redirect
  Message unless ... The IP source address in the packet is on the same
  Logical IP (sub)network as the next-hop IP address"; unnumbered interfaces
  have no logical subnet, so no Redirect is ever allowed (`ctx4` has no
  arrival network). The router learns no routes from Redirects.
* Address Mask Reply (RFC 1812 4.3.3.9): "A router MUST NOT respond to an
  Address Mask Request before the router knows the correct address mask";
  unnumbered interfaces have none.
* Timestamp and Information service (4.3.3.8 MAY, 4.3.3.7 SHOULD NOT).
* Precedence-ordered queue service, Lower Layer Precedence Mapping and
  precedence filtering (5.3.3): SHOULDs and MAYs; this router serves no
  precedence order (the RFCs fix no order of service, so a neighbor may take
  any waiting packet, `Hands`), maps no link priority (its links have none)
  and filters nothing, so the MUSTs that bind routers which do (5.3.3.1,
  5.3.3.2, 5.3.3.3 (2), (3)) have nothing to apply to; 5.3.3.3 (1) and (4)
  hold because the forwarded header keeps the received TOS octet
  (`Forwarded4`).
* Packet filtering and per-interface forwarding controls (5.3.9, 5.3.11):
  optional features; no filter and every interface forwarding.
* Interface state changes (5.3.12): the ports and routes are fixed for a run.
* The router's own host stack: what it does with a packet delivered to it,
  beyond the Echo server, its reassembly (RFC 1812 4.2.2.8) and the ICMP it
  receives, is `rfc/ip`'s host rules (`IpHostRules`, `IpReassemble4`,
  `IpReassemble6`). This spec decides the delivery and requires the Echo
  Reply to a whole Echo Request. Its upper layer is ICMP only, so a
  delivered datagram of another protocol may be answered with Protocol
  Unreachable (RFC 1122 3.2.2.1).
* Neighbor Discovery and MLD (ICMPv6 133-137, 130-132, 143): separate
  protocols (RFC 4861, RFC 3810); links here carry IP packets whole.
* IPv6 routing: RFC 8200 and RFC 4443 state no lookup rule, so any route
  that covers the destination may be used (`nextHops6`).
* Logging and counting (SHOULDs throughout).
* Residence time: the decision is made when the packet arrives, so the router
  knows no time spent holding it, and the TTL decrement is the RFC 791 3.2
  minimum case (`Ipv4TtlForward none`), which RFC 1812 5.3.1 allows ("MAY
  decrement the TTL by one for each second").

## Where `rfc/ip`'s definitions say less than RFC 1812, and what this file adds

* `Ipv4Error.report` gives truncation no report, and `Icmp4Cause` has no cause
  for RFC 1812 5.2.2's Parameter Problem at Total Length for a truncated
  packet, nor for its Parameter Problem at the destination for a strict
  source route in a packet not addressed to the router: `Cause4.truncated`,
  `Cause4.strictNotOurs` and `Envelope4` add them (`envelope4_response` shows
  the envelope is `Icmp4ErrorResponse`'s).
* `Ipv4Fragmentation` (through `Ipv4Encodes`) makes every fragment's
  reserved flag zero, a sender's rule; RFC 1812 5.2.5 requires a router to
  copy the reserved bits into each fragment: `Out4` fragments with the flag
  clear and copies the received one back in (`withReserved`).
* `Ipv4Error.mandatory` makes the reserved flag a may-reject error, a host's
  reading of RFC 791; RFC 1812 4.2.2.3 and 5.2.5 forbid a router to drop for
  it (`RouterMayDiscardFor`).
* `Icmp4Quote` asks for the octets as received; RFC 1812 4.3.2.3 also lets a
  router return the header with the forwarding changes made before the
  error was found. This spec uses `Icmp4Quote` as it is, so it allows only
  the received octets.
* `Ipv4ForwardedOptions` has no configuration switches and replaces every
  source route option alike; `RouterForwardedOptions` has RFC 1812's
  switches and follows the first source route (RFC 1122 3.2.1.8(c)).
* `Icmp6ForwardReport` sends nothing for a packet the address rules forbid
  forwarding; RFC 4443 3.1 allows Destination Unreachable code 2 when the
  destination is beyond the source address's scope (`Forward6`).
* `Icmp6RateLimited` counts in seconds with a whole number of errors per
  second; the router's clock is the world's ticks and its bucket may refill
  slower than one per tick (`Conforms`).
-/

namespace FictionetSpec.Router

open FictionetSpec.Ip

/-! ## Routes -/

/- RFC text (verbatim):
RFC 1812 5.2.4.3:
           More precisely, we assume that each route has a destination
           attribute, called route.dest and a corresponding prefix
           length, called route.length, to specify which bits of
           route.dest are significant.  The IP Destination Address of
           the packet being forwarded is ip.dest.  This rule discards
           all routes from the set of candidates except those for which
           the most significant route.length bits of route.dest and
           ip.dest are equal.
-/
/-- A route of the forwarding table: `route.dest` and `route.length`, and the
port the packet leaves by. `w` is the address width (32 or 128). -/
structure Route (w : Nat) where
  dest : BitVec w
  length : Nat
  port : Nat
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1812 5.2.4.3:
      (1) Basic Match
           This rule discards any routes to destinations other than the
           IP Destination Address of the packet.  For example, if a
           packet's IP Destination Address is 10.144.2.5, this step
           would discard a route to net 128.12.0.0/16 but would retain
           any routes to the network prefixes 10.0.0.0/8 and
           10.144.0.0/16, and any default routes.
-/
/-- Basic Match: "the most significant route.length bits of route.dest and
ip.dest are equal". -/
def Route.covers {w : Nat} (r : Route w) (a : BitVec w) : Bool :=
  decide (r.length ≤ w) && a.toNat / 2 ^ (w - r.length) == r.dest.toNat / 2 ^ (w - r.length)

/-! ## Configuration -/

/- RFC text (verbatim):
RFC 1812 5.2.4.2:
   (1) For each network interface that has not been assigned any IP
       address (the unnumbered lines as described in Section [2.2.7]),
       compare the router-id of the other end of the line to the IP
       Destination Address.  If they are exactly equal, the packet can
       be transmitted through this interface.

RFC 8200 5:
  IPv6 requires that every link in the Internet have an MTU of 1280
  octets or greater.  This is known as the IPv6 minimum link MTU.  On
  any link that cannot convey a 1280-octet packet in one piece, link-
  specific fragmentation and reassembly must be provided at a layer
  below IPv6.

RFC 1812 5.3.6:
  The amount of storage that router should have available to handle
  peak instantaneous demand when hosts use reasonable congestion
  policies, such as described in [FORWARD:5], is a function of the
  product of the bandwidth of the link times the path delay of the
  flows using the link, and therefore storage should increase as this
  Bandwidth*Delay product increases.  The exact function relating
  storage capacity to probability of discard is not known.

RFC 4291 2.1:
  All interfaces are required to have at least one Link-Local unicast
  address (see Section 2.8 for additional required addresses).
-/
/-- One interface: its link's MTU (octets), the storage for packets waiting
to leave by it (packets), the router-id of the router or host at the other
end of the line when known (RFC 1812 5.2.4.2 (1)), and the interface's IPv6
link-local address (RFC 4291 2.1). -/
structure PortConfig where
  mtu : Nat
  storage : Nat
  peer4 : Option (BitVec 32)
  linkLocal6 : BitVec 128
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1812 5.3.13.4:
  A router MUST implement support for source route options in forwarded
  packets.  A router MAY implement a configuration option that, when
  enabled, causes all source-routed packets to be discarded.  However,
  such an option MUST NOT be enabled by default.

RFC 1812 5.3.13.5:
  A router MAY provide a configuration option that, if enabled, will
  cause the router to ignore (i.e., pass through unchanged) Record
  Route options in forwarded packets.  If provided, such an option MUST
  default to enabling the record-route.

RFC 1812 5.3.13.6:
  A router MAY provide a configuration option which, if enabled, will
  cause the router to ignore (i.e., pass through unchanged) Timestamp
  options in forwarded datagrams when the flag word is set to zero
  (timestamps only) or one (timestamp and registering IP address).  If
  provided, such an option MUST default to off (that is, the router
  does not ignore the timestamp).

RFC 1812 5.3.7:
  A router SHOULD NOT forward any packet that has an invalid IP source
  address or a source address on network 0.  A router SHOULD NOT
  forward, except over a loopback interface, any packet that has a
  source address on network 127.  A router MAY have a switch that
  allows the network manager to disable these checks.  If such a switch
  is provided, it MUST default to performing the checks.

RFC 1812 5.3.8:
  A router SHOULD IMPLEMENT the ability to filter traffic based on a
  comparison of the source address of a packet and the forwarding table
  for a logical interface on which the packet was received.  If this
  filtering is enabled, the router MUST silently discard a packet if
  the interface on which the packet was received is not the interface
  on which a packet would be forwarded to reach the address contained
  in the source address.

RFC 1812 5.3.8:
  If this feature is implemented, it MUST be disabled by default.
-/
/-- The configuration switches RFC 1812 allows a router, as set. -/
structure Switches where
  /-- 5.3.13.4: discard every source-routed packet. -/
  sourceRouteDiscard : Bool
  /-- 5.3.13.5: pass Record Route through unchanged. -/
  recordRouteIgnore : Bool
  /-- 5.3.13.6: pass Timestamp with flag 0 or 1 through unchanged. -/
  timestampIgnore : Bool
  /-- 5.3.7: perform the martian address checks. -/
  martianChecks : Bool
  /-- 5.3.8: source address validation. -/
  sourceValidation : Bool
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1812 5.3.13.4:
  However,
  such an option MUST NOT be enabled by default.

RFC 1812 5.3.13.5:
  If provided, such an option MUST
  default to enabling the record-route.

RFC 1812 5.3.13.6:
  If
  provided, such an option MUST default to off (that is, the router
  does not ignore the timestamp).

RFC 1812 5.3.7:
  If such a switch
  is provided, it MUST default to performing the checks.

RFC 1812 5.3.8:
  If this feature is implemented, it MUST be disabled by default.
-/
/-- The defaults the RFC requires of each switch. -/
def Switches.rfcDefaults : Switches where
  sourceRouteDiscard := false
  recordRouteIgnore := false
  timestampIgnore := false
  martianChecks := true
  sourceValidation := false

/- RFC text (verbatim):
RFC 1812 4.2.2.2:
  Where this rule cannot be obeyed because
  the output interface has no IP address (i.e., is an unnumbered
  interface), the router MUST instead insert its router-id.  The
  router's router-id is one of the router's IP addresses.

RFC 1812 4.2.2.9:
  A router MUST NOT originate or forward a datagram with a Time-to-Live
  (TTL) value of zero.

RFC 1812 4.2.2.9:
  On messages the router originates, the IP layer MUST
  provide a means for the transport layer to set the TTL field of every
  datagram that is sent.  When a fixed TTL value is used, it MUST be
  configurable.

RFC 4443 2.4:
  (f) Finally, in order to limit the bandwidth and forwarding costs
      incurred by originating ICMPv6 error messages, an IPv6 node MUST
      limit the rate of ICMPv6 error messages it originates.  This
      situation may occur when a source sending a stream of erroneous
      packets fails to heed the resulting ICMPv6 error messages.

RFC 1812 4.3.2.8:
  A router which sends ICMP Source Quench messages MUST be able to
  limit the rate at which the messages can be generated.  A router
  SHOULD also be able to limit the rate at which it sends other sorts
  of ICMP error messages (Destination Unreachable, Redirect, Time
  Exceeded, Parameter Problem).  The rate limit parameters SHOULD be
  settable as part of the configuration of the router.  How the limits
  are applied (e.g., per router or per interface) is left to the
  implementor's discretion.

RFC 6864 4.3:
  >> Sources emitting non-atomic datagrams MUST NOT repeat IPv4 ID
     values within one MDL for a given source address/destination
     address/protocol tuple.

RFC 8200 4:
  The Hop-by-Hop Options header is not inserted or deleted, but may be
  examined or processed by any node along a packet's delivery path,
  until the packet reaches the node (or each of the set of nodes, in
  the case of multicast) identified in the Destination Address field of
  the IPv6 header.
-/
/-- What the router is configured with. Times are in ticks of the world's
clock, the unit of `Arrival.time`. -/
structure Config where
  /-- The interfaces, numbered from 0. -/
  ports : List PortConfig
  routes4 : List (Route 32)
  routes6 : List (Route 128)
  /-- The router's one IPv4 address, its router-id. -/
  routerId : BitVec 32
  /-- The router's one IPv6 unicast address beyond the link-local ones. -/
  address6 : BitVec 128
  /-- IPv4 and IPv6 multicast groups the router has joined. -/
  groups4 : List (BitVec 32)
  groups6 : List (BitVec 128)
  /-- The TTL of every IPv4 datagram the router originates. -/
  ttl : Nat
  /-- The ICMP error token bucket: at most `burst` errors at once, and one
  more per `interval` ticks. -/
  burst : Nat
  interval : Nat
  /-- Maximum datagram lifetime, in ticks, for the Identification rules. -/
  lifetime : Nat
  /-- What the router's IPv6 layer recognizes (`rfc/ip`). -/
  v6 : Ipv6Config
  /-- Whether the router examines Hop-by-Hop options in transit. -/
  inspectHopByHop : Bool
  switches : Switches

/- RFC text (verbatim):
RFC 1812 4.2.2.11:
  When a router originates any datagram, the IP source address MUST be
  one of its own IP addresses (but not a broadcast or multicast
  address).  The only exception is during initialization.

RFC 1812 4.2.2.11:
  (a) { 0, 0 }

       This host on this network.  It MUST NOT be used as a source
       address by routers, except the router MAY use this as a source
       address as part of an initialization procedure (e.g., if the
       router is using BOOTP to load its configuration information).

RFC 1812 4.2.2.11:
  (e) { 127, <any> }

       Internal host loopback address.  Addresses of this form MUST
       NOT appear outside a host.

RFC 4443 2.2:
     the Source Address of the ICMPv6 packet MUST be a unicast address
     belonging to the node.

RFC 4291 2.5.2:
  The address 0:0:0:0:0:0:0:0 is called the unspecified address.  It
  must never be assigned to any node.

RFC 4291 2.5.3:
  The loopback address must not be used as the source address in IPv6
  packets that are sent outside of a single node.

RFC 4291 2.1:
  All interfaces are required to have at least one Link-Local unicast
  address (see Section 2.8 for additional required addresses).

RFC 4291 2.5.6:
  Link-Local addresses are for use on a single link.

RFC 4291 2.5.6:
  Routers must not forward any packets with Link-Local source or
  destination addresses to other links.

RFC 8200 5:
  IPv6 requires that every link in the Internet have an MTU of 1280
  octets or greater.

RFC 791 3.2:
  Every internet module must be able to forward a datagram of 68
  octets without further fragmentation.
-/
/-- What the RFCs require of the configuration:

* every route's prefix fits its family and names a port;
* every link MTU is at least 1280 (RFC 8200 5; it is then at least RFC 791's
  68), and every port has storage for at least one packet: a router with no
  storage on an interface could forward nothing by it;
* the router-id is an address the router may use as a source (RFC 1812
  4.2.2.11: one of its own addresses, not broadcast or multicast, not on
  network 0, not loopback; 5.3.7: not Class E, which is not unicast);
* the IPv6 address is a non-link-local unicast address that may leave the
  node (RFC 4443 2.2, RFC 4291 2.5.2, 2.5.3, 2.5.6, 2.7), and each link-local
  address is link-local (RFC 4291 2.1, 2.5.6);
* the joined groups are multicast addresses (with a scope other than the
  reserved 0 for IPv6, RFC 4291 2.7);
* the TTL is one to 255 (RFC 1812 4.2.2.9: never zero);
* the bucket and the lifetime are positive. -/
structure Config.Valid (cfg : Config) : Prop where
  ports_nonempty : cfg.ports ≠ []
  routes4_ok : ∀ r ∈ cfg.routes4, r.length ≤ 32 ∧ r.port < cfg.ports.length
  routes6_ok : ∀ r ∈ cfg.routes6, r.length ≤ 128 ∧ r.port < cfg.ports.length
  mtu_ok : ∀ pc ∈ cfg.ports, 1280 ≤ pc.mtu
  storage_ok : ∀ pc ∈ cfg.ports, 0 < pc.storage
  routerId_ok : ¬ v4IsThisNetwork cfg.routerId ∧ ¬ v4IsLimitedBroadcast cfg.routerId ∧
    ¬ v4IsMulticast cfg.routerId ∧ ¬ v4IsLoopback cfg.routerId ∧ ¬ v4IsClassE cfg.routerId
  address6_ok : cfg.address6.toNat ≠ v6Unspecified ∧ cfg.address6.toNat ≠ v6Loopback ∧
    v6IsMulticast cfg.address6.toNat = false ∧ v6IsLinkLocal cfg.address6.toNat = false
  linkLocal_ok : ∀ pc ∈ cfg.ports, v6IsLinkLocal pc.linkLocal6.toNat = true
  groups4_ok : ∀ g ∈ cfg.groups4, v4IsMulticast g
  groups6_ok : ∀ g ∈ cfg.groups6, v6IsMulticast g.toNat = true ∧ v6MulticastScope g.toNat ≠ 0
  ttl_ok : 1 ≤ cfg.ttl ∧ cfg.ttl ≤ 255
  burst_ok : 0 < cfg.burst
  interval_ok : 0 < cfg.interval
  lifetime_ok : 0 < cfg.lifetime

/- RFC text (verbatim):
  None: this definition states no RFC rule (reads a port's configuration).
-/
/-- Port `p`'s configuration. -/
def Config.port (cfg : Config) (p : Nat) : Option PortConfig := cfg.ports[p]?

/-! ## Choosing the outgoing interface -/

/- RFC text (verbatim):
RFC 1812 5.2.4.2:
   (1) For each network interface that has not been assigned any IP
       address (the unnumbered lines as described in Section [2.2.7]),
       compare the router-id of the other end of the line to the IP
       Destination Address.  If they are exactly equal, the packet can
       be transmitted through this interface.

RFC 1812 5.2.4.2:
   (3) If the destination was neither the router-id of a neighbor on an
       unnumbered interface nor a member of a directly connected network
       prefix, the IP Destination is accessible only through some other
       router.  The selection of the router and the next hop IP address
       is described in Section [5.2.4.3].
-/
/-- The ports whose far end is the IP Destination Address (RFC 1812 5.2.4.2
(1)): the destination is adjacent through them. Every interface is unnumbered,
so step (2) finds no directly connected prefix. -/
def adjacent4 (cfg : Config) (dst : BitVec 32) : List Nat :=
  (List.range cfg.ports.length).filter (fun p => (cfg.port p).bind (·.peer4) == some dst)

/- RFC text (verbatim):
RFC 1812 5.2.4.3:
   With the exception of rule 3 (Weak TOS), a router MUST use the
   following Pruning Rules when selecting a next hop for a packet.  If a
   router does consider TOS when making next-hop decisions, the Rule 3
   must be applied in the order indicated below.  These rules MUST be
   (conceptually) applied to the FIB in the order that they are
   presented.

RFC 1812 5.2.4.3:
      (2) Longest Match
           Longest Match is a refinement of Basic Match, described
           above.  After performing Basic Match pruning, the algorithm
           examines the remaining routes to determine which among them
           have the largest route.length values.  All except these are
           discarded.

RFC 1812 5.2.4.3:
           routes from
           other routing protocols are treated as if they have the
           default TOS (0000).

RFC 1812 5.3.2:
      A router MUST maintain a TOS value for each route in its routing
      table.  Routes learned through a routing protocol that does not
      support TOS MUST be assigned a TOS of zero (the default TOS).

RFC 1812 5.2.4.3:
   Normally,
   when the algorithm terminates there is exactly one route remaining in
   the set.  If the set ever becomes empty, the packet is discarded
   because the destination is unreachable.  It is also possible for the
   algorithm to terminate when more than one route remains in the set.
   In this case, the router may arbitrarily discard all but one of them,
   or may perform "load-splitting" by choosing whichever of the routes
   has been least recently used.
-/
/-- The ports the routing table allows for IP Destination Address `dst`
(RFC 1812 5.2.4.3): Basic Match, then Longest Match. The configured routes
come from no routing protocol that carries TOS, so each has the default TOS
and Weak TOS (rule 3) prunes nothing, whatever the packet's TOS; they carry
no metric or routing domain, so Best Metric (rule 4) prunes nothing; and when
more than one route remains, "the router may arbitrarily discard all but one
of them", so the port of any longest match is allowed. -/
def routed4 (cfg : Config) (dst : BitVec 32) : List Nat :=
  let ms := cfg.routes4.filter (·.covers dst)
  let best := ms.foldl (fun m r => max m r.length) 0
  (ms.filter (·.length == best)).map (·.port)

/- RFC text (verbatim):
RFC 1812 5.2.4.3:
      The router applies the algorithm in the previous section to
      determine if the IP Destination Address is adjacent.  If so, the
      next hop address is the same as the IP Destination Address.
      Otherwise, the packet must be forwarded through another router to
      reach its Immediate Destination.
-/
/-- The ports a packet for IP Destination Address `dst` may leave by: the
adjacent ones if any (5.2.4.2), otherwise the routing table's. -/
def nextHops4 (cfg : Config) (dst : BitVec 32) : List Nat :=
  if adjacent4 cfg dst = [] then routed4 cfg dst else adjacent4 cfg dst

/- RFC text (verbatim):
  None: this definition states no RFC rule (membership in `nextHops4`).
-/
def NextHop4 (cfg : Config) (dst : BitVec 32) (p : Nat) : Prop := p ∈ nextHops4 cfg dst

/- RFC text (verbatim):
RFC 4443 3.1:
  If the reason for the failure to deliver is lack of a matching entry
  in the forwarding node's routing table, the Code field is set to 0.
-/
/-- The ports an IPv6 packet for `dst` may leave by: those of the routes that
cover it. RFC 8200 and RFC 4443 state no rule for choosing among them, so any
covering route is allowed; with none, the routing table has no "matching
entry". -/
def nextHops6 (cfg : Config) (dst : BitVec 128) : List Nat :=
  (cfg.routes6.filter (·.covers dst)).map (·.port)

/-! ## The ICMP error rate limit -/

/- RFC text (verbatim):
RFC 4443 2.4:
      A recommended method for implementing the rate-limiting function
      is a token bucket, limiting the average rate of transmission to
      N, where N can be either packets/second or a fraction of the
      attached link's bandwidth, but allowing up to B error messages to
      be transmitted in a burst, as long as the long-term average is
      not exceeded.

RFC 4443 2.4:
      Rate-limiting mechanisms that cannot cope with bursty traffic
      (e.g., traceroute) are not recommended; for example, a simple
      timer-based implementation, allowing an error message every T
      milliseconds (even with low values for T), is not reasonable.

RFC 1812 4.3.2.8:
  How the limits
  are applied (e.g., per router or per interface) is left to the
  implementor's discretion.
-/
/-- Origination times `times` (in order, ticks of the world's clock) conform
to a token bucket that starts with `burst` tokens, holds at most `burst`, and
gains one token every `interval` ticks: between any two errors, the errors
from the one to the other number at most `burst` plus the tokens gained in
the ticks between them. The limit is stated over the world's ticks, not
seconds, because that is the clock the router has; one bucket covers every
ICMP and ICMPv6 error the router originates ("per router", RFC 1812 4.3.2.8). -/
def Conforms (burst interval : Nat) (times : List Nat) : Prop :=
  ∀ i < times.length, ∀ j < times.length, i ≤ j →
    j + 1 - i ≤ burst + (times.getD j 0 - times.getD i 0) / interval

/- RFC text (verbatim):
RFC 4443 2.4:
  NOTE: THE RESTRICTIONS UNDER (e) AND (f) ABOVE TAKE PRECEDENCE OVER
  ANY REQUIREMENT ELSEWHERE IN THIS DOCUMENT FOR ORIGINATING ICMP ERROR
  MESSAGES.
-/
/-- One more error now keeps the bucket's limit. -/
def RateAllows (cfg : Config) (past : List Nat) (now : Nat) : Prop :=
  Conforms cfg.burst cfg.interval (past ++ [now])

/-! ## State, arrivals and decisions -/

/- RFC text (verbatim):
RFC 1812 5.3.6:
  When a router receives a packet beyond its storage capacity it must
  (by definition, not by decree) discard it or some other packet or
  packets.
-/
/-- What the rules need to remember: the packets waiting in each port's
storage, the times of the ICMP and ICMPv6 errors originated (for the rate
limit), and the datagrams the router originated with their times (for the
Identification rules: `Ipv4IdentificationUnique`, `Ipv6IdentificationUnique`). -/
structure State where
  queues : List (List Bytes)
  errors : List Nat
  sent4 : List (Nat × Ipv4Datagram)
  sent6 : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)

/- RFC text (verbatim):
  None: this definition states no RFC rule (the state before any packet).
-/
/-- Nothing waiting, nothing originated. -/
def State.initial (cfg : Config) : State :=
  ⟨cfg.ports.map (fun _ => []), [], [], []⟩

/- RFC text (verbatim):
  None: this definition states no RFC rule (reads the storage).
-/
/-- The packets waiting on port `p`. -/
def State.waiting (st : State) (p : Nat) : List Bytes := st.queues.getD p []

/- RFC text (verbatim):
RFC 1812 3.2:
   (4) The classification of the packet's destination physical address
        as a Link Layer unicast, broadcast, or multicast [4.3.2],
        [5.3.4].
-/
/-- A packet arriving: the port, the world's time, the octets as the link
delivered them, how the frame was addressed (RFC 1812 3.2), and whether the
router's packet memory has room for a packet the router originates now. -/
structure Arrival where
  port : Nat
  time : Nat
  octets : Bytes
  link : StackBoundary.LinkCast
  memoryRoom : Bool

/- RFC text (verbatim):
RFC 1812 5.2.1.1:
  (4) The router examines the destination IP address of the IP
       datagram, as described in Section [5.2.3], to determine how it
       should continue to process the IP datagram.  There are three
       possibilities:

       o The IP datagram is destined for the router, and should be
          queued for local delivery, doing reassembly if needed.

       o The IP datagram is not destined for the router, and should be
          queued for forwarding.
-/
/-- Why a packet was discarded. Each reason has its condition in the rules. -/
inductive Discard where
  /-- The header failed validation or has an error (RFC 1812 5.2.2, 4.3.3.5;
  RFC 8200 4; RFC 4443 3.4). -/
  | header
  /-- An address rule forbids forwarding or delivering it (RFC 1812 4.2.2.11,
  5.3.4, 5.3.7, 5.3.8; RFC 4291 2.5, 2.7), or it is IP multicast the router
  neither forwards nor has joined. -/
  | address
  /-- TTL or Hop Limit expired (RFC 1812 5.3.1; RFC 4443 3.3). -/
  | ttl
  /-- No route (RFC 1812 4.3.3.1, 5.2.4.3; RFC 4443 3.1). -/
  | noRoute
  /-- The source route cannot be followed or is refused (RFC 1812 5.2.2,
  5.2.4.3, 5.3.13.4). -/
  | sourceRoute
  /-- Too big for the outgoing link and DF set, or IPv6 (RFC 1191 4; RFC 4443
  3.2). -/
  | tooBig
  /-- The storage it needs is full (RFC 1812 5.3.6). -/
  | congestion
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1812 5.2.3:
  When a router receives an IP packet, it must decide whether the
  packet is addressed to the router (and should be delivered locally)
  or the packet is addressed to another system (and should be handled
  by the forwarder).
-/
inductive Fate where
  | forward
  | deliver
  | discard (why : Discard)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1812 4.3.1:
   ICMP messages are grouped in two classes that are discussed in the
   following sections:
-/
/-- What the router originates for an arrival: nothing, an ICMP or ICMPv6
error, or an Echo Reply. An IPv6 packet comes with the Identification of
its fragments when the router fragments it. -/
inductive Originated where
  | nothing
  | error4 (out : Ipv4Datagram)
  | reply4 (out : Ipv4Datagram)
  | error6 (out : Bytes)
  | reply6 (out : Bytes) (ident : Option (BitVec 32))
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1812 5.2.1.2:
   (11) The forwarder encapsulates the IP datagram (or each of the
        fragments thereof) in an appropriate Link Layer frame and queues
        it for output on the interface selected in step 5.
-/
/-- What the router did with an arrival: its fate; the packets put on ports'
storage, the forwarded packet or its fragments and the originated packet or
its fragments, each with its port; the packets taken out of storage for
congestion; and the time a Timestamp option was stamped with and the clock
reading it was taken from (milliseconds since midnight UT; `stamp` absent
when the router has no standard value, `TimestampValue`). -/
structure Decision where
  fate : Fate
  forwarded : List (Nat × Bytes)
  origin : Originated
  originated : List (Nat × Bytes)
  evicted : List (Nat × Bytes)
  stamp : Option Nat
  clockMs : Nat

/- RFC text (verbatim):
  None: this definition states no RFC rule (every packet put on storage).
-/
def Decision.outputs (d : Decision) : List (Nat × Bytes) := d.forwarded ++ d.originated


end FictionetSpec.Router

end

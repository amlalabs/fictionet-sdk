import IpProtoSpec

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
| 1812 5.2.6, 4.2.2.7; 791 3.2 | Support fragmentation; never reassemble before forwarding; a DF packet over the MTU is discarded with code 4 carrying the next-hop MTU (1191 4) | `Out4`, `Forward4` (`.tooBig`) |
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

/-! ## The router's own addresses, as `rfc/ip` reads them -/

/- RFC text (verbatim):
RFC 1812 4.3.2.4:
   Except where this document specifies otherwise, the IP source address
   in an ICMP message originated by the router MUST be one of the IP
   addresses associated with the physical interface over which the ICMP
   message is transmitted.  If the interface has no IP addresses
   associated with it, the router's router-id (see Section [5.2.5]) is
   used instead.

RFC 1812 4.2.2.11:
   o A router MUST receive and process normally any packets sent to a
      multicast destination address that the router has asked to
      receive.
-/
/-- The router's IPv4 addressing: its one address is the router-id; it knows
no directed broadcast address, having no attached prefix; its groups are the
ones it joined. -/
def host4 (cfg : Config) : Ipv4HostConfig where
  ownAddress a := a = cfg.routerId
  directedBroadcast _ := False
  memberOf a := a ∈ cfg.groups4

/- RFC text (verbatim):
RFC 1812 4.3.2.7:
   An ICMP error message MUST NOT be sent as the result of receiving:

RFC 1812 5.2.7.2:
   Routers MUST NOT generate a Redirect Message unless all the following
   conditions are met:

   o The packet is being forwarded out the same physical interface that
      it was received from,

   o The IP source address in the packet is on the same Logical IP
      (sub)network as the next-hop IP address, and

   o The packet does not contain an IP source route option.
-/
/-- What `rfc/ip`'s ICMP error rules know of this router: it is a router; no
address is a directed broadcast it knows; its addressing (`host4`); its only
upper layer is ICMP; the network a packet arrived from has no address in it
(unnumbered interfaces have no logical subnet, so no Redirect can meet RFC 1812
5.2.7.2); and it requires no option. -/
def ctx4 (cfg : Config) : Icmp4ErrorContext where
  isRouter := true
  srcIsBroadcast _ := False
  host := host4 cfg
  supportsProtocol p := p == 1
  arrivalNetwork _ := False
  requiredOptionAbsent _ := False

/- RFC text (verbatim):
RFC 4291 2.8:
   A router is required to recognize all addresses that a host is
   required to recognize, plus the following addresses as identifying
   itself:

      o The Subnet-Router Anycast addresses for all interfaces for which
        it is configured to act as a router.

      o All other Anycast addresses with which the router has been
        configured.

      o The All-Routers multicast addresses defined in Section 2.7.1.

RFC 4291 2.7.1:
      All Routers Addresses:   FF01:0:0:0:0:0:0:2
                               FF02:0:0:0:0:0:0:2
                               FF05:0:0:0:0:0:0:2
-/
/-- The All-Routers multicast addresses. -/
def allRouters : List (BitVec 128) :=
  [BitVec.ofNat 128 (0xff01 * 2 ^ 112 + 2), BitVec.ofNat 128 (0xff02 * 2 ^ 112 + 2),
   BitVec.ofNat 128 (0xff05 * 2 ^ 112 + 2)]

/- RFC text (verbatim):
RFC 4291 2.8:
   A host is required to recognize the following addresses as
   identifying itself:

      o Its required Link-Local address for each interface.

      o Any additional Unicast and Anycast addresses that have been
        configured for the node's interfaces (manually or
        automatically).

RFC 4291 2.1:
      A unicast address or a set of unicast addresses may be assigned to
      multiple physical interfaces if the implementation treats the
      multiple physical interfaces as one interface when presenting it
      to the internet layer.
-/
/-- The router's IPv6 addresses for a packet that arrived on `port`: the
IPv6 address (on every interface) and each interface's link-local address;
no anycast address (unnumbered interfaces have no subnet, so no Subnet-Router
anycast address, and none is configured); the groups it joined and the
All-Routers addresses. -/
def nodeAddrs (cfg : Config) (port : Nat) : Ipv6NodeAddresses where
  ownUnicast a := a = cfg.address6 ∨ ∃ pc ∈ cfg.ports, pc.linkLocal6 = a
  ownUnicastOnIface a := a = cfg.address6 ∨ (cfg.port port).map (·.linkLocal6) = some a
  ownAnycast _ := False
  memberOf a := a ∈ allRouters ∨ a ∈ cfg.groups6

/- RFC text (verbatim):
RFC 1812 3.2:
   (4) The classification of the packet's destination physical address
        as a Link Layer unicast, broadcast, or multicast [4.3.2],
        [5.3.4].
-/
/-- The arrival as `rfc/ip`'s ICMP rules read it. The octets are the datagram
up to Total Length (all of them when fewer arrived, and the header when Total
Length is shorter than it); no directed broadcast is known. -/
def arr4 (a : Arrival) : Ipv4Arrival :=
  ⟨a.octets.take (max (v4TotalLength a.octets) (v4HeaderLen a.octets)), a.link, false⟩

/- RFC text (verbatim):
RFC 4443 2.4:
       (e.4) A packet sent as a link-layer multicast (the exceptions
             from e.3 apply to this case, too).

       (e.5) A packet sent as a link-layer broadcast (the exceptions
             from e.3 apply to this case, too).
-/
/-- The arrival as `rfc/ip`'s ICMPv6 rules read it; the router knows no
anycast address. -/
def arr6 (a : Arrival) : Ipv6Arrival := ⟨a.octets, a.link != .unicast, false, false⟩

/- RFC text (verbatim):
  None: this definition states no RFC rule (the packets of a list on one port).
-/
def onPort (p : Nat) (ws : List (Nat × Bytes)) : List Bytes := (ws.filter (·.1 == p)).map (·.2)

/- RFC text (verbatim):
RFC 1812 5.3.6:
  When a router receives a packet beyond its storage capacity it must
  (by definition, not by decree) discard it or some other packet or
  packets.
-/
/-- Every port's storage can take the packets `wires` puts on it, as it is. -/
def Fits (cfg : Config) (st : State) (wires : List (Nat × Bytes)) : Prop :=
  ∀ p < cfg.ports.length, ∀ pc, cfg.port p = some pc →
    (st.waiting p).length + (onPort p wires).length ≤ pc.storage

/-! ## Sending what the router originates -/

/- RFC text (verbatim):
RFC 1812 4.2.2.11:
   When a router originates any datagram, the IP source address MUST be
   one of its own IP addresses (but not a broadcast or multicast
   address).  The only exception is during initialization.

RFC 1812 4.3.2.2:
   When originating an ICMP message, the router MUST initialize the TTL.
   The TTL for ICMP responses must not be taken from the packet that
   triggered the response.

RFC 1812 4.2.2.3:
   The IP header contains two reserved bits: one in the Type of Service
   byte and the other in the Flags field.  A router MUST NOT set either
   of these bits to one in datagrams originated by the router.

RFC 1812 4.2.2.7:
   Fragmentation, as described in [INTERNET:1], MUST be supported by a
   router.

RFC 6864 4.3:
  >> Sources emitting non-atomic datagrams MUST NOT repeat IPv4 ID
     values within one MDL for a given source address/destination
     address/protocol tuple.

RFC 1812 5.3.6:
  When a router receives a packet beyond its storage capacity it must
  (by definition, not by decree) discard it or some other packet or
  packets.
-/
/-- The router sends datagram `out` it originates as the packets `wires`:
its memory has room; `out` has the router-id as source, the configured TTL
and the reserved TOS bit clear (the reserved flag is clear by `Ipv4Encodes`);
it leaves by a port the routing rules allow for its destination, whole when
it fits the link MTU and fragmented otherwise (`Ipv4Fragmentation`); and its
Identification is not repeated
(`Ipv4IdentificationUnique`). -/
def Sends4 (cfg : Config) (st : State) (a : Arrival) (out : Ipv4Datagram)
    (wires : List (Nat × Bytes)) : Prop :=
  a.memoryRoom = true ∧ out.header.src = cfg.routerId ∧ out.header.ttl.toNat = cfg.ttl ∧
  out.header.tos.toNat % 2 = 0 ∧
  Ipv4IdentificationUnique cfg.lifetime (st.sent4 ++ [(a.time, out)]) ∧
  ∃ p pc, NextHop4 cfg out.header.dst p ∧ cfg.port p = some pc ∧
    if out.header.totalLength.toNat ≤ pc.mtu then
      ∃ b, Ipv4Encodes out b ∧ wires = [(p, b)]
    else
      ∃ fs bs, Ipv4Fragmentation pc.mtu out fs ∧ List.Forall₂ Ipv4Encodes fs bs ∧
        wires = bs.map (p, ·)

/- RFC text (verbatim):
RFC 4291 2.5.6:
  Routers must not forward any packets with Link-Local source or
  destination addresses to other links.

RFC 4443 2.2:
  If the node has more than one unicast
  address, it MUST choose the Source Address of the message as follows:

  (a) If the message is a response to a message sent to one of the
      node's unicast addresses, the Source Address of the reply MUST be
      that same address.

RFC 4443 4.2:
  The source address of an Echo Reply sent in response to a unicast
  Echo Request message MUST be the same as the destination address of
  that Echo Request message.

RFC 8200 4.5:
  For every packet that is to be fragmented, the source node generates
  an Identification value.  The Identification must be different than
  that of any other fragmented packet sent recently* with the same
  Source Address and Destination Address.

RFC 8200 4.5:
  In order to send a packet that is too large to fit in the MTU of the
  path to its destination, a source node may divide the packet into
  fragments and send each fragment as a separate packet, to be
  reassembled at the receiver.
-/
/-- The router sends IPv6 packet `out` it originates as `wires`: memory has
room; it leaves by a port whose route covers its destination, the arrival
port when its destination is link-local, with the IPv6 address as source or
that port's link-local address when the destination is link-local or when
replying on the arrival port to a packet addressed to that port's link-local
address; it goes
whole when it fits the link MTU (`ident = none`), and otherwise fragmented
at the source with an Identification not used recently (`Ipv6Split`,
`Ipv6Fragmentation`, `Ipv6IdentificationUnique`). -/
def Sends6 (cfg : Config) (st : State) (a : Arrival) (out : Bytes) (ident : Option (BitVec 32))
    (wires : List (Nat × Bytes)) : Prop :=
  let src := BitVec.ofNat 128 (v6Src out)
  let dst := BitVec.ofNat 128 (v6Dst out)
  a.memoryRoom = true ∧
  ∃ p pc, cfg.port p = some pc ∧
    (if v6IsLinkLocal dst.toNat then p = a.port else p ∈ nextHops6 cfg dst) ∧
    (if v6IsLinkLocal dst.toNat then (src = pc.linkLocal6 ∨ src = cfg.address6)
     else src = cfg.address6 ∨ (p = a.port ∧ v6Dst a.octets = pc.linkLocal6.toNat ∧ src = pc.linkLocal6)) ∧
    match ident with
    | none => out.length ≤ pc.mtu ∧ wires = [(p, out)]
    | some i =>
      pc.mtu < out.length ∧
      Ipv6IdentificationUnique cfg.lifetime (st.sent6 ++ [(a.time, src, dst, i, out)]) ∧
      ∃ upperLen parts pkts, Ipv6Split cfg.v6 upperLen out parts ∧
        Ipv6Fragmentation pc.mtu i parts pkts ∧ wires = pkts.map (p, ·)

/-! ## Which ICMP errors may be sent, and when one must be -/

/- RFC text (verbatim):
RFC 1812 5.2.2:
   If the packet passes the second and third tests, the IP header length
   field is at least 4, and both the IP total length field and the
   packet length reported by the Link Layer are at least 16 then,
   despite the above rule, the router MAY respond with an ICMP Parameter
   Problem message, whose pointer points at the IP header length field
   (if it failed the fourth test) or the IP total length field (if it
   failed the fifth test).

RFC 1812 5.2.2:
   Additionally, the router SHOULD verify that the packet length
   reported by the Link Layer is at least as large as the IP total
   length recorded in the packet's IP header.  If it appears that the
   packet has been truncated, the packet MUST be discarded, the error
   SHOULD be logged, and the router SHOULD respond with an ICMP
   Parameter Problem message whose pointer points at the IP total length
   field.

RFC 1812 5.2.2:
   Finally, if the destination address in the IP header is not one of
   the addresses of the router, the router SHOULD verify that the packet
   does not contain a Strict Source and Record Route option.  If a
   packet fails this test (if it contains a strict source route option),
   the router SHOULD log the error and SHOULD respond with an ICMP
   Parameter Problem error with the pointer pointing at the offending
   packet's IP destination address.
-/
/-- Why the router sends an ICMP error: a cause `rfc/ip` states
(`Icmp4Cause`), or one of the two Parameter Problems RFC 1812 5.2.2 adds,
which `rfc/ip`'s causes do not carry: a packet the link truncated below Total
Length (pointer 2, at Total Length), and a strict source route in a packet not
addressed to the router (pointer 16, at the Destination Address). -/
inductive Cause4 where
  | rfc (c : Icmp4Cause)
  | truncated
  | strictNotOurs
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1812 5.2.2:
   (1) The packet length reported by the Link Layer must be large enough
        to hold the minimum length legal IP datagram (20 bytes).

   (2) The IP checksum must be correct.

   (3) The IP version number must be 4.  If the version number is not 4
        then the packet may be another version of IP, such as IPng or
        ST-II.

   (4) The IP header length field must be large enough to hold the
        minimum length legal IP datagram (20 bytes = 5 words).

   (5) The IP total length field must be large enough to hold the IP
        datagram header, whose length is specified in the IP header
        length field.
-/
/-- The five tests of RFC 1812 5.2.2: the link's length holds 20 octets,
version 4, header length at least five words, the whole header present with
a correct checksum (`V4HeaderTrusted`), and Total Length holds the header. -/
def Passes5 (b : Bytes) : Prop := V4HeaderTrusted b ∧ v4HeaderLen b ≤ v4TotalLength b

/- RFC text (verbatim):
RFC 1812 5.2.2:
   Additionally, the router SHOULD verify that the packet length
   reported by the Link Layer is at least as large as the IP total
   length recorded in the packet's IP header.  If it appears that the
   packet has been truncated, the packet MUST be discarded, the error
   SHOULD be logged, and the router SHOULD respond with an ICMP
   Parameter Problem message whose pointer points at the IP total length
   field.
-/
/-- The packet passed the five tests, but the link delivered fewer octets
than Total Length. -/
def Truncated4 (b : Bytes) : Prop := Passes5 b ∧ b.length < v4TotalLength b

/- RFC text (verbatim):
RFC 1812 4.3.2.3:
   The
   returned IP header (and user data) MUST be identical to that which
   was received, except that the router is not required to undo any
   modifications to the IP header that are normally performed in
   forwarding that were performed before the error was detected (e.g.,
   decrementing the TTL, or updating options).

RFC 1812 4.3.2.7:
   An ICMP error message MUST NOT be sent as the result of receiving:

   o An ICMP error message, or

   o A packet which fails the IP header validation tests described in
      Section [5.2.2] (except where that section specifically permits
      the sending of an ICMP error message), or

   o A packet destined to an IP broadcast or IP multicast address, or

   o A packet sent as a Link Layer broadcast or multicast, or

   o A packet whose source address has a network prefix of zero or is an
      invalid source address (as defined in Section [5.3.7]), or

   o Any fragment of a datagram other then the first fragment (i.e., a
      packet for which the fragment offset in the IP header is nonzero).
-/
/-- An ICMP error for the two RFC 1812 5.2.2 Parameter Problems that `rfc/ip`
has no cause for: everything `Icmp4ErrorResponse` requires besides the cause
(the header passed the five tests, the RFC 1812 4.3.2.7 restrictions do not
forbid it, the router's source, the host send rules, a whole datagram, the
encodings, the destination is the offending source, the quote), with the
message Parameter Problem code 0 at `pointer`. `envelope4_response` shows it
is `Icmp4ErrorResponse`'s envelope. -/
def Envelope4 (cfg : Config) (a : Arrival) (pointer : Nat) (out : Ipv4Datagram)
    (x : Icmp4Message) : Prop :=
  let orig := (arr4 a).octets
  Passes5 orig ∧
  ¬ Icmp4ErrorSuppressed true (fun _ => False) (arr4 a) ∧
  out.header.src = cfg.routerId ∧
  Ipv4HostMaySend (host4 cfg) false true false out ∧
  Ipv4Whole out ∧ (∃ b, Ipv4Encodes out b) ∧
  out.header.protocol.toNat = 1 ∧ out.header.dst = BitVec.ofNat 32 (v4Src orig) ∧
  Icmp4Encodes x out.payload ∧
  ∃ q, x = .parameterProblem 0 (BitVec.ofNat 8 pointer) q ∧ Icmp4Quote orig q

/- RFC text (verbatim):
RFC 1812 5.2.2:
   Additionally, the router SHOULD verify that the packet length
   reported by the Link Layer is at least as large as the IP total
   length recorded in the packet's IP header.  If it appears that the
   packet has been truncated, the packet MUST be discarded, the error
   SHOULD be logged, and the router SHOULD respond with an ICMP
   Parameter Problem message whose pointer points at the IP total length
   field.

RFC 1812 5.2.2:
   Finally, if the destination address in the IP header is not one of
   the addresses of the router, the router SHOULD verify that the packet
   does not contain a Strict Source and Record Route option.  If a
   packet fails this test (if it contains a strict source route option),
   the router SHOULD log the error and SHOULD respond with an ICMP
   Parameter Problem error with the pointer pointing at the offending
   packet's IP destination address.
-/
/-- The ICMP error `out`, carrying `x`, that the router may send for arrival
`a` and cause `c`: `rfc/ip`'s `Icmp4ErrorResponse` for its causes, and the
envelope with the RFC 1812 5.2.2 conditions for the two others. -/
def RouterIcmp4 (cfg : Config) (a : Arrival) (c : Cause4) (out : Ipv4Datagram)
    (x : Icmp4Message) : Prop :=
  let b := a.octets
  match c with
  | .rfc c => Icmp4ErrorResponse (ctx4 cfg) (arr4 a) c out x
  | .truncated => Truncated4 b ∧ Envelope4 cfg a 2 out x
  | .strictNotOurs =>
    (∃ d, ipv4Meaning b = some d ∧ d.header.dst ≠ cfg.routerId ∧
      ∃ ptr route, Ipv4Option.strictSourceRoute ptr route ∈ d.header.options) ∧
    Envelope4 cfg a 16 out x

/- RFC text (verbatim):
RFC 1812 4.3.2.5:
   ICMP error messages SHOULD have their TOS bits set to the same value
   as the TOS bits in the packet that provoked the sending of the ICMP
   error message, unless setting them to that value would cause the ICMP
   error message to be immediately discarded because it could not be
   routed to its destination.  Otherwise, ICMP error messages MUST be
   sent with a normal (i.e., zero) TOS.

RFC 1812 4.2.2.4:
   The Type-of-Service byte in the IP header is divided into three
   sections: the Precedence field (high-order 3 bits), a field that is
   customarily called Type of Service or TOS (next 4 bits), and a
   reserved bit (the low order bit).
-/
/-- The TOS bits of an ICMP error: the provoking packet's, or zero. -/
def ErrorTos4 (orig : Bytes) (out : Ipv4Datagram) : Prop :=
  out.header.tos.toNat / 2 % 16 = v4Tos orig / 2 % 16 ∨ out.header.tos.toNat / 2 % 16 = 0

/- RFC text (verbatim):
RFC 1812 4.3.2.7:
   NOTE: THESE RESTRICTIONS TAKE PRECEDENCE OVER ANY REQUIREMENT
   ELSEWHERE IN THIS DOCUMENT FOR SENDING ICMP ERROR MESSAGES.

RFC 1812 4.3.2.8:
   A router
   SHOULD also be able to limit the rate at which it sends other sorts
   of ICMP error messages (Destination Unreachable, Redirect, Time
   Exceeded, Parameter Problem).
-/
/-- The router originates an ICMP error for one of `causes` about arrival
`a` and sends it as `wires`: the message `rfc/ip` and RFC 1812 allow for the
cause (`RouterIcmp4`, which carries the RFC 1812 4.3.2.7 restrictions), the
TOS rule, the sending rules, and room in the rate limit. -/
def Error4 (cfg : Config) (st : State) (a : Arrival) (causes : Cause4 → Prop)
    (o : Originated) (wires : List (Nat × Bytes)) : Prop :=
  ∃ c out x, o = .error4 out ∧ causes c ∧ RouterIcmp4 cfg a c out x ∧
    ErrorTos4 (arr4 a).octets out ∧ Sends4 cfg st a out wires ∧ RateAllows cfg st.errors a.time

/- RFC text (verbatim):
RFC 1812 5.2.2:
   the router MAY respond with an ICMP Parameter
   Problem message
-/
/-- The router may send one of these errors, or nothing. -/
def MayReport4 (cfg : Config) (st : State) (a : Arrival) (causes : Cause4 → Prop)
    (o : Originated) (wires : List (Nat × Bytes)) : Prop :=
  (o = .nothing ∧ wires = []) ∨ Error4 cfg st a causes o wires

/- RFC text (verbatim):
RFC 1812 5.3.1:
   If the TTL is reduced to zero (or less), the packet MUST be
   discarded, and if the destination is not a multicast address the
   router MUST send an ICMP Time Exceeded message, Code 0 (TTL Exceeded
   in Transit) message to the source.
-/
/-- The router must send one of these errors: it sends nothing only when no
error the rules allow can be sent, because the RFC 1812 4.3.2.7 restrictions
forbid it, the rate limit is spent, memory or the outgoing storage has no
room, or no route leads to the source. -/
def MustReport4 (cfg : Config) (st : State) (a : Arrival) (causes : Cause4 → Prop)
    (o : Originated) (wires : List (Nat × Bytes)) : Prop :=
  MayReport4 cfg st a causes o wires ∧
  (o = .nothing → ¬ ∃ o' wires', Error4 cfg st a causes o' wires' ∧ Fits cfg st wires')

/- RFC text (verbatim):
RFC 4443 2.4:
   (e) An ICMPv6 error message MUST NOT be originated as a result of
       receiving the following:

RFC 4443 2.4:
   (f) Finally, in order to limit the bandwidth and forwarding costs
       incurred by originating ICMPv6 error messages, an IPv6 node MUST
       limit the rate of ICMPv6 error messages it originates.
-/
/-- The router originates an ICMPv6 error for one of `causes` and sends it:
`rfc/ip`'s `Icmp6ErrorResponse` (which carries the RFC 4443 2.4(e)
restrictions, the source rule of 2.2 and the quote of 2.4(c)), whole, with
room in the rate limit. -/
def Error6 (cfg : Config) (st : State) (a : Arrival) (causes : Icmp6Cause → Prop)
    (o : Originated) (wires : List (Nat × Bytes)) : Prop :=
  ∃ c out x, o = .error6 out ∧ causes c ∧
    Icmp6ErrorResponse cfg.v6 (nodeAddrs cfg a.port) (arr6 a) c out x ∧
    Sends6 cfg st a out none wires ∧ RateAllows cfg st.errors a.time

/- RFC text (verbatim):
RFC 4443 3.1:
  A Destination Unreachable message SHOULD be generated by a router, or
  by the IPv6 layer in the originating node, in response to a packet
  that cannot be delivered to its destination address for reasons other
  than congestion.
-/
def MayReport6 (cfg : Config) (st : State) (a : Arrival) (causes : Icmp6Cause → Prop)
    (o : Originated) (wires : List (Nat × Bytes)) : Prop :=
  (o = .nothing ∧ wires = []) ∨ Error6 cfg st a causes o wires

/- RFC text (verbatim):
RFC 4443 3.3:
  If a router receives a packet with a Hop Limit of zero, or if a
  router decrements a packet's Hop Limit to zero, it MUST discard the
  packet and originate an ICMPv6 Time Exceeded message with Code 0 to
  the source of the packet.

RFC 4443 2.4:
  NOTE: THE RESTRICTIONS UNDER (e) AND (f) ABOVE TAKE PRECEDENCE OVER
  ANY REQUIREMENT ELSEWHERE IN THIS DOCUMENT FOR ORIGINATING ICMP ERROR
  MESSAGES.
-/
def MustReport6 (cfg : Config) (st : State) (a : Arrival) (causes : Icmp6Cause → Prop)
    (o : Originated) (wires : List (Nat × Bytes)) : Prop :=
  MayReport6 cfg st a causes o wires ∧
  (o = .nothing → ¬ ∃ o' wires', Error6 cfg st a causes o' wires' ∧ Fits cfg st wires')

/-! ## IPv4: header validation -/

/- RFC text (verbatim):
RFC 1812 4.2.2.3:
   A router
   MUST NOT drop (refuse to receive or forward) a packet merely because
   one or more of these reserved bits has a non-zero value; i.e., the
   router MUST NOT check the values of thes bits.

RFC 1812 5.2.4.1:
   It is an error for more than one source route option to appear in a
   datagram.  If it receives such a datagram, it SHOULD discard the
   packet and reply with an ICMP Parameter Problem message whose pointer
   points at the beginning of the second source route option.

RFC 1812 4.3.3.5:
   A router MUST generate a Parameter Problem message for any error not
   specifically covered by another ICMP message.

RFC 791 3.2:
  That
  is, it must be careful to send well-formed datagrams, but must accept
  any datagram that it can interpret (e.g., not object to technical
  errors where the meaning is still clear).
-/
/-- The may-reject errors of `rfc/ip` (`Ipv4Error.mandatory = false`) a
router may discard a packet for. Not the reserved flag: RFC 1812 4.2.2.3 and
5.2.5 forbid dropping for it. Not a misaligned fragment: RFC 791 3.2's
alignment is a duty of the fragmenter, a router does not reassemble what it
forwards (5.2.6), and `rfc/ip` defines no Parameter Problem for it, which RFC
1812 4.3.3.5 would require with the discard; RFC 791 3.2 asks the receiver
to accept what it can interpret. The others (a repeated option, two source
routes, nonzero padding) report Parameter Problem with their pointer. -/
def RouterMayDiscardFor : Ipv4Error → Bool
  | .optionDuplicate _ | .twoSourceRoutes _ | .nonzeroPadding _ => true
  | _ => false

/- RFC text (verbatim):
RFC 1812 5.2.2:
   Before a router can process any IP packet, it MUST perform a the
   following basic validity checks on the packet's IP header to ensure
   that the header is meaningful.  If the packet fails any of the
   following tests, it MUST be silently discarded, and the error SHOULD
   be logged.

RFC 792 Parameter Problem Message:
  If the gateway or host processing a datagram finds a problem with
  the header parameters such that it cannot complete processing the
  datagram it must discard the datagram.
-/
/-- The header is bad enough that the router must discard the packet: it
fails the five tests, it was truncated, it breaks a must-reject rule of
`rfc/ip`, or (never, for a header that breaks no must-reject rule) it has no
meaning. -/
def Header4Bad (b : Bytes) : Prop :=
  ¬ Passes5 b ∨ Truncated4 b ∨ (∃ e, Ipv4HasError b e ∧ e.mandatory = true) ∨ ipv4Meaning b = none

/- RFC text (verbatim):
RFC 1812 5.2.4.1:
   If it receives such a datagram, it SHOULD discard the
   packet and reply with an ICMP Parameter Problem message whose pointer
   points at the beginning of the second source route option.
-/
/-- The router may discard the packet for its header. -/
def Header4Discard (b : Bytes) : Prop :=
  Header4Bad b ∨ ∃ e, Ipv4HasError b e ∧ RouterMayDiscardFor e = true

/- RFC text (verbatim):
RFC 1812 5.2.2:
   If the packet passes the second and third tests, the IP header length
   field is at least 4, and both the IP total length field and the
   packet length reported by the Link Layer are at least 16 then,
   despite the above rule, the router MAY respond with an ICMP Parameter
   Problem message, whose pointer points at the IP header length field
   (if it failed the fourth test) or the IP total length field (if it
   failed the fifth test).
-/
/-- The errors a router may send for a packet that fails validation: the
Parameter Problem for header length four or for Total Length short of the
header (`rfc/ip`'s causes, whose conditions are RFC 1812 5.2.2's), and the
one for truncation. -/
def Validation4Causes : Cause4 → Prop
  | .rfc (.headerError .badIhl) | .rfc (.headerError .badTotalLength) | .truncated => True
  | _ => False

/- RFC text (verbatim):
RFC 1812 4.3.3.5:
   A router MUST generate a Parameter Problem message for any error not
   specifically covered by another ICMP message.  The IP header field or
   IP option including the byte indicated by the pointer field MUST be
   included unchanged in the IP header returned with this ICMP message.
-/
/-- The Parameter Problems for the header errors the router may discard a
packet with valid basic fields for. -/
def HeaderCauses4 (b : Bytes) : Cause4 → Prop
  | .rfc (.headerError e) => Ipv4HasError b e ∧ (e.mandatory = true ∨ RouterMayDiscardFor e = true)
  | _ => False

/-! ## IPv4: the local delivery decision -/

/- RFC text (verbatim):
RFC 1812 5.2.3:
   o An unexpired source route option is one whose pointer value does
      not point past the last entry in the source route.  If the packet
      contains an unexpired source route option, the pointer in the
      option is advanced until either the pointer does point past the
      last address in the option or else the next address is not one of
      the router's own addresses.  In the latter (normal) case, the
      packet is forwarded (and not delivered locally) regardless of the
      rules below.

RFC 1812 5.2.4.1:
   If:

   o the destination address in the IP header is one of the addresses of
      the router,

   o the packet contains a Source Route Option, and

   o the pointer in the Source Route Option does not point past the end
      of the option,

   then the next IP Destination Address is the address pointed at by the
   pointer in that option.
-/
/-- Advancing a source route at router `me` (RFC 1812 5.2.3, 5.2.4.1): while
the destination is the router's and the pointer does not point past the
route, `rfc/ip`'s `SourceRouteStep` takes the next address as the
destination and records `me` (the router-id, the address of the unnumbered
outgoing interface, 4.2.2.2). It stops when the pointer points past the
route or the destination is not the router's. -/
inductive SourceRouteAdvance (me : BitVec 32) :
    BitVec 32 → Nat → List (BitVec 32) → BitVec 32 → Nat → List (BitVec 32) → Prop where
  | stop {dst : BitVec 32} {ptr : Nat} {route : List (BitVec 32)} :
      (dst ≠ me ∨ routeLen route < ptr) → SourceRouteAdvance me dst ptr route dst ptr route
  | step {ptr ptr' ptr'' : Nat} {route route' route'' : List (BitVec 32)}
      {dst' dst'' : BitVec 32} :
      ptr ≤ routeLen route → SourceRouteStep me ptr route me dst' ptr' route' →
      SourceRouteAdvance me dst' ptr' route' dst'' ptr'' route'' →
      SourceRouteAdvance me me ptr route dst'' ptr'' route''

/- RFC text (verbatim):
RFC 1812 5.2.4.1:
   A router MUST use the IP Destination Address, not the Ultimate
   Destination Address (the last address in the source route option),
   when determining how to handle a packet.
-/
/-- The first source route option, with its position in the options. A
datagram with more than one is in error (5.2.4.1), and "the effect on routing
of multiple Source Route options is implementation-specific" (RFC 1122
3.2.1.8(c)); the router follows the first. -/
def firstSourceRoute (os : List Ipv4Option) : Option (Nat × Ipv4Option) :=
  match os.findIdx? Ipv4Option.isSourceRoute with
  | some i => (os[i]?).map (i, ·)
  | none => none

/- RFC text (verbatim):
RFC 1812 5.2.3:
   o The packet is delivered locally and not considered for forwarding
      in the following cases:

      - The packet's destination address exactly matches one of the
         router's IP addresses,

      - The packet's destination address is a limited broadcast address
         ({-1, -1}), or

      - The packet's destination is an IP multicast address which is
         never forwarded (such as 224.0.0.1 or 224.0.0.2) and (at least)
         one of the logical interfaces associated with the physical
         interface on which the packet arrived is a member of the
         destination multicast group.

RFC 1812 5.2.3:
   o The packet is passed to the forwarder in all other cases.

RFC 1812 4.2.3.1:
   (2) SHOULD silently discard on receipt (i.e., do not even deliver to
        applications in the router) any packet addressed to 0.0.0.0 or {
        <Network-prefix>, 0 }.  If these packets are not silently
        discarded, they MUST be treated as IP broadcasts (see Section
        [5.3.5]).

RFC 1812 5.3.5.1:
   Limited broadcasts MUST NOT be forwarded.  Limited broadcasts MUST
   NOT be discarded.

RFC 1812 5.3.10:
   A router
   that forwards IP multicast packets is called a multicast router.
-/
/-- Where the local delivery decision sends a datagram. -/
inductive Class4 where
  /-- Delivered to the router. -/
  | local
  /-- Passed to the forwarder, with the IP Destination Address to route on,
  the source route option after advancing it (with its position), and whether
  the destination came from the source route. -/
  | forward (dst : BitVec 32) (sr : Option (Nat × Ipv4Option)) (fromRoute : Bool)
  /-- IP multicast for a group the router has not joined: this router is no
  multicast router, so it neither forwards nor delivers it. -/
  | otherGroup
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1812 5.2.3:
   A router MUST determine which of the these three cases
   applies using the following rules.

RFC 1812 5.3.5:
   o 0.0.0.0 is an obsolete form of the limited broadcast address
-/
/-- The local delivery decision of RFC 1812 5.2.3 for this router. Its only
address is the router-id; it knows no directed broadcast (no attached
prefix), so the hybrid cases of directed broadcasts do not arise; 0.0.0.0,
when not discarded, is a limited broadcast; it forwards no multicast, so a
multicast datagram is delivered when it joined the group and goes nowhere
otherwise. A datagram addressed to the router with an unexpired source route
is forwarded to the address the advanced route names, unless the route ends
at the router. -/
def Classify4 (cfg : Config) (d : Ipv4Datagram) : Class4 → Prop
  | .local =>
    (d.header.dst = cfg.routerId ∧
      ∀ i s, firstSourceRoute d.header.options = some (i, s) →
        ∀ ptr route, (s = .looseSourceRoute ptr route ∨ s = .strictSourceRoute ptr route) →
          ∃ ptr' route', SourceRouteAdvance cfg.routerId cfg.routerId ptr route cfg.routerId ptr' route') ∨
    v4IsLimitedBroadcast d.header.dst ∨ v4IsZeroBroadcast d.header.dst ∨
    (v4IsMulticast d.header.dst ∧ d.header.dst ∈ cfg.groups4)
  | .forward dst sr fromRoute =>
    (d.header.dst ≠ cfg.routerId ∧ ¬ v4IsLimitedBroadcast d.header.dst ∧
      ¬ v4IsZeroBroadcast d.header.dst ∧ ¬ v4IsMulticast d.header.dst ∧
      dst = d.header.dst ∧ sr = firstSourceRoute d.header.options ∧ fromRoute = false) ∨
    (d.header.dst = cfg.routerId ∧ dst ≠ cfg.routerId ∧ fromRoute = true ∧
      ∃ i ptr route ptr' route',
        (firstSourceRoute d.header.options = some (i, .looseSourceRoute ptr route) ∧
          SourceRouteAdvance cfg.routerId cfg.routerId ptr route dst ptr' route' ∧
          sr = some (i, .looseSourceRoute ptr' route')) ∨
        (firstSourceRoute d.header.options = some (i, .strictSourceRoute ptr route) ∧
          SourceRouteAdvance cfg.routerId cfg.routerId ptr route dst ptr' route' ∧
          sr = some (i, .strictSourceRoute ptr' route')))
  | .otherGroup => v4IsMulticast d.header.dst ∧ d.header.dst ∉ cfg.groups4

/-! ## IPv4: forwarding -/

/- RFC text (verbatim):
RFC 1812 5.3.7:
   An IP source address is invalid if it is a special IP address, as
   defined in 4.2.2.11 or 5.3.7, or is not a unicast address.

   An IP destination address is invalid if it is among those defined as
   illegal destinations in 4.2.3.1, or is a Class E address (except
   255.255.255.255).

RFC 1812 5.3.7:
   A router SHOULD NOT forward any packet that has an invalid IP source
   address or a source address on network 0.  A router SHOULD NOT
   forward, except over a loopback interface, any packet that has a
   source address on network 127.

RFC 1812 5.3.7:
   A router SHOULD NOT forward any packet that has an invalid IP
   destination address or a destination address on network 0.  A router
   SHOULD NOT forward, except over a loopback interface, any packet that
   has a destination address on network 127.
-/
/-- A martian (RFC 1812 5.3.7): a source on network 0 or 127, a limited
broadcast, multicast or Class E source (4.2.2.11's special addresses, and
those that are not unicast; the router knows no directed broadcast); a
destination on network 0 or 127, or Class E. -/
def Martian4 (d : Ipv4Datagram) (dst : BitVec 32) : Prop :=
  let s := d.header.src
  v4IsThisNetwork s ∨ v4IsLoopback s ∨ v4IsLimitedBroadcast s ∨ v4IsMulticast s ∨ v4IsClassE s ∨
  v4IsThisNetwork dst ∨ v4IsLoopback dst ∨ v4IsClassE dst

/- RFC text (verbatim):
RFC 1812 5.3.13.1:
   Unrecognized IP options in forwarded
   packets MUST be passed through unchanged.

RFC 1812 5.3.13.3:
   If the Stream Identifier option is present
   in a packet forwarded by the router, the option MUST be ignored and
   passed through unchanged.

RFC 1812 5.3.13.5:
   Routers MUST support the Record Route option in forwarded packets.

RFC 1812 5.3.13.6:
   Routers MUST support the timestamp option in forwarded packets.  A
   timestamp value MUST follow the rules given [INTRO:2].

   If the flags field = 3 (timestamp and prespecified address), the
   router MUST add its timestamp if the next prespecified address
   matches any of the router's IP addresses.

RFC 1812 5.3.13:
   No requirement listed below should be construed
   as requiring a router to insert its address into an option that has
   no remaining slot to insert it into.

RFC 1812 4.2.2.2:
   When a router inserts its address into such an
   option, it MUST use the IP address of the logical interface on which
   the packet is being sent.  Where this rule cannot be obeyed because
   the output interface has no IP address (i.e., is an unnumbered
   interface), the router MUST instead insert its router-id.
-/
/-- The options of a forwarded datagram, position by position (RFC 1812
5.3.13; the steps are `rfc/ip`'s): the source route followed (at position
`i` of `sr`) becomes the advanced one; Record Route records the router-id
(`RecordRouteStep`) unless the switch passes it through; Timestamp is stamped
(`TimestampStep`, with a time that follows RFC 1122 3.2.2.8, `StandardTime`,
`TimestampValue`) unless the switch passes flags 0 and 1 through; every other
option, recognized or not, is unchanged. -/
def RouterForwardedOptions (sw : Switches) (me : BitVec 32) (stamp : Option Nat)
    (clockMs : Nat) (sr : Option (Nat × Ipv4Option)) (before after : List Ipv4Option) : Prop :=
  before.length = after.length ∧
  ∀ (i : Nat) (op op' : Ipv4Option), before[i]? = some op → after[i]? = some op' →
    match sr with
    | some (k, s) =>
      if i = k then op' = s
      else RouterOptionStep sw me stamp clockMs op op'
    | none => RouterOptionStep sw me stamp clockMs op op'
where
  /-- One option that is not the source route being followed. -/
  RouterOptionStep (sw : Switches) (me : BitVec 32) (stamp : Option Nat) (clockMs : Nat)
      (op op' : Ipv4Option) : Prop :=
    match op with
    | .recordRoute ptr route =>
      if sw.recordRouteIgnore then op' = op
      else ∃ ptr' route', op' = .recordRoute ptr' route' ∧ RecordRouteStep ptr route me ptr' route'
    | .timestamp ptr oflw flag area =>
      if sw.timestampIgnore ∧ (flag = 0 ∨ flag = 1) then op' = op
      else ∃ ptr' oflw' area' ts, op' = .timestamp ptr' oflw' flag area' ∧
        StandardTime clockMs stamp ∧ TimestampValue stamp ts ∧
        TimestampStep ptr oflw flag area me ts ptr' oflw' area'
    | _ => op' = op

/- RFC text (verbatim):
RFC 791 3.1:
  If the timestamp data area is already full (the pointer exceeds
  the length) the datagram is forwarded without inserting the
  timestamp, but the overflow count is incremented by one.

RFC 791 3.1:
  If there is some room but not enough room for a full timestamp
  to be inserted, or the overflow count itself overflows, the
  original datagram is considered to be in error and is discarded.
  In either case an ICMP parameter problem message may be sent to
  the source host [3].
-/
/-- A Timestamp option the router processes is full and its overflow count
is already 15, so incrementing it overflows and the datagram is in error. -/
def TimestampOverflows (sw : Switches) (d : Ipv4Datagram) : Prop :=
  ∃ ptr oflw flag area, Ipv4Option.timestamp ptr oflw flag area ∈ d.header.options ∧
    ¬ (sw.timestampIgnore ∧ (flag = 0 ∨ flag = 1)) ∧ area.length + 4 < ptr ∧ oflw.toNat = 15

/- RFC text (verbatim):
RFC 791 3.2:
  Checksum

  The internet header checksum is recomputed if the internet header is
  changed.  For example, a reduction of the time to live, additions or
  changes to internet options, or due to fragmentation.

RFC 1812 5.2.5:
     Routers MUST ignore and MUST pass through unchanged the values of
     these reserved bits.  If a router fragments a packet, it MUST copy
     these bits into each fragment.

RFC 1812 5.2.1:
   (4) More generally, when a packet is delivered locally to the router,
        its IP header MUST NOT be modified in any way (except that a
        router may be required to insert a timestamp into any Timestamp
        options in the IP header).
-/
/-- The datagram the forwarder sends: the received one with the TTL
decreased (`Ipv4TtlForward`, no residence time known), the IP Destination
Address, the processed options (`RouterForwardedOptions`) and a new checksum;
every other field and the data unchanged (the TOS octet and the reserved
flag included). -/
def Forwarded4 (cfg : Config) (dec : Decision) (d : Ipv4Datagram) (dst : BitVec 32)
    (sr : Option (Nat × Ipv4Option)) (d' : Ipv4Datagram) : Prop :=
  Ipv4TtlForward none d d' ∧
  RouterForwardedOptions cfg.switches cfg.routerId dec.stamp dec.clockMs sr d.header.options
    d'.header.options ∧
  d'.payload = d.payload ∧
  d'.header = { d.header with dst := dst, ttl := d'.header.ttl, options := d'.header.options,
                              checksum := d'.header.checksum }

/- RFC text (verbatim):
RFC 791 3.1:
  Header Checksum:  16 bits

  A checksum on the header only.  Since some header fields change
  (e.g., time to live), this is recomputed and verified at each point
  that the internet header is processed.
-/
/-- `b` with its header checksum recomputed. -/
def rechecksum4 (b : Bytes) : Bytes :=
  withChecksum (b.take (v4HeaderLen b)) 10 ++ b.drop (v4HeaderLen b)

/- RFC text (verbatim):
RFC 1812 5.2.5:
     If a router fragments a packet, it MUST copy
     these bits into each fragment.
-/
/-- The octets `b` with the reserved flag set to `r` and the checksum
recomputed. -/
def withReserved (r : Bool) (b : Bytes) : Bytes :=
  if r then rechecksum4 (overwrite b 6 [b.getD 6 0 ||| 128]) else b

/- RFC text (verbatim):
RFC 1812 5.2.1.2:
   (9) The forwarder performs any necessary IP fragmentation, as
        described in Section [4.2.2.7].  Since this step occurs after
        outbound interface selection (step 5), all fragments of the same
        datagram will be transmitted out the same interface.

RFC 1812 5.2.6:
   A router MUST NOT reassemble any datagram before forwarding it.

RFC 1812 5.2.5:
     If a router fragments a packet, it MUST copy
     these bits into each fragment.
-/
/-- The octets the forwarder puts on port `p` for the forwarded datagram
`d'`: when it fits the link MTU, one packet that means `d'` exactly, whose
checksum is the one RFC 791 defines; otherwise, when DF is clear, the
fragments `rfc/ip`'s `Ipv4Fragmentation` allows, each with the received
reserved flag copied in. -/
def Out4 (cfg : Config) (p : Nat) (d' : Ipv4Datagram) (wires : List (Nat × Bytes)) : Prop :=
  ∃ pc, cfg.port p = some pc ∧
    if d'.header.totalLength.toNat ≤ pc.mtu then
      ∃ w, wires = [(p, w)] ∧ ipv4Meaning w = some d' ∧ w.length = v4TotalLength w ∧
        w.take (v4HeaderLen w) = withChecksum (w.take (v4HeaderLen w)) 10
    else
      d'.header.df = false ∧
      ∃ fs bs, Ipv4Fragmentation pc.mtu { d' with header := { d'.header with reservedFlag := false } } fs ∧
        List.Forall₂ Ipv4Encodes fs bs ∧ wires = bs.map (fun w => (p, withReserved d'.header.reservedFlag w))

/- RFC text (verbatim):
RFC 1812 5.2.1.2:
   (6) The forwarder verifies that forwarding the packet is permitted.
        The source and destination addresses should be valid, as
        described in Section [5.3.7] and Section [5.3.4] If the router
        supports administrative constraints on forwarding, such as those
        described in Section [5.3.9], those constraints must be
        satisfied.

   (7) The forwarder decrements (by at least one) and checks the
        packet's TTL, as described in Section [5.3.1].

RFC 1812 5.3.4:
   A router MUST NOT forward any packet that the router received as a
   Link Layer broadcast, unless it is directed to an IP Multicast
   address.  In this latter case, one would presume that link layer
   broadcast was used due to the lack of an effective multicast service.

   A router MUST NOT forward any packet which the router received as a
   Link Layer multicast unless the packet's destination address is an IP
   multicast address.

RFC 1812 5.3.8:
   If this
   filtering is enabled, the router MUST silently discard a packet if
   the interface on which the packet was received is not the interface
   on which a packet would be forwarded to reach the address contained
   in the source address.

RFC 1812 4.3.3.1:
   If a router cannot forward a packet because it has no routes at all
   (including no default route) to the destination specified in the
   packet, then the router MUST generate a Destination Unreachable, Code
   0 (Network Unreachable) ICMP message.

RFC 1812 5.2.4.3:
     If, after application of the pruning rules, the set of routes is
     empty (i.e., no routes were found), the packet MUST be discarded
     and an appropriate ICMP error generated (ICMP Bad Source Route if
     the IP Destination Address came from a source route option;
     otherwise, whichever of ICMP Destination Host Unreachable or
     Destination Network Unreachable is appropriate, as described in
     Section [4.3.3.1]).

RFC 1812 5.2.4.3:
      If the packet contains an SSRR, the router MUST discard the packet
      and reply with an ICMP Bad Source Route error.

RFC 1812 5.3.1:
   When a router forwards a packet, it MUST reduce the TTL by at least
   one.  If it holds a packet for more than one second, it MAY decrement
   the TTL by one for each second.

   If the TTL is reduced to zero (or less), the packet MUST be
   discarded, and if the destination is not a multicast address the
   router MUST send an ICMP Time Exceeded message, Code 0 (TTL Exceeded
   in Transit) message to the source.  Note that a router MUST NOT
   discard an IP unicast or broadcast packet with a non-zero TTL merely
   because it can predict that another router on the path to the
   packet's final destination will decrement the TTL to zero.

RFC 1812 5.2.7.3:
   A router MUST generate a Time Exceeded message Code 0 (In Transit)
   when it discards a packet due to an expired TTL field.

RFC 1191 4:
  When a router is unable to forward a datagram because it exceeds the
  MTU of the next-hop network and its Don't Fragment bit is set, the
  router is required to return an ICMP Destination Unreachable message
  to the source of the datagram, with the Code indicating
  "fragmentation needed and DF set".

RFC 1812 5.3.13.4:
   A router MAY implement a configuration option that, when
   enabled, causes all source-routed packets to be discarded.

RFC 1812 5.2.7.1:
   13 = Communication Administratively Prohibited - generated if a
        router cannot forward a packet due to administrative filtering;
-/
/-- What the forwarder may do with valid datagram `d` from arrival `a`, sent
on toward IP Destination Address `dst` with source route `sr` (`fromRoute`
when `dst` came from it). Each discard has its condition; forwarding needs
none of the conditions that require a discard to hold. A discard for
congestion is decided by `Arrives`, which knows the storage.

* `.address`: received as a link-layer broadcast or multicast (5.3.4), a
  martian with the checks on (5.3.7), or failing source validation when it is
  enabled (5.3.8). Silent, but for a martian, which may be answered with code
  13 (administrative filtering).
* `.sourceRoute`: the discard-all switch with a source route (5.3.13.4), with
  code 5 or 13 allowed; a strict source route in a packet not addressed to the
  router (5.2.2, a SHOULD), with its Parameter Problem allowed; a strict source
  route whose next address is not adjacent (5.2.4.3), with Bad Source Route
  required.
* `.noRoute`: no port at all for `dst`, with Destination Unreachable code 0
  required, Bad Source Route instead when `dst` came from a source route.
* `.ttl`: the TTL expires (`Ipv4TtlExpires`), with Time Exceeded required.
* `.header`: a processed Timestamp option overflows, with its Parameter
  Problem required (4.3.3.5).
* `.tooBig`: the forwarded datagram exceeds the link MTU with DF set, with
  code 4 carrying that MTU required.
* `.forward`: none of those, a port the routing rules allow, the datagram as
  `Forwarded4` makes it, put on that port as `Out4` says. -/
def Forward4 (cfg : Config) (st : State) (a : Arrival) (d : Ipv4Datagram) (dst : BitVec 32)
    (sr : Option (Nat × Ipv4Option)) (fromRoute : Bool) (dec : Decision)
    (p : Nat) (wires : List (Nat × Bytes)) : Prop :=
  let sw := cfg.switches
  let linkGroup := a.link != .unicast
  let srcBad := sw.sourceValidation = true ∧ ¬ NextHop4 cfg d.header.src a.port
  let groupDst := v4IsLimitedBroadcast dst ∨ v4IsZeroBroadcast dst ∨ v4IsMulticast dst
  let martian := sw.martianChecks = true ∧ Martian4 d dst
  let srPresent := (firstSourceRoute d.header.options).isSome
  let strictNotAdjacent := (∃ i ptr route, sr = some (i, .strictSourceRoute ptr route)) ∧
    adjacent4 cfg dst = []
  let noRoute := nextHops4 cfg dst = []
  let expired := Ipv4TtlExpires none d
  let overflow := TimestampOverflows sw d
  let none' := dec.origin = .nothing ∧ dec.originated = []
  match dec.fate with
  | .discard .address =>
    (linkGroup = true ∧ none') ∨ (srcBad ∧ none') ∨ (groupDst ∧ none') ∨
    (martian ∧ MayReport4 cfg st a (· = .rfc .commProhibited) dec.origin dec.originated)
  | .discard .sourceRoute =>
    linkGroup = false ∧ ¬ srcBad ∧ ¬ groupDst ∧ ¬ martian ∧
    ((sw.sourceRouteDiscard = true ∧ srPresent = true ∧
      MayReport4 cfg st a (fun c => c = .rfc .sourceRouteFailed ∨ c = .rfc .commProhibited)
        dec.origin dec.originated) ∨
     (d.header.dst ≠ cfg.routerId ∧ (∃ ptr route, Ipv4Option.strictSourceRoute ptr route ∈ d.header.options) ∧
      MayReport4 cfg st a (· = .strictNotOurs) dec.origin dec.originated) ∨
     (strictNotAdjacent ∧ MustReport4 cfg st a (· = .rfc .sourceRouteFailed) dec.origin dec.originated))
  | .discard .noRoute =>
    linkGroup = false ∧ ¬ srcBad ∧ ¬ groupDst ∧ ¬ martian ∧ noRoute ∧
    MustReport4 cfg st a (· = .rfc (if fromRoute then .sourceRouteFailed else .netUnreachable))
      dec.origin dec.originated
  | .discard .ttl =>
    linkGroup = false ∧ ¬ srcBad ∧ ¬ groupDst ∧ ¬ martian ∧ expired ∧
    MustReport4 cfg st a (fun c => ∃ k, c = .rfc (.ttlExpired k)) dec.origin dec.originated
  | .discard .header =>
    linkGroup = false ∧ ¬ srcBad ∧ ¬ groupDst ∧ ¬ martian ∧ overflow ∧
    MustReport4 cfg st a (· = .rfc .timestampOverflow) dec.origin dec.originated
  | .discard .tooBig =>
    linkGroup = false ∧ ¬ srcBad ∧ ¬ groupDst ∧ ¬ martian ∧
    ∃ d' pc, Forwarded4 cfg dec d dst sr d' ∧ NextHop4 cfg dst p ∧ cfg.port p = some pc ∧
      pc.mtu < d'.header.totalLength.toNat ∧ d.header.df = true ∧
      MustReport4 cfg st a (· = .rfc (.fragNeeded pc.mtu)) dec.origin dec.originated
  | .forward =>
    linkGroup = false ∧ ¬ srcBad ∧ ¬ groupDst ∧ ¬ martian ∧
    ¬ (sw.sourceRouteDiscard = true ∧ srPresent = true) ∧
    ¬ strictNotAdjacent ∧ ¬ noRoute ∧ ¬ expired ∧ ¬ overflow ∧ none' ∧
    NextHop4 cfg dst p ∧ ∃ d', Forwarded4 cfg dec d dst sr d' ∧ Out4 cfg p d' wires
  | _ => False

/-! ## IPv4: delivery to the router -/

/- RFC text (verbatim):
RFC 1812 4.2.2.11:
         Incoming datagrams with a source address of { 0, 0 } which are
         received for local delivery (see Section [5.2.3]), MUST be
         accepted if the router implements the associated protocol and
         that protocol clearly defines appropriate action to be taken.
         Otherwise, a router MUST silently discard any locally-delivered
         datagram whose source address is { 0, 0 }.

RFC 1812 4.2.2.11:
   A router MUST silently discard any received datagram containing an IP
   source address that is invalid by the rules of this section.

RFC 1812 5.3.4:
   A router SHOULD silently discard a packet that is received via a Link
   Layer broadcast but does not specify an IP multicast or IP broadcast
   destination address.

RFC 1812 4.2.3.1:
   (2) SHOULD silently discard on receipt (i.e., do not even deliver to
        applications in the router) any packet addressed to 0.0.0.0 or {
        <Network-prefix>, 0 }.

RFC 1812 4.3.3.6:
   A router MUST implement an ICMP Echo server function that receives
   Echo Requests sent to the router, and sends corresponding Echo
   Replies.  A router MUST be prepared to receive, reassemble and echo
   an ICMP Echo Request datagram at least as the maximum of 576 and the
   MTUs of all the connected networks.

   The Echo server function MAY choose not to respond to ICMP echo
   requests addressed to IP broadcast or IP multicast addresses.

RFC 1812 4.3.3.6:
   The IP source address in an ICMP Echo Reply MUST be the same as the
   specific-destination address of the corresponding ICMP Echo Request
   message.

   Data received in an ICMP Echo Request MUST be entirely included in
   the resulting Echo Reply.

RFC 1812 4.3.3.6:
   If a Source Route option is received in an ICMP Echo Request, the
   return route MUST be reversed and used as a Source Route option for
   the Echo Reply message, unless the router is aware of policy that
   would prevent the delivery of the message.

RFC 1812 4.3.2.5:
   An ICMP reply message MUST have its IP Precedence field set to the
   same value as the IP Precedence field in the ICMP request that
   provoked the reply.

RFC 1812 4.2.2.11:
   The term specific-destination address means the equivalent local IP
   address of the host.  The specific-destination address is defined to
   be the destination address in the IP header unless the header
   contains a broadcast or multicast address, in which case the
   specific-destination is an IP address assigned to the physical
   interface on which the datagram arrived.
-/
/-- A whole ICMP Echo Request (protocol 1, offset zero, no more fragments):
the Echo server answers it; a fragment goes to reassembly first, which is
`rfc/ip`'s host rules. -/
def EchoRequest4 (d : Ipv4Datagram) : Prop :=
  d.header.protocol.toNat = 1 ∧ Ipv4Whole d ∧ ChecksumVerifies d.payload ∧
    ∃ c id sq data, icmp4Meaning d.payload = some (.echo c id sq data)

/- RFC text (verbatim):
RFC 1812 4.3.3.6:
   A router MUST implement an ICMP Echo server function that receives
   Echo Requests sent to the router, and sends corresponding Echo
   Replies.
-/
/-- An Echo Reply to `d` sent as `wires`: `rfc/ip`'s `EchoReplyFor` with the
router-id as the specific destination (an unnumbered interface has no other
address) and the full data (the router fragments, 4.2.2.7), the request's
precedence, and the sending rules. -/
def Reply4 (cfg : Config) (st : State) (a : Arrival) (d : Ipv4Datagram) (o : Originated)
    (wires : List (Nat × Bytes)) : Prop :=
  ∃ out, o = .reply4 out ∧ EchoReplyFor cfg.routerId none d out ∧
    out.header.tos.toNat / 32 = d.header.tos.toNat / 32 ∧ Sends4 cfg st a out wires

/- RFC text (verbatim):
RFC 1122 3.2.2.1:
  A host SHOULD generate Destination Unreachable messages with
  code:

  2 (Protocol Unreachable), when the designated transport
  protocol is not supported; or
-/
/-- What the router may do with datagram `d` delivered to it: `.deliver`,
answering a whole Echo Request with the Echo Reply (required, except to a
broadcast or multicast destination) and allowed to answer another protocol
with Protocol Unreachable; or `.discard .address`, silently, when the source
is invalid or {0, 0} (required: delivery is then not allowed), when it came
as a link-layer broadcast to an address that is not broadcast or multicast,
or when it is for 0.0.0.0. -/
def Local4 (cfg : Config) (st : State) (a : Arrival) (d : Ipv4Datagram) (dec : Decision) : Prop :=
  let src := d.header.src
  let dst := d.header.dst
  let badSource := Ipv4SourceInvalid (host4 cfg) true src ∨ src.toNat = 0
  let groupDst := v4IsLimitedBroadcast dst ∨ v4IsZeroBroadcast dst ∨ v4IsMulticast dst
  match dec.fate with
  | .deliver =>
    ¬ badSource ∧
    (EchoRequest4 d → Reply4 cfg st a d dec.origin dec.originated ∨
      (dec.origin = .nothing ∧ dec.originated = [] ∧
        (groupDst ∨ ¬ ∃ o w, Reply4 cfg st a d o w ∧ Fits cfg st w))) ∧
    (¬ EchoRequest4 d →
      (d.header.protocol.toNat = 1 → dec.origin = .nothing ∧ dec.originated = []) ∧
      (d.header.protocol.toNat ≠ 1 → MayReport4 cfg st a (· = .rfc .protocolUnreachable) dec.origin dec.originated))
  | .discard .address =>
    (badSource ∨ (a.link = .broadcast ∧ ¬ groupDst) ∨ v4IsZeroBroadcast dst) ∧
    dec.origin = .nothing ∧ dec.originated = []
  | _ => False

/- RFC text (verbatim):
RFC 1812 5.2.1:
   (1) A router MUST verify the IP header, as described in section
        [5.2.2], before performing any actions based on the contents of
        the header.  This allows the router to detect and discard bad
        packets before the expenditure of other resources.

RFC 1812 5.2.1:
   (3) The router cannot check and decrement the TTL before checking
        whether the packet should be delivered to the router itself, for
        reasons mentioned in Section [4.2.2.9].

RFC 1812 4.2.2.9:
   Note in particular that a router MUST NOT check the TTL of a packet
   except when forwarding it.

RFC 1812 4.2.2.9:
   A router MUST NOT discard a datagram just because it was received
   with TTL equal to zero or one; if it is to the router and otherwise
   valid, the router MUST attempt to receive it.
-/
/-- The IPv4 rules for arrival `a` (`a.octets` with version 4): a header the
router may discard is discarded, with the errors RFC 1812 5.2.2 allows for
one that fails validation and the Parameter Problem RFC 1812 4.3.3.5
requires for any other header error; a valid datagram goes where the local
delivery decision sends it: to `Local4`, to `Forward4` on a port `p`
(`congestion` and evictions are `Arrives`'s), or, for a group the router has
not joined, nowhere (silently, RFC 1812 4.3.2.7: no error about IP
multicast). `p` and `wires` are the port and packets the forwarder chose. -/
def Ipv4Rules (cfg : Config) (st : State) (a : Arrival) (dec : Decision) (p : Nat)
    (wires : List (Nat × Bytes)) : Prop :=
  let b := a.octets
  (dec.fate = .discard .header ∧ Header4Discard b ∧
    (Passes5 b ∧ ¬ Truncated4 b → MustReport4 cfg st a (HeaderCauses4 b) dec.origin dec.originated) ∧
    (¬ (Passes5 b ∧ ¬ Truncated4 b) → MayReport4 cfg st a Validation4Causes dec.origin dec.originated)) ∨
  (¬ Header4Bad b ∧ ∃ d, ipv4Meaning b = some d ∧
    ((Classify4 cfg d .local ∧ Local4 cfg st a d dec) ∨
     (∃ dst sr fromRoute, Classify4 cfg d (.forward dst sr fromRoute) ∧
       Forward4 cfg st a d dst sr fromRoute dec p wires) ∨
     (Classify4 cfg d .otherGroup ∧ dec.fate = .discard .address ∧
       dec.origin = .nothing ∧ dec.originated = [])))

/-! ## IPv6 -/

/- RFC text (verbatim):
RFC 4291 2.5.6:
  Routers must not forward any packets with Link-Local source or
  destination addresses to other links.

RFC 4443 3.1:
  One specific case in which a Destination Unreachable message is sent
  with a code 3 is in response to a packet received by a router from a
  point-to-point link, destined to an address within a subnet assigned
  to that same link (other than one of the receiving router's own
  addresses).  In such a case, the packet MUST NOT be forwarded back
  onto the arrival link.
-/
/-- The outgoing link `p` for a packet that arrived on `arrival`, as `rfc/ip`
reads it: its MTU; each port is a link of its own, so leaving by another port
leaves the link (scope 2) and the interface (scope 1), while the router's
links form one zone for every larger scope; every link is point-to-point,
with no subnet assigned (the interfaces are unnumbered); the router's own
addresses. -/
def outLink6 (cfg : Config) (arrival p : Nat) (pc : PortConfig) : Ipv6OutLink where
  mtu := pc.mtu
  leavesZone s := s == 1 || (s == 2 && p != arrival)
  arrivalPointToPoint := true
  sameAsArrival := p == arrival
  destinationOnArrivalSubnet _ := false
  ownAddress a := a == cfg.address6 || cfg.ports.any (·.linkLocal6 == a)

/- RFC text (verbatim):
RFC 8200 4.4:
  If Segments Left is non-zero, the node must discard the packet and
  send an ICMP Parameter Problem, Code 0, message to the packet's
  Source Address, pointing to the unrecognized Routing Type.

RFC 8200 4.2:
  10 - discard the packet and, regardless of whether or not the
       packet's Destination Address was a multicast address, send an
       ICMP Parameter Problem, Code 2, message to the packet's
       Source Address, pointing to the unrecognized Option Type.

RFC 4443 3.4:
  If an IPv6 node processing a packet finds a problem with a field in
  the IPv6 header or extension headers such that it cannot complete
  processing the packet, it MUST discard the packet and SHOULD
  originate an ICMPv6 Parameter Problem message to the packet's source,
  indicating the type and location of the problem.
-/
/-- The report for discarding `b` with header error `e`: required when
`rfc/ip`'s `Ipv6Error.AllowedReport` does not allow silence, allowed
otherwise when the error has a Parameter Problem. -/
def HeaderReport6 (cfg : Config) (st : State) (a : Arrival) (e : Ipv6Error) (dec : Decision) : Prop :=
  let mc := v6IsMulticast (v6Dst a.octets)
  (e.AllowedReport mc .silent →
    (dec.origin = .nothing ∧ dec.originated = []) ∨
    (e.AllowedReport mc e.report ∧ Error6 cfg st a (· = .headerError e) dec.origin dec.originated)) ∧
  (¬ e.AllowedReport mc .silent → MustReport6 cfg st a (· = .headerError e) dec.origin dec.originated)

/- RFC text (verbatim):
RFC 4443 4.1:
  Every node MUST implement an ICMPv6 Echo responder function that
  receives Echo Requests and originates corresponding Echo Replies.

RFC 4443 4.2:
  An Echo Reply SHOULD be sent in response to an Echo Request message
  sent to an IPv6 multicast or anycast address.

RFC 8200 3:
  Hop Limit           8-bit unsigned integer.  Decremented by 1 by
                      each node that forwards the packet.  When
                      forwarding, the packet is discarded if Hop
                      Limit was zero when received or is decremented
                      to zero.  A node that is the destination of a
                      packet should not discard a packet with Hop
                      Limit equal to zero; it should process the
                      packet normally.
-/
/-- What the router may do with IPv6 packet `b` addressed to it: discard it
for a must-reject error, with the report `HeaderReport6` gives; discard it
when its source breaks a sender rule (`Ipv6HostDelivery`); or deliver it,
answering an ICMPv6 Echo Request with the Echo Reply (`Icmp6EchoReplyFor`,
required except to a multicast destination). -/
def Local6 (cfg : Config) (st : State) (a : Arrival) (dec : Decision) : Prop :=
  let b := a.octets
  let n := nodeAddrs cfg a.port
  let src := BitVec.ofNat 128 (v6Src b)
  let dst := BitVec.ofNat 128 (v6Dst b)
  let echo := ∃ p, ipv6Meaning cfg.v6 b = some p ∧ (∃ off, p.tail = .upper nhIcmpv6 off) ∧
    Icmp6ChecksumVerifies src dst p.body ∧
    ∃ c id sq data, icmp6Meaning p.body = some (.echoRequest c id sq data)
  let reply := fun (o : Originated) (w : List (Nat × Bytes)) => ∃ p out ident,
    ipv6Meaning cfg.v6 b = some p ∧ o = .reply6 out ident ∧
    Icmp6EchoReplyFor cfg.v6 n src dst p.body out ∧ Sends6 cfg st a out ident w
  match dec.fate with
  | .discard .header => ∃ e, Ipv6HasError cfg.v6 b e ∧ e.mandatory = true ∧ HeaderReport6 cfg st a e dec
  | .discard .address =>
    (∃ p, ipv6Meaning cfg.v6 b = some p ∧ Ipv6HostDelivery n true p.header false) ∧
    dec.origin = .nothing ∧ dec.originated = []
  | .deliver =>
    ¬ Ipv6MustReject cfg.v6 b ∧ ¬ Ipv6SourceInvalid true src ∧
    (echo → reply dec.origin dec.originated ∨
      (dec.origin = .nothing ∧ dec.originated = [] ∧
        (v6IsMulticast dst.toNat = true ∨ ¬ ∃ o w, reply o w ∧ Fits cfg st w))) ∧
    (¬ echo → dec.origin = .nothing ∧ dec.originated = [])
  | _ => False

/- RFC text (verbatim):
RFC 4443 3.1:
  A Destination Unreachable message SHOULD be generated by a router, or
  by the IPv6 layer in the originating node, in response to a packet
  that cannot be delivered to its destination address for reasons other
  than congestion.

RFC 4443 3.1:
  If the reason for the failure to deliver is that the destination is
  beyond the scope of the source address, the Code field is set to 2.

RFC 4443 3.2:
  A Packet Too Big MUST be sent by a router in response to a packet
  that it cannot forward because the packet is larger than the MTU of
  the outgoing link.

RFC 4443 3.3:
  If a router receives a packet with a Hop Limit of zero, or if a
  router decrements a packet's Hop Limit to zero, it MUST discard the
  packet and originate an ICMPv6 Time Exceeded message with Code 0 to
  the source of the packet.

RFC 8200 4.2:
  10 - discard the packet and, regardless of whether or not the
       packet's Destination Address was a multicast address, send an
       ICMP Parameter Problem, Code 2, message to the packet's
       Source Address, pointing to the unrecognized Option Type.

RFC 4443 2.4:
  (e.3) A packet destined to an IPv6 multicast address.  (There are
        two exceptions to this rule: (1) the Packet Too Big Message
        (Section 3.2) to allow Path MTU discovery to work for IPv6
        multicast, and (2) the Parameter Problem Message, Code 2
        (Section 3.4) reporting an unrecognized IPv6 option (see
        Section 4.2 of [IPv6]) that has the Option Type highest-
        order two bits set to 10).
-/
/-- What the router may do with IPv6 packet `b` it does not deliver to
itself, on port `p`: `rfc/ip`'s `Ipv6Forward` decides the outcome on the
outgoing link (Hop Limit, size, header errors in what a transit router reads,
the RFC 4291 address rules) and the reports follow it: Time Exceeded and
Packet Too Big required, header errors as `HeaderReport6` says, code 2 for a
link-local source sent beyond its link and code 3 allowed. Multicast is not
forwarded (no multicast routing), though non-scope-0 multicast packets with
transit Hop-by-Hop header errors are still reported per RFC 8200 4.2 and
RFC 4443 2.4(e.3). With no route, the packet is discarded, Destination
Unreachable code 0 allowed. -/
def Forward6 (cfg : Config) (st : State) (a : Arrival) (dec : Decision) (p : Nat)
    (wires : List (Nat × Bytes)) : Prop :=
  let b := a.octets
  let dst := BitVec.ofNat 128 (v6Dst b)
  let none' := dec.origin = .nothing ∧ dec.originated = []
  let transitErrs := ipv6TransitErrors cfg.v6 cfg.inspectHopByHop b
  if dst.toNat = v6Unspecified ∨ dst.toNat = v6Loopback ∨
     (v6IsMulticast dst.toNat = true ∧ v6MulticastScope dst.toNat = 0) then
    dec.fate = .discard .address ∧ none'
  else if transitErrs ≠ [] then
    dec.fate = .discard .header ∧ ∃ e ∈ transitErrs, HeaderReport6 cfg st a e dec
  else if v6IsMulticast dst.toNat = true ∨ v6IsLinkLocal dst.toNat = true then
    dec.fate = .discard .address ∧ none'
  else if nextHops6 cfg dst = [] then
    dec.fate = .discard .noRoute ∧
      MayReport6 cfg st a
        (if v6IsLinkLocal (v6Src b) = true then (· = .beyondScope) else (· = .noRoute))
        dec.origin dec.originated
  else
    p ∈ nextHops6 cfg dst ∧ ∃ pc, cfg.port p = some pc ∧
      let link := outLink6 cfg a.port p pc
      match dec.fate with
      | .forward => ∃ out, Ipv6Forward cfg.v6 cfg.inspectHopByHop link b (.forward out) ∧
          wires = [(p, out)] ∧ none'
      | .discard .ttl => Ipv6Forward cfg.v6 cfg.inspectHopByHop link b .timeExceeded ∧
          MustReport6 cfg st a (· = .hopLimitExceeded) dec.origin dec.originated
      | .discard .tooBig => Ipv6Forward cfg.v6 cfg.inspectHopByHop link b (.packetTooBig pc.mtu) ∧
          MustReport6 cfg st a (· = .tooBig pc.mtu) dec.origin dec.originated
      | .discard .header => ∃ e, Ipv6Forward cfg.v6 cfg.inspectHopByHop link b (.headerError e) ∧
          HeaderReport6 cfg st a e dec
      | .discard .address =>
        (Ipv6Forward cfg.v6 cfg.inspectHopByHop link b .addressUnreachable ∧
          MayReport6 cfg st a (· = .addressUnreachable) dec.origin dec.originated) ∨
        (Ipv6Forward cfg.v6 cfg.inspectHopByHop link b .discard ∧
          MayReport6 cfg st a (fun c => c = .beyondScope ∧ v6IsLinkLocal (v6Src b) = true ∧
            v6IsLinkLocal (v6Dst b) = false ∧ p ≠ a.port) dec.origin dec.originated)
      | _ => False

/- RFC text (verbatim):
RFC 8200 4:
  Extension headers (except for the Hop-by-Hop Options header) are not
  processed, inserted, or deleted by any node along a packet's delivery
  path, until the packet reaches the node (or each of the set of nodes,
  in the case of multicast) identified in the Destination Address field
  of the IPv6 header.
-/
/-- The IPv6 rules for arrival `a` (`a.octets` with version 6): a packet too
short for the IPv6 header is discarded silently (`rfc/ip`'s `truncated`
reports nothing); one for the router (`Ipv6DestinedForNode`) goes to
`Local6`; the others to `Forward6`. -/
def Ipv6Rules (cfg : Config) (st : State) (a : Arrival) (dec : Decision) (p : Nat)
    (wires : List (Nat × Bytes)) : Prop :=
  let b := a.octets
  let mine := Ipv6DestinedForNode (nodeAddrs cfg a.port) true (BitVec.ofNat 128 (v6Dst b))
  (b.length < 40 ∧ dec.fate = .discard .header ∧ dec.origin = .nothing ∧ dec.originated = []) ∨
  (40 ≤ b.length ∧ mine ∧ Local6 cfg st a dec) ∨
  (40 ≤ b.length ∧ ¬ mine ∧ Forward6 cfg st a dec p wires)

/-! ## One arrival and one handover -/

/- RFC text (verbatim):
RFC 1812 5.2.2:
   (3) The IP version number must be 4.  If the version number is not 4
        then the packet may be another version of IP, such as IPng or
        ST-II.

RFC 1812 5.2.2:
   These rules (and this entire document) apply only to version 4 of the
   Internet Protocol.  These rules should not be construed as
   prohibiting routers from supporting other versions of IP.
   Furthermore, if a router can truly classify a packet as being some
   other version of IP then it ought not treat that packet as an error
   packet within the context of this memo.
-/
/-- The rules for the arrival before storage: IPv4 by RFC 1812, IPv6 by RFC
8200 and RFC 4443, and any other version (or no octets) silently discarded
as failing RFC 1812 5.2.2's third test. `p` and `wires` are where the
forwarder would put the packet. -/
def Decides (cfg : Config) (st : State) (a : Arrival) (dec : Decision) (p : Nat)
    (wires : List (Nat × Bytes)) : Prop :=
  let b := a.octets
  if b ≠ [] ∧ v4Version b = 4 then Ipv4Rules cfg st a dec p wires
  else if b ≠ [] ∧ v6Version b = 6 then Ipv6Rules cfg st a dec p wires
  else dec.fate = .discard .header ∧ dec.origin = .nothing ∧ dec.originated = []

/- RFC text (verbatim):
RFC 1812 5.3.6:
  When a router receives a packet beyond its storage capacity it must
  (by definition, not by decree) discard it or some other packet or
  packets.  Which packet to discard is the subject of much study but,
  unfortunately, little agreement so far.

RFC 1812 5.3.6:
  A router MAY discard the packet it has just received; this is the
  simplest but not the best policy.

RFC 4443 3.1:
  (An ICMPv6 message MUST NOT be generated if a
  packet is dropped due to congestion.)

RFC 1812 5.3.6:
  As described in Section [4.3.3.3], this document recommends that a
  router SHOULD NOT send a Source Quench to the sender of the packet
  that it is discarding.
-/
/-- One arrival, by the rules (RFC 1812, RFC 8200, RFC 4443):

* the port is one of the router's and time does not run back;
* the decision is one `Decides` allows, with the forwarder's port `p` and
  packets `wires`; a forward puts exactly `wires` on storage, and a
  `.congestion` discard is allowed only when the forwarder would forward
  (`Decides` allows `.forward` with the same `p` and `wires`) and port `p`'s
  storage cannot take them, and it originates nothing (no Source Quench, RFC
  6633 3; no ICMPv6, RFC 4443 3.1);
* every packet put on storage is on a port; packets taken out of storage
  (`evicted`) are waiting there, and only on a port whose storage could not
  take what this arrival puts on it ("discard it or some other packet");
  afterwards every port's storage holds at most its capacity;
* the state after: each port's storage less what was taken out, then what
  was put on, in order; the time of an originated error recorded; the
  originated datagram recorded with its time. -/
def Arrives (cfg : Config) (st : State) (a : Arrival) (dec : Decision) (st' : State) : Prop :=
  a.port < cfg.ports.length ∧ (∀ t ∈ st.errors, t ≤ a.time) ∧
  (∀ x ∈ st.sent4, x.1 ≤ a.time) ∧ (∀ x ∈ st.sent6, x.1 ≤ a.time) ∧
  (∃ p wires,
    ((dec.fate ≠ .discard .congestion ∧ Decides cfg st a dec p wires) ∨
     (dec.fate = .discard .congestion ∧ Decides cfg st a { dec with fate := .forward } p wires ∧
      dec.origin = .nothing ∧ dec.originated = [] ∧
      ∃ pc, cfg.port p = some pc ∧ pc.storage < (st.waiting p).length + wires.length)) ∧
    dec.forwarded = (if dec.fate = .forward then wires else [])) ∧
  (∀ w ∈ dec.outputs, w.1 < cfg.ports.length) ∧
  (∀ p < cfg.ports.length, ∃ pc, cfg.port p = some pc ∧
    (onPort p dec.evicted).Subperm (st.waiting p) ∧
    (onPort p dec.evicted ≠ [] → pc.storage < (st.waiting p).length + (onPort p dec.outputs).length) ∧
    (st'.waiting p).length ≤ pc.storage) ∧
  (∀ w ∈ dec.evicted, w.1 < cfg.ports.length) ∧
  st'.queues.length = st.queues.length ∧
  (∀ p < cfg.ports.length,
    st'.waiting p = (st.waiting p).diff (onPort p dec.evicted) ++ onPort p dec.outputs) ∧
  st'.errors = (match dec.origin with
    | .error4 _ | .error6 _ => st.errors ++ [a.time]
    | _ => st.errors) ∧
  st'.sent4 = (match dec.origin with
    | .error4 out | .reply4 out => st.sent4 ++ [(a.time, out)]
    | _ => st.sent4) ∧
  st'.sent6 = (match dec.origin with
    | .reply6 out (some i) =>
      st.sent6 ++ [(a.time, BitVec.ofNat 128 (v6Src out), BitVec.ofNat 128 (v6Dst out), i, out)]
    | _ => st.sent6)

/- RFC text (verbatim):
RFC 1812 5.3.3.1:
   Precedence-ordered queue service means that when a packet is selected
   for output on a (logical) link, the packet of highest precedence that
   has been queued for that link is sent.
-/
/-- A neighbor takes packet `w` from port `p`'s storage. The RFCs fix no
order of service for a router without precedence-ordered queue service (a
SHOULD, 5.3.3.1), so any waiting packet may go; it leaves storage. -/
def Hands (cfg : Config) (st : State) (p : Nat) (w : Bytes) (st' : State) : Prop :=
  p < cfg.ports.length ∧ w ∈ st.waiting p ∧
  st'.queues.length = st.queues.length ∧
  (∀ q < cfg.ports.length, st'.waiting q = if q = p then (st.waiting p).erase w else st.waiting q) ∧
  st'.errors = st.errors ∧ st'.sent4 = st.sent4 ∧ st'.sent6 = st.sent6

/-! ## Facts about the rules -/

/- RFC text (verbatim):
RFC 1812 5.3.13.4:
   However,
   such an option MUST NOT be enabled by default.
-/
/-- The required defaults: source routes forwarded, Record Route and
Timestamp processed, martian checks performed, source validation off. -/
theorem rfcDefaults_values :
    Switches.rfcDefaults.sourceRouteDiscard = false ∧ Switches.rfcDefaults.recordRouteIgnore = false ∧
    Switches.rfcDefaults.timestampIgnore = false ∧ Switches.rfcDefaults.martianChecks = true ∧
    Switches.rfcDefaults.sourceValidation = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/- RFC text (verbatim):
RFC 1812 4.3.2.7:
   NOTE: THESE RESTRICTIONS TAKE PRECEDENCE OVER ANY REQUIREMENT
   ELSEWHERE IN THIS DOCUMENT FOR SENDING ICMP ERROR MESSAGES.
-/
/-- The envelope of the RFC 1812 5.2.2 Parameter Problems is `rfc/ip`'s: with
a cause whose message `Icmp4ErrorFor` allows, it is `Icmp4ErrorResponse`. -/
theorem envelope4_response (cfg : Config) (a : Arrival) (pointer : Nat) (c : Icmp4Cause)
    (out : Ipv4Datagram) (x : Icmp4Message) (h : Envelope4 cfg a pointer out x)
    (hc : Icmp4ErrorFor (ctx4 cfg) (arr4 a).octets c x) :
    Icmp4ErrorResponse (ctx4 cfg) (arr4 a) c out x := by
  obtain ⟨⟨trusted, hl⟩, notSup, src, maySend, whole, enc, proto, dst, encx, q, hx, quote⟩ := h
  subst hx
  refine ⟨Or.inl trusted, fun _ short => absurd hl (Nat.not_le.mpr short), notSup, id, src, maySend,
    whole, enc, proto, dst, encx, hc, quote⟩

/- RFC text (verbatim):
RFC 1812 5.3.5.1:
   Limited broadcasts MUST NOT be forwarded.  Limited broadcasts MUST
   NOT be discarded.
-/
/-- A limited broadcast is never passed to the forwarder. -/
theorem limitedBroadcast_not_forwarded (cfg : Config) (d : Ipv4Datagram)
    (h : v4IsLimitedBroadcast d.header.dst) (dst : BitVec 32) (sr : Option (Nat × Ipv4Option))
    (fromRoute : Bool) (hId : cfg.routerId ≠ d.header.dst) :
    ¬ Classify4 cfg d (.forward dst sr fromRoute) := by
  intro hc
  rcases hc with ⟨_, nb, _⟩ | ⟨eq, _⟩
  · exact nb h
  · exact hId eq.symm

/- RFC text (verbatim):
RFC 1812 4.3.2.7:
   o A packet sent as a Link Layer broadcast or multicast, or
-/
/-- No ICMP error is ever sent about a packet that arrived as a link-layer
multicast. -/
theorem no_error_about_link_multicast (cfg : Config) (st : State) (a : Arrival)
    (hm : a.link = .multicast) (causes : Cause4 → Prop) (o : Originated)
    (w : List (Nat × Bytes)) : ¬ Error4 cfg st a causes o w := by
  rintro ⟨c, out, x, -, -, hr, -⟩
  have sup : Icmp4ErrorSuppressed true (fun _ => False) (arr4 a) :=
    Or.inr ⟨rfl, by simp [Ipv4Arrival.linkLayerMulticast, arr4, hm]⟩
  cases c with
  | rfc c => exact hr.2.2.1 sup
  | truncated => exact hr.2.2.1 sup
  | strictNotOurs => exact hr.2.2.1 sup

end FictionetSpec.Router

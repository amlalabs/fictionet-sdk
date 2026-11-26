import UdpProtoSpec
import UdpEphemeralSpec
import StackBoundary

/-!
# UDP host behavior, written from the RFC text alone

`UdpProtoSpec` states what one UDP datagram is on the wire, what a receiver
may do with one, and which octets a sender may produce. This file states the
rest of what the RFCs require of a host's UDP: the port table, ICMP errors,
IP options, TTL and TOS, the source address, the IP/transport interface
calls, and when UDP may ask IP for an ICMP Port Unreachable. Each rule quotes
the RFC sentence it states, copied from the RFC text.

The host is described by what crosses its two interfaces: what IP hands up
(an `Arrival`, an `IcmpError`), what an application asks (a `SendRequest`,
a `Query`, a bind), and what UDP gives in return (an `ArrivalResult`, an
`IcmpResult`, a `SendOutcome`, a `Reply`, a `BindOutcome`). For each, an
`...Allowed` relation states every outcome the RFCs allow, and an
`...Recommended` relation adds the SHOULDs.

## MUST and MUST NOT index

| RFC section | Mandatory requirement | Definition stating it |
| --- | --- | --- |
| 768 Fields | Destination Port has a meaning within the context of a destination address: a datagram goes to the receive port of its destination port at its destination address | `ReceivePort.Receives`, `ArrivalAllowed` |
| 768 Fields; 1122 4.1.3.4, 4.1.3.6; 8200 8.1 | A datagram given to an application is one the wire rules accept, with that meaning | `ArrivalAllowed` (`Udp.Receive`) |
| 1122 4.1.3.2 | Pass every received IP option to the application, unchanged | `ArrivalAllowed` (`deliver`) |
| 1122 4.1.3.2; 4.1.4 | The application gives the IP options, TTL and TOS of a send; UDP passes them to IP unchanged | `SendRequest`, `SendAllowed` (`sent`) |
| 1122 4.1.3.3; 6633 5; 4443 2.4 (a), (d) | Pass every ICMP error from IP to the application that sent the reported datagram, whole; silently discard ICMP Source Quench | `IcmpError`, `sourceQuench`, `IcmpAllowed` |
| 6936 4 item 10 | Act on an ICMPv6 message about a zero-checksum datagram only after checking that this node sent it; discard it when the check fails | `IcmpActOk`, `IcmpAllowed` (`Udp.IcmpActAllowed`) |
| 1122 4.1.3.4 | Silently discard a datagram whose checksum is nonzero and invalid: no delivery and no ICMP message | `ArrivalAllowed` (`unclaimed` needs an acceptable datagram) |
| 1122 4.1.3.5 | Pass the specific-destination address up | `ArrivalAllowed` (`Udp.Delivered.specificDestination`, `Udp.SpecificDestinationValid`) |
| 1122 4.1.3.5 | The application can name the source address of a send or leave it unspecified | `SendRequest.source`, `SendAllowed` |
| 1122 4.1.3.6; 3.2.1.3; 4291 2.5.3, 2.7 | Discard a datagram from an invalid source, by UDP or by IP | `addressInvalidAsSource`, `SourceFacts`, `InvalidSource`, `Arrival.ctx` |
| 1122 4.1.3.6; 3.2.1.3 | The source of a sent datagram is one of the host's addresses, not a broadcast or multicast address, except during an initialization procedure | `SourceOk`, `SendAllowed`, `SourceAnswerOk` |
| 1122 4.1.4; 3.4 | The full IP/transport interface: GET_SRCADDR, GET_MAXSIZES, ADVISE_DELIVPROB, RECV_ICMP, with IP's answers | `Query`, `Reply`, `QueryAllowed`, `IcmpAllowed` |
| 1122 4.1.3.5 (summary table) | "Applic layer can specify Local IP addr", "Applic layer specify wild Local IP addr" | `ReceivePort.address`, `BindRequest`, `BindAllowed`, `SendRequest.source` |
| 6056 2.2, 3.5 | A request that names no port gets an ephemeral port that gives unique five-tuples, selected by the host's algorithm, or ERROR | `BindRequest.port`, `BindAllowed`, `BindRefusal.noEphemeralPort`, `ReceivePort.Unique` (`Udp.Ephemeral.SelectsFor`) |
| 6056 5 | "Systems that support numerous applications resulting in large lists of unavailable ports, or that use the IANA Registered Ports without modification, MUST NOT use Algorithm 1." | `BindAllowed` (`Udp.Ephemeral.Facts.Permitted`) |
| 768 User Interface; 1122 4.1.1, 4.1.3.2, 4.1.3.5; 8085 5 | An acceptable datagram that a receive port takes is delivered to one, with its options and specific destination, unless that port's receive buffer overflows: it still holds data the application has not received | `ArrivalAllowed` (`lost` needs `State.Waiting`) |
| 768 User Interface; 1122 4.1.4, 3.4 RECV | Receive operations on the receive ports return the data octets UDP gave them, with what RECV returns | `ReceiveAllowed`, `Step` |
| 768 User Interface; 8085 5 | The receive ports change only by the application creating or closing one | `Step` |
| 1122 3.3.3 | Without local fragmentation, no datagram larger than MMS_S is sent | `SendFacts.mmsS`, `SendAllowed` |
| 1122 3.2.2; 4443 2.4 (e) | No ICMP error for a datagram to a broadcast or multicast address, sent as a link-layer broadcast, or from a source that is not a single host | `IcmpErrorForbidden`, `ArrivalAllowed` (`unclaimed`) |
| 1191 6.2; 8201 5.2; 1122 4.1.3.3 | The packetization layers must be notified about decreases in the PMTU: a Packet Too Big or Fragmentation Needed about a datagram a receive port sent reaches that port as an ICMP error; sends are bounded by IP's MMS_S, which follows the PMTU, and a larger send fails with IP's error indication; GET_MAXSIZES gives IP's MMS_S | `PathTooBig`, `IcmpAllowed`, `too_big_reaches_sender`, `SendFacts.mmsS`, `Step` (`sendError`), `QueryAllowed` |
| 6936 4 item 4 | IPv6 nodes MUST provide a per-datagram method to require a UDP checksum at any time | `SendRequest.requireChecksum`, `sendCtx`, `Udp.MayOmitChecksum` |
| 1122 4.1.4; 1122 3.4; 791 3.3 | The application interface to UDP MUST provide the full services of the IP/transport interface, including `SEND => result` error indications | `SendErrorResult`, `Step` (`sendError`) |

## SHOULD and MAY index

| RFC section | Recommendation or option | Definition stating it |
| --- | --- | --- |
| 1122 4.1.3.1 | SHOULD send ICMP Port Unreachable for a datagram to a port with no receiver | `ArrivalRecommended` |
| 1122 4.1.3.5 | SHOULD communicate the chosen source address to the application | `SendRecommended` |
| 1122 4.1.4 | MAY pass the received TOS up | `ArrivalAllowed` (`deliver`, `tos`) |
| 6633 8 | SHOULD log a discarded Source Quench as a security fault | `IcmpRecommended` |
| 8085 5.1 | A receiver SHOULD NOT bind to port zero | `BindRecommended`, `BindRefusal.portZero` |
| 6056 3.2, 3.3 | The whole range 1024-65535; ports of local services left out; only those registered ports left out; an obfuscating algorithm | `Udp.Ephemeral.Facts.Recommended` |
| 6056 2.2 | check_suitable_port may also refuse a port in use, or one on the host's list | `ReceivePort.InUse` (`Udp.Ephemeral.SuitableCheck`) |
| 8200 8.1; 6936 4 items 8, 9 | Log a discarded IPv6 zero checksum apart from the standard log | `ArrivalRecommended` (`Udp.ReceiveRecommended`) |
| 8085 5.1 | A sender SHOULD NOT use source port zero | `SendRecommended` (`Udp.EncodesRecommended`) |
| 8085 5 | A datagram may be lost at the destination when the receive buffer overflows | `ArrivalAllowed` (`lost`, `State.Waiting`) |
| 8085 5, 5.1 | A receive port may filter on the one remote address and port the application names | `ReceivePort.remote`, `ReceivePort.FromRemote` |
| 1191 3; 8201 4 | Hosts may detect increases in the PMTU | `ProbeResult`, `Step` (`probeDue`) |
## Left out, with the reason

* RFC 1122 4.1.3.1, "UDP well-known ports follow the same rules as TCP
  well-known ports; see Section 4.2.2.1 below." Section 4.2.2.1 states no
  requirement: “DISCUSSION: TCP reserves port numbers in the range 0-255
  for "well-known" ports, used to access services that are standardized
  across the Internet. The remainder of the port space can be freely
  allocated to application processes.” (RFC 1122 4.2.2.1).
* The 3.2.2 cases that cannot reach UDP: "an ICMP error message" (RFC 1122
  3.2.2; UDP receives none as a datagram) and "a non-initial fragment" (RFC
  1122 3.2.2; IP hands UDP reassembled datagrams, RFC 1122 3.2.1.4). ICMP
  rate limits (RFC 1122 3.2.2, RFC 4443 2.4 (f)) are IP's: IP sends the
  message.
* Sentences addressed to applications, not to UDP: "A request/response
  application that uses UDP should use a source address for the response that
  is the same as the specific destination address of the request" (RFC 1122
  4.1.3.5 DISCUSSION). RFC 8085 3.2 (path MTU, which GET_MAXSIZES serves);
  RFC 8085 3.1.7 (ECN, which the received TOS serves); RFC 8085 5.1 on
  source port randomization ("UDP applications should follow the same
  technique").
* The ICMP error that IP finds no UDP datagram in (RFC 4443 2.4 (d): "In
  cases where it is not possible to retrieve the upper-layer protocol type
  from the ICMPv6 message, the ICMPv6 message is silently dropped after any
  IPv6-layer processing"): it never reaches UDP.
-/

namespace Udp.Host

/-! ## Addresses (RFC 1122 3.2.1.3, RFC 8200 8.1, RFC 4291) -/

/-- An IP address at the IP/transport interface: 32 bits for IPv4 (RFC 768
pseudo-header), 128 bits for IPv6 (RFC 8200 8.1). -/
inductive Address where
  | v4 (octets : Bytes) (four : octets.length = 4)
  | v6 (octets : Bytes) (sixteen : octets.length = 16)
  deriving DecidableEq

def Address.octets : Address → Bytes
  | .v4 o _ => o
  | .v6 o _ => o

def Address.isV4 : Address → Bool
  | .v4 _ _ => true
  | .v6 _ _ => false

/-- Both addresses are of one IP version. -/
def Address.sameFamily (a b : Address) : Bool := a.isV4 == b.isV4

/-- The source and destination of one IP header (RFC 768, IP Interface), as
the wire rules take them; none when the families differ. -/
def ipAddrs : Address → Address → Option IpAddrs
  | .v4 s hs, .v4 d hd => some (.v4 s d hs hd)
  | .v6 s hs, .v6 d hd => some (.v6 s d hs hd)
  | _, _ => none

def srcOf : IpAddrs → Address
  | .v4 s _ hs _ => .v4 s hs
  | .v6 s _ hs _ => .v6 s hs

def dstOf : IpAddrs → Address
  | .v4 _ d _ hd => .v4 d hd
  | .v6 _ d _ hd => .v6 d hd

/-- RFC 1122 3.2.1.3: "Class D addresses are used for IP multicasting".
Class D is first octet 224 to 239. RFC 4291 2.7: "binary 11111111 at the
start of the address identifies the address as being a multicast address". -/
def Address.multicast : Address → Bool
  | .v4 o _ =>
      match o.head? with
      | some first => 224 ≤ first.toNat && first.toNat ≤ 239
      | none => false
  | .v6 o _ =>
      match o.head? with
      | some first => first.toNat == 255
      | none => false

/-- RFC 1122 3.2.1.3 (c): "{ -1, -1 } Limited broadcast. It MUST NOT be used
as a source address." IPv6 has no broadcast. -/
def Address.limitedBroadcast : Address → Bool
  | .v4 o _ => o.all (fun x => x.toNat == 255)
  | .v6 _ _ => false

/-- A multicast or limited-broadcast address: the group addresses UDP can
recognize from the address alone. -/
def Address.groupAddress (a : Address) : Bool := a.multicast || a.limitedBroadcast

/-- "{ 127, <any> } Internal host loopback address. Addresses of this form
MUST NOT appear outside a host." (RFC 1122 3.2.1.3 (g)). RFC 4291 2.5.3:
the loopback address is 0:0:0:0:0:0:0:1. -/
def Address.loopback : Address → Bool
  | .v4 o _ => o.head? == some 127
  | .v6 o _ => o == List.replicate 15 0 ++ [1]

/-- The all-zero address: { 0, 0 } "This host on this network" (RFC 1122
3.2.1.3 (a)); RFC 4291 2.5.2, the IPv6 unspecified address. -/
def Address.zero (a : Address) : Bool := a.octets.all (fun x => x.toNat == 0)

/-- RFC 1122 3.2.1.3: "Class E addresses are reserved for experimental use".
Class E is first octet 240 to 255. -/
def Address.classE : Address → Bool
  | .v4 o _ =>
      match o.head? with
      | some first => 240 ≤ first.toNat
      | none => false
  | .v6 _ _ => false

/-! ## Invalid source addresses (RFC 1122 4.1.3.6) -/

/-- What only IP can tell about a source address, because it needs the
address masks or the arrival interface (RFC 1122 3.2.1.3).
* `directedBroadcast`: the IPv4 source is a directed broadcast, forms (d)
  { <Network-number>, -1 }, (e) { <Network-number>, <Subnet-number>, -1 }
  and (f) { <Network-number>, -1, -1 }: "It MUST NOT be used as a source
  address." Telling these apart needs "an address mask of the form:
  {-1, -1, 0} associated with each of the host's local IP addresses".
* `fromOutside`: the datagram arrived on a network interface, not from inside
  the host (RFC 1122 3.2.1.3 (g); RFC 4291 2.5.3).
* `anycast`: the IPv6 source is "an address known by the ICMP message
  originator to be an IPv6 anycast address" (RFC 4443 2.4 (e.6)). -/
structure SourceFacts where
  directedBroadcast : Bool := false
  fromOutside : Bool := true
  anycast : Bool := false

/-- The invalid sources UDP can recognize from the address alone: broadcast
and multicast.

RFC 1122 4.1.3.6: "A UDP datagram received with an invalid IP source address
(e.g., a broadcast or multicast address) must be discarded by UDP or by the
IP layer (see Section 3.2.1.3)."

RFC 1122 3.2.1.3: "When a host sends any datagram, the IP source address MUST
be one of its own IP addresses (but not a broadcast or multicast address)."

RFC 4291 2.7: "Multicast addresses must not be used as source addresses in
IPv6 packets or appear in any Routing header." -/
def addressInvalidAsSource (a : Address) : Bool := a.groupAddress

/-- Every source address invalid by RFC 1122 3.2.1.3 and RFC 4291: the
broadcast and multicast forms, a directed broadcast (which IP's masks
decide), and a loopback address from outside the host.

RFC 1122 3.2.1.3: "A host MUST silently discard an incoming datagram
containing an IP source address that is invalid by the rules of this
section. This validation could be done in either the IP layer or by each
protocol in the transport layer."

RFC 4291 2.5.3: "The loopback address must not be used as the source address
in IPv6 packets that are sent outside of a single node."

The zero forms (a) and (b) are not invalid sources: "MUST NOT be sent,
except as a source address as part of an initialization procedure by which
the host learns its own IP address." -/
def InvalidSource (f : SourceFacts) (a : Address) : Bool :=
  addressInvalidAsSource a || (a.isV4 && f.directedBroadcast) || (f.fromOutside && a.loopback)

/-! ## The receive ports (RFC 768 User Interface, Fields) -/

/-- RFC 768 User Interface: "A user interface should allow the creation of
new receive ports". RFC 768 Fields: "Destination Port has a meaning within
the context of a particular internet destination address." A receive port
names its port within one local address, or within every local address
(`address = none`): RFC 1122 4.1.5 lists "Applic layer can specify Local IP
addr" and "Applic layer specify wild Local IP addr" as MUSTs of 4.1.3.5.

A receive port may also name the one remote address and port it takes
datagrams from (`remote`), when the application asks the host to filter.
"Many operating systems also allow a UDP socket to be connected, i.e., to bind
a UDP socket to a specific pair of addresses and ports. This is similar to the
corresponding TCP sockets API functionality. However, for UDP, this is only a
local operation that serves to simplify the local send/receive functions and
to filter the traffic for the specified addresses and ports." (RFC 8085 5).
RFC 8085 5.1: "Applications SHOULD implement receiver port and address checks
at the application layer or explicitly request that the operating system
filter the received packets to prevent receiving packets with an arbitrary
port." -/
structure ReceivePort where
  address : Option Address
  port : Nat
  remote : Option (Address × Nat)
  deriving DecidableEq

/-- The datagram comes from the receive port's remote address and port, or
the receive port names none. -/
def ReceivePort.FromRemote (p : ReceivePort) (d : Delivered) : Prop :=
  match p.remote with
  | none => True
  | some (ra, rp) => ra.octets = d.addrs.src ∧ d.srcPort = some rp

/-- The receive port takes datagram `d`: its port is the Destination Port,
in the context of the datagram's destination. For a datagram to a broadcast
or multicast address that context is the specific destination (RFC 1122
3.2.1.3: "For most purposes, a datagram addressed to a broadcast or
multicast destination is processed as if it had been addressed to one of
the host's IP addresses; we use the term "specific-destination address" for
the equivalent local IP address of the host"). A datagram with no specific
destination (its arrival interface has no address, `Udp.SpecificDestinationValid`)
has no local address for its context, so only a receive port of every local
address takes it. A receive port that names a remote takes only what comes
from it (`FromRemote`). -/
def ReceivePort.Receives (p : ReceivePort) (d : Delivered) : Prop :=
  p.port = d.dstPort ∧ (p.address = none ∨ p.address.map Address.octets = d.specificDestination) ∧
    p.FromRemote d

/-! ## What IP hands up: a datagram (RFC 1122 3.4 RECV) -/

/-- A datagram IP hands up: the shared boundary record
`StackBoundary.Received` (the RECV parameters, `StackBoundary.Datagram`, and
what IP knows of the addresses, `StackBoundary.AddressFacts`), over IP's
addresses as octets. It is the record `rfc/ip` hands its transports
(`FictionetSpec.Ip.Host.Received`).

RFC 1122 3.4: "RECV(BufPTR, prot => result, src, dst, SpecDest, TOS, len,
opt) ... SpecDest = specific-destination address of datagram (defined in
Section 3.2.1.3) ... The result parameter dst contains the datagram's
destination address. Since this may be a broadcast or multicast address, the
SpecDest parameter (not shown in RFC-791) MUST be passed. The parameter opt
contains all the IP options received in the datagram; these MUST also be
passed to the transport layer."

* `source`, `destination`: src and dst of the IP header (RFC 768 IP
  Interface: "The UDP module must be able to determine the source and
  destination internet addresses and the protocol field from the internet
  header"). `Arrival.addrs` reads them as the pseudo-header's.
* `specificDestination`: SpecDest, none when the arrival interface has no
  address (`Udp.SpecificDestinationValid`). `interfaceAddresses`: the
  addresses of the physical interface it arrived on, "an IP address assigned
  to the physical interface on which the datagram arrived" (RFC 1122
  3.2.1.3).
* `tos`, `options`: TOS and opt. `bytes`: the UDP datagram, the IP payload
  after any IPv6 extension headers.
* `sourceDirectedBroadcast`, `fromOutside`, `sourceAnycast`: IP's facts
  about the source (`Arrival.sourceFacts`).
* `directedBroadcast`: IP's verdict that the destination is a directed
  broadcast, which needs the masks.
* `link`: how the link frame carrying it was addressed (`linkBroadcast`).
`replyAllowed`, IP's own verdict on RFC 1122 3.2.2, is not read: UDP's rules
state that section themselves (`IcmpErrorForbidden`). -/
abbrev Arrival := StackBoundary.Received Bytes UInt8 (Option Bytes)

/-- IP's facts about the source of a datagram it hands up. -/
def Arrival.sourceFacts (a : Arrival) : SourceFacts :=
  { directedBroadcast := a.sourceDirectedBroadcast, fromOutside := a.fromOutside,
    anycast := a.sourceAnycast }

/-- The datagram came as a link-layer broadcast or multicast (RFC 1122 3.2.2;
RFC 4443 2.4 (e.4), (e.5)). -/
def Arrival.linkBroadcast (a : Arrival) : Bool := a.link != .unicast

/-- The source and destination of one IP header, as the pseudo-header takes
them: two 32-bit IPv4 addresses (RFC 768; RFC 791 3.1) or two 128-bit IPv6
addresses (RFC 8200 3, 8.1). One IP header has one version, so a datagram IP
hands up has one of the two. -/
def ipAddrsOf (src dst : Bytes) : Option IpAddrs :=
  if h : src.length = 4 ∧ dst.length = 4 then some (.v4 src dst h.1 h.2)
  else if h : src.length = 16 ∧ dst.length = 16 then some (.v6 src dst h.1 h.2)
  else none

/-- The source and destination of the datagram's IP header (`ipAddrsOf`). -/
def Arrival.addrs (a : Arrival) : Option IpAddrs := ipAddrsOf a.source a.destination

/-- The receive settings an application can choose.
* `refuseNoChecksum`: RFC 1122 4.1.3.4: "An application MAY optionally be
  able to control whether UDP datagrams without checksums should be
  discarded or passed to the application."
* `tunnelPorts`: the ports enabled to receive a zero IPv6 checksum (RFC 6936
  section 4, item 6).
* `receiveBuffer`: optional per-socket receive buffer capacity in octets of
  received IP options plus UDP data (`none` for an unbounded buffer). When
  configured to at least the RFC minimum (`minReceiveBuffer`), a single
  arriving datagram whose options plus data exceed that capacity overflows
  even an empty receive buffer (`ReceiveSettings.ExceedsBuffer`, RFC 768
  Introduction, RFC 1122 3.3.2, RFC 8200 5, RFC 8085 5). -/
structure ReceiveSettings where
  refuseNoChecksum : Bool := false
  tunnelPorts : TunnelPorts := noTunnelPorts
  receiveBuffer : Option Nat := none

/-- The wire rules' receive context for an arrival, with `addrs` the source
and destination of its IP header (`Arrival.addrs`). The source is invalid by
the whole of RFC 1122 3.2.1.3 (`InvalidSource`), whichever layer finds it: a
datagram IP already discarded never arrives, so UDP's rule covers what is
left. -/
def Arrival.ctxAt (a : Arrival) (s : ReceiveSettings) (addrs : IpAddrs) : RecvCtx :=
  { addrs,
    sourceInvalid := InvalidSource a.sourceFacts (srcOf addrs),
    refuseNoChecksum := s.refuseNoChecksum,
    tunnelPorts := s.tunnelPorts,
    specificDestination := a.specificDestination,
    interfaceAddresses := a.interfaceAddresses,
    destinationIsBroadcast := a.directedBroadcast }

/-- The wire rules' receive context for an arrival (`Arrival.ctxAt`), from
the addresses of its IP header; none when the two are not of one IP version,
which no IP header has. -/
def Arrival.ctx (a : Arrival) (s : ReceiveSettings) : Option RecvCtx := a.addrs.map (a.ctxAt s)

/-- The source "does not define a single host" ("e.g., a zero address, a
loopback address, a broadcast address, a multicast address, or a Class E
address", RFC 1122 3.2.2; "A packet whose source address does not uniquely
identify a single node -- e.g., the IPv6 Unspecified Address, an IPv6
multicast address, or an address known by the ICMP message originator to be
an IPv6 anycast address", RFC 4443 2.4 (e.6)).

For IPv4, `{ 0, <Host-number> }` (`0.x.y.z`, first octet 0) is also forbidden
as a destination address of any reply/ICMP message:
RFC 1122 3.2.1.3 (b):
"(b)  { 0, <Host-number> }
      Specified host on this network.  It MUST NOT be sent, except as a
      source address as part of an initialization procedure by which the
      host learns its full IP address." -/
def NotSingleHost (f : SourceFacts) (a : Address) : Prop :=
  match a with
  | .v4 .. =>
      a.zero = true ∨ a.octets.head? = some 0 ∨ a.loopback = true ∨
        a.limitedBroadcast = true ∨ f.directedBroadcast = true ∨
        a.multicast = true ∨ a.classE = true
  | .v6 .. => a.zero = true ∨ a.multicast = true ∨ f.anycast = true

/-- An ICMP error must not be sent about this datagram.

RFC 1122 3.2.2: "An ICMP error message MUST NOT be sent as the result of
receiving: * an ICMP error message, or * a datagram destined to an IP
broadcast or IP multicast address, or * a datagram sent as a link-layer
broadcast, or * a non-initial fragment, or * a datagram whose source address
does not define a single host -- e.g., a zero address, a loopback address, a
broadcast address, a multicast address, or a Class E address. NOTE: THESE
RESTRICTIONS TAKE PRECEDENCE OVER ANY REQUIREMENT ELSEWHERE IN THIS DOCUMENT
FOR SENDING ICMP ERROR MESSAGES."

RFC 4443 2.4 (e): "An ICMPv6 error message MUST NOT be originated as a
result of receiving the following: ... (e.3) A packet destined to an IPv6
multicast address. ... (e.4) A packet sent as a link-layer multicast ...
(e.5) A packet sent as a link-layer broadcast ... (e.6) A packet whose source
address does not uniquely identify a single node". The exceptions of (e.3)
are Packet Too Big and Parameter Problem code 2, never Port Unreachable. -/
def IcmpErrorForbidden (a : Arrival) (addrs : IpAddrs) : Prop :=
  (dstOf addrs).groupAddress = true ∨ a.directedBroadcast = true ∨
    a.linkBroadcast = true ∨ NotSingleHost a.sourceFacts (srcOf addrs)

/-- A datagram UDP gave a receive port, with its IP options and, if UDP
passes it, its TOS, that the application has not yet taken with a receive
operation (RFC 768 User Interface: "receive operations on the receive ports
that return the data octets and an indication of source port and source
address"). -/
structure Held where
  port : ReceivePort
  datagram : Delivered
  options : Bytes
  tos : Option UInt8

/-- IP's notice about a path a datagram of this host used: its source,
destination, TOS (zero for IPv6) and the PMTU estimate, the shared boundary
record `PathNotice` (`interfaces/datagrams`).

"In general, the IP layer should associate each PMTU value that it has learned
with a specific path.  A path is identified by a source address, a
destination address and an IP type-of-service." (RFC 1191 6.2).
RFC 8201 5.2: "When a Packet Too Big message is received, the node determines
which path the message applies to based on the contents of the Packet Too Big
message.  For example, if the destination address is used as the local
representation of a path, the destination address from the original packet
would be used to determine which path the message applies to." -/
structure PathNotice where
  source : Address
  destination : Address
  tos : Nat
  mtu : Nat
  deriving DecidableEq

/-- The host's state that the rules read: its receive ports, the datagrams
held for them that the application has not yet received (oldest first), the
count of sends handed to IP whose error indication has not been consumed
(RFC 1122 3.4), and the receive ports that hold the permission to send from
the unspecified address while the host acquires its address (`bootstrap`,
RFC 1122 3.2.1.3 (a); given and taken back by the application's calls,
`Event.permitBootstrap` and `Event.endBootstrap`). -/
structure State where
  ports : List ReceivePort
  held : List Held := []
  sent : Nat := 0
  bootstrap : List ReceivePort := []

/-- A receive port of port `port` holds the bootstrap permission: what a send
from that port reads as `SendFacts.bootstrap`. -/
def State.Boots (st : State) (port : Nat) : Bool := st.bootstrap.any (fun p => p.port == port)

/-- The receive port holds a datagram the application has not received. -/
def State.Waiting (st : State) (p : ReceivePort) : Prop := ∃ h ∈ st.held, h.port = p

/-- What UDP does with a datagram IP handed up.
* `deliver port d options tos`: give `d` to the application at `port`, with
  the IP options and, if UDP passes it, the TOS; it is held for the
  application's next receive operation on `port`.
* `lost port d`: `port` takes `d`, and `d` is lost because the port's receive
  buffer overflows.
* `reject e logged zeroLogged`: discard it under a wire rule (`Udp.Outcome`).
* `unclaimed portUnreachable`: no receive port takes it; `portUnreachable`
  when UDP asks IP to send ICMP Port Unreachable (RFC 1122 3.4 SEND_ICMP:
  "The transport layer MUST be able to send certain ICMP messages: Port
  Unreachable or any of the query-type messages"). -/
inductive ArrivalResult where
  | deliver (port : ReceivePort) (d : Delivered) (options : Bytes) (tos : Option UInt8)
  | lost (port : ReceivePort) (d : Delivered)
  | reject (e : RecvError) (logged zeroLogged : Bool)
  | unclaimed (portUnreachable : Bool)

/-- Minimum UDP receive buffer capacity in octets of IP options plus UDP
data so an empty receive buffer never drops a mandatory minimum-size
datagram:
* IPv4: `548 = 576 - 20 - 8` octets.
  RFC 1122 3.3.2: “We designate the largest datagram size that can be
  reassembled by EMTU_R ("Effective MTU to receive"); this is sometimes
  called the "reassembly buffer size".  EMTU_R MUST be greater than or
  equal to 576, SHOULD be either configurable or indefinite, and SHOULD be
  greater than or equal to the MTU of the connected network(s).”
* IPv6: `1452 = 1500 - 40 - 8` octets.
  RFC 8200 5: "A node must be able to accept a fragmented packet that,
  after reassembly, is as large as 1500 octets.  A node is permitted to
  accept fragmented packets that reassemble to more than 1500 octets." -/
def minReceiveBuffer (isV4 : Bool) : Nat := if isV4 then 548 else 1452

/-- An arriving datagram exceeds the configured per-socket receive buffer
capacity (`s.receiveBuffer = some cap`), with `cap` at least the RFC minimum
for its IP family (`minReceiveBuffer`), so even an empty receive buffer of
`cap` octets overflows on this single datagram.

"The protocol is transaction oriented, and delivery and duplicate protection
are not guaranteed." (RFC 768 Introduction).
RFC 8085 5: "It can also occur at the destination, where receive calls fail
to return all the data that was sent when the application issues them too
infrequently (i.e., such that the receive buffer overflows)."

When `s.receiveBuffer = none`, this is `False` and a receive buffer
overflows only when it holds an unconsumed datagram (`State.Waiting`).
When `cap < minReceiveBuffer`, this is `False`: a host cannot drop
mandatory minimum-size datagrams into an empty receive buffer by configuring
an undersized buffer. -/
def ReceiveSettings.ExceedsBuffer (s : ReceiveSettings) (a : Arrival) (d : Delivered) : Prop :=
  match s.receiveBuffer with
  | none => False
  | some cap =>
      let isV4 := match d.addrs with | .v4 .. => true | .v6 .. => false
      minReceiveBuffer isV4 ≤ cap ∧ cap < a.options.length + d.data.length

/-- Every outcome the RFCs allow for an arrival, given the host's state and
the settings.

* Delivery: the wire rules accept the datagram with meaning `d` (RFC 768;
  RFC 1122 4.1.3.4, 4.1.3.5, 4.1.3.6; RFC 8200 8.1); a receive port takes it
  (RFC 768 Fields); the options are the received ones, "UDP MUST pass any IP
  option that it receives from the IP layer transparently to the application
  layer" (RFC 1122 4.1.3.2); the TOS, when passed, is the received one, "UDP
  MAY pass the received TOS up to the application layer" (RFC 1122 4.1.4).
* Rejection: a discard the wire rules allow. A datagram "received with a
  checksum that is non-zero and invalid, UDP MUST silently discard" (RFC 1122
  4.1.3.4): it gets only a rejection, never an ICMP message.
* Unclaimed: the datagram is acceptable and no receive port takes it; Port
  Unreachable only where RFC 1122 3.2.2 and RFC 4443 2.4 (e) allow an ICMP
  error. A receive port that filters on a remote the application named does
  not take a datagram from another remote (`ReceivePort.FromRemote`, RFC 8085
  5 and 5.1).
* Lost: the datagram is acceptable, a receive port takes it, and that port's
  receive buffer overflows: it still holds a datagram the application has not
  received (`State.Waiting`). RFC 8085 5: "UDP provides no flow-control,
  i.e., the sender at any given time does not know whether the receiver is
  able to handle incoming transmissions. This is another reason why UDP-based
  applications need to be robust in the presence of packet loss. This loss
  can also occur within the sending host, when an application sends data
  faster than the line rate of the outbound network interface. It can also
  occur at the destination, where receive calls fail to return all the data
  that was sent when the application issues them too infrequently (i.e., such
  that the receive buffer overflows)." No RFC gives the size of the receive
  buffer, so a buffer overflows only when it holds data the receive calls
  have not returned; an empty one takes the datagram. The loss within the
  sending host is at the outbound interface, below UDP's SEND to IP.

There is no other outcome, and no other loss. An acceptable datagram that a
receive port with an empty receive buffer takes is delivered to a receive port
that takes it:

RFC 1122 4.1.1: "UDP is almost a null protocol; the only services it provides
over IP are checksumming of data and multiplexing by port number."

RFC 1122 4.1.3.2: "UDP MUST pass any IP option that it receives from the IP
layer transparently to the application layer."

RFC 1122 4.1.3.5: "When a UDP datagram is received, its specific-destination
address MUST be passed up to the application layer."

The delivery that is not guaranteed is that of the IP datagram service UDP
gives applications access to ("delivery and duplicate protection are not
guaranteed", RFC 768 Introduction; "non-guaranteed datagram delivery -- and
gives applications direct access to the datagram service of the IP layer",
RFC 1122 4.1.1): a datagram IP never hands up is no arrival here.

Each is stated in `ctx`, the wire rules' context for the datagram's IP header
(`ArrivalAllowed`). -/
def ArrivalAllowedIn (st : State) (s : ReceiveSettings) (ctx : RecvCtx) (a : Arrival) :
    ArrivalResult → Prop
  | .deliver p d options tos =>
      Receive ctx a.bytes (.accept d) ∧ p ∈ st.ports ∧ p.Receives d ∧
        options = a.options ∧ (tos = none ∨ tos = some a.tos)
  | .lost p d =>
      Receive ctx a.bytes (.accept d) ∧ p ∈ st.ports ∧ p.Receives d ∧
        (st.Waiting p ∨ s.ExceedsBuffer a d)
  | .reject e logged zeroLogged => Receive ctx a.bytes (.reject e logged zeroLogged)
  | .unclaimed portUnreachable =>
      (∃ d, Receive ctx a.bytes (.accept d) ∧ ∀ p ∈ st.ports, ¬ p.Receives d) ∧
        (portUnreachable = true → ¬ IcmpErrorForbidden a ctx.addrs)

/-- Every outcome the RFCs allow for an arrival (`ArrivalAllowedIn`), in the
context of the datagram's IP header (`Arrival.ctx`). -/
def ArrivalAllowed (st : State) (s : ReceiveSettings) (a : Arrival) (r : ArrivalResult) : Prop :=
  ∃ ctx, a.ctx s = some ctx ∧ ArrivalAllowedIn st s ctx a r

/-- Every outcome allowed for a unicast IP took only for the host's address
acquisition (`rfc/ip`'s `Ipv4AcquiringTakes`): a datagram not destined for
the host, which RFC 2131 4.1 has a server send "to the client's hardware
address and 'yiaddr' address" before the client holds that address. The
arrival rules apply with the receive ports that hold the bootstrap permission
(`State.bootstrap`) as the only ones: it goes to such a port of its port, or
to none, and never asks for a Port Unreachable (RFC 1122 3.2.1.3: "A host
MUST silently discard an incoming datagram that is not destined for the
host"). -/
def AcquiredArrivalAllowed (st : State) (s : ReceiveSettings) (a : Arrival)
    (r : ArrivalResult) : Prop :=
  ArrivalAllowed { st with ports := st.bootstrap } s a r ∧ r ≠ .unclaimed true

/-- The allowed outcomes with the SHOULDs added.
* "If a datagram arrives addressed to a UDP port for which there is no
  pending LISTEN call, UDP SHOULD send an ICMP Port Unreachable message."
  (RFC 1122 4.1.3.1).
* RFC 8200 8.1 and RFC 6936 section 4, items 8 and 9: the zero-checksum
  logging of `Udp.ReceiveRecommended`. -/
def ArrivalRecommended (st : State) (s : ReceiveSettings) (a : Arrival)
    (r : ArrivalResult) : Prop :=
  ∃ ctx, a.ctx s = some ctx ∧ ArrivalAllowedIn st s ctx a r ∧
  match r with
  | .reject e logged zeroLogged =>
      ReceiveRecommended ctx a.bytes (.reject e logged zeroLogged)
  | .unclaimed portUnreachable => ¬ IcmpErrorForbidden a ctx.addrs → portUnreachable = true
  | _ => True

/-! ## What IP hands up: an ICMP error (RFC 1122 3.4 RECV_ICMP, 4.1.3.3) -/

/-- An ICMP error IP hands up about a UDP datagram: the shared boundary
record `StackBoundary.TransportError`. `Message` is the semantic ICMP type,
which the ICMP protocol owns; UDP reads the octets.

RFC 1122 3.4: "RECV_ICMP(BufPTR ) -> result, src, dst, len, opt ... For an
ICMP error message, the data that is passed up MUST include the original
Internet header plus all the octets of the original message that are
included in the ICMP message. This data will be used by the transport layer
to locate the connection state information, if any."

* `control`: the ICMP message's own IP source, destination and header (with
  its options), and the ICMP message octets: type, code, checksum, then the
  four octets after the checksum (RFC 792; RFC 4443 2.1).
* `originalHeader`: the quoted original Internet header.
* `quoted`: every quoted octet of the original UDP datagram, header first. -/
abbrev IcmpError (Message : Type) := StackBoundary.TransportError Message

/-- The source and destination of a quoted original header: octets 12 to 19
of an IPv4 header (RFC 791 3.1, "Source Address: 32 bits", "Destination
Address: 32 bits"), octets 8 to 39 of an IPv6 header (RFC 8200 3); none when
the header is shorter. -/
def quotedAddrs (v4 : Bool) (h : Bytes) : Option IpAddrs :=
  if v4 then
    if hl : 20 ≤ h.length then
      some (.v4 ((h.drop 12).take 4) ((h.drop 16).take 4) (by simp; omega) (by simp; omega))
    else none
  else if hl : 40 ≤ h.length then
    some (.v6 ((h.drop 8).take 16) ((h.drop 24).take 16) (by simp; omega) (by simp; omega))
  else none

/-- ICMP Source Quench: type 4 in ICMPv4 (RFC 792). ICMPv6 has no Source
Quench (RFC 6633 2: "ICMPv6 [RFC4443] does not specify a Source Quench
message"); its type 4 is Parameter Problem (RFC 4443 3.4). -/
def sourceQuench (v4 : Bool) (type : UInt8) : Bool := v4 && type == 4

section Icmp

variable {Message : Type}

/-- The error came in ICMPv4 (RFC 792), about an IPv4 datagram, rather than
in ICMPv6 (RFC 4443), about an IPv6 packet. -/
def IcmpError.isV4 (e : IcmpError Message) : Bool := !e.control.ipv6

/-- The ICMP Type field, the message's first octet (RFC 792; RFC 4443 2.1). -/
def IcmpError.type (e : IcmpError Message) : UInt8 := e.control.bytes.getD 0 0

/-- The source and destination of the reported datagram, read from the
quoted original header. -/
def IcmpError.original (e : IcmpError Message) : Option IpAddrs :=
  quotedAddrs e.isV4 e.originalHeader

/-- The ports of the reported datagram, from its quoted UDP header (RFC 768
Format); none when fewer than four octets are quoted. -/
def IcmpError.ports (e : IcmpError Message) : Option (Nat × Nat) :=
  match e.quoted with
  | a :: b :: c :: d :: _ => some (be16 a b, be16 c d)
  | _ => none

/-- The reported datagram had a zero Checksum field (RFC 768: "An all zero
transmitted checksum value means that the transmitter generated no checksum").
When fewer than 8 UDP octets are quoted, the Checksum field is not present in
the quote, so ordinary non-tunnel ports can still receive the ICMP error by
port identification (RFC 1122 4.1.3.3; RFC 4443 2.4 (a)) without falsely
triggering RFC 6936 section 4, item 10. -/
def IcmpError.zeroChecksum (e : IcmpError Message) : Bool :=
  match e.quoted with
  | _ :: _ :: _ :: _ :: _ :: _ :: x :: y :: _ => x == 0 && y == 0
  | _ => false

/-- The receive port sent the reported datagram: the original IP header's
protocol is UDP (17), the quoted Source Port is its port, the original source
is one of this host's addresses and matches the port's bound local address
(when specified), and when the receive port filters on a remote address and
port, the quoted destination matches that remote.

"the IP protocol number MUST be extracted from the original header and used to
select the appropriate transport protocol entity to handle the error." (RFC
1122 3.2.2).
"UDP MUST pass to the application layer all ICMP error messages that it
receives from the IP layer." (RFC 1122 4.1.3.3).
"When a host sends a UDP datagram, the source address MUST be (one of) the IP
address(es) of the host." (RFC 1122 4.1.3.6).
RFC 4443 2.4 (a): an error "MUST be passed to the upper-layer process that
originated the packet that caused the error, where this can be identified".
RFC 8085 5: a connected/filtered UDP socket communicates with its specified
remote address and port. -/
def ReceivePort.Sent (hostAddresses : List Address) (p : ReceivePort) (e : IcmpError Message) :
    Prop :=
  e.protocol = protocolNumber.toNat ∧
  ∃ sp dp q, e.ports = some (sp, dp) ∧ p.port = sp ∧ e.original = some q ∧
    q.src ∈ hostAddresses.map Address.octets ∧
    (p.address = none ∨ p.address.map Address.octets = some q.src) ∧
    (match p.remote with
     | none => True
     | some (ra, rp) => ra.octets = q.dst ∧ rp = dp)

end Icmp

/-- What UDP does with an ICMP error: pass it up whole to a receive port, or
discard it (`logged`: the discard was logged). -/
inductive IcmpResult (Message : Type) where
  | passedUp (port : ReceivePort) (e : IcmpError Message)
  | discarded (logged : Bool)

/-- The host may act on the ICMP error: RFC 6936's check passes.

RFC 6936 section 4, item 3:
"3.   IPv6 nodes MUST provide a way for the application/protocol to indicate
      the set of ports that will be enabled to send datagrams with a zero UDP
      checksum.  This may be implemented by enabling a transport mode using a
      socket API call when the socket is established, or by a similar
      mechanism.  It may also be implemented by enabling the method for a
      pre-assigned static port used by a specific tunnel protocol."
"10.  IPv6 nodes that receive ICMPv6 messages that refer to packets
      with a zero UDP checksum MUST provide appropriate checks
      concerning the consistency of the reported packet to verify that
      the reported packet actually originated from the node, before
      acting upon the information (e.g., validating the address and
      port numbers in the ICMPv6 message body)." (RFC 6936 section 4, item
      10).
"UDP MUST pass to the application layer all ICMP error messages that it
receives from the IP layer." (RFC 1122 4.1.3.3).
RFC 4443 2.4 (a): "If an ICMPv6 error message of unknown type is received at
its destination, it MUST be passed to the upper-layer process that originated
the packet that caused the error, where this can be identified (see Section
2.4, (d))."

Passing the error to the application is acting on it. The check reads the
reported packet's addresses from the quoted original header
(`IcmpError.original`) and ports from the quoted UDP header (`IcmpError.ports`),
and for IPv6 zero-checksum (or `< 8`-octet) quotes verifies that the quoted
source is one of this host's addresses, that a receive port actually sent the
quoted packet (`ReceivePort.Sent`), and that zero-checksum transmission was
enabled either on that source port or on the quoted destination port (matching
`MayOmitChecksum`'s pre-assigned static destination-port tunnel enablement). -/
def IcmpActOk {Message : Type} (ports : List ReceivePort) (hostAddresses : List Address)
    (sendTunnelPorts : TunnelPorts) (e : IcmpError Message) : Prop :=
  match e.original, e.ports with
  | some q, some (sp, dp) =>
    IcmpActAllowed ⟨q, sp, dp⟩ e.zeroChecksum (hostAddresses.map Address.octets)
      (fun port => ∃ p ∈ ports, p.Sent hostAddresses e ∧ p.port = port ∧
        (TunnelEnabled sendTunnelPorts port ∨ TunnelEnabled sendTunnelPorts dp)) true
  | _, _ => False

/-- Every outcome the RFCs allow for an ICMP error.

RFC 1122 4.1.3.3: "UDP MUST pass to the application layer all ICMP error
messages that it receives from the IP layer. Conceptually at least, this may
be accomplished with an upcall to the ERROR_REPORT routine (see Section
4.2.4.1). DISCUSSION: Note that ICMP error messages resulting from sending a
UDP datagram are received asynchronously. A UDP-based application that wants
to receive ICMP error messages is responsible for maintaining the state
necessary to demultiplex these messages when they arrive; for example, the
application may keep a pending receive operation for this purpose."

RFC 4443 2.4 (a), for ICMPv6: an error "MUST be passed to the upper-layer
process that originated the packet that caused the error, where this can be
identified".

RFC 6633 5: "UDP endpoints MUST silently discard received ICMP Source Quench
messages."

RFC 6936 section 4, item 10: "IPv6 nodes that receive ICMPv6 messages that
refer to packets with a zero UDP checksum MUST provide appropriate checks
concerning the consistency of the reported packet to verify that the
reported packet actually originated from the node, before acting upon the
information" (`IcmpActOk`).

So every error but Source Quench goes up, whole, to the receive port that
sent the reported datagram. It is discarded only when it is a Source Quench,
when no receive port sent that datagram, or when it is an ICMPv6 message about
a zero-checksum (or truncated `< 8`-octet) packet that fails RFC 6936's check:
a message that fails the check is one the node may not act upon, so it is not
passed up. `hostAddresses` are the host's addresses and `sendTunnelPorts` are
the ports enabled for zero-checksum IPv6 transmission. -/
def IcmpAllowed {Message : Type} (ports : List ReceivePort) (hostAddresses : List Address)
    (sendTunnelPorts : TunnelPorts) (e : IcmpError Message) : IcmpResult Message → Prop
  | .passedUp p e' =>
      e' = e ∧ sourceQuench e.isV4 e.type = false ∧ p ∈ ports ∧ p.Sent hostAddresses e ∧
        IcmpActOk ports hostAddresses sendTunnelPorts e
  | .discarded _ =>
      sourceQuench e.isV4 e.type = true ∨ (∀ p ∈ ports, ¬ p.Sent hostAddresses e) ∨
        ¬ IcmpActOk ports hostAddresses sendTunnelPorts e

/-- RFC 6633 8: "Hosts, security gateways, and firewalls MUST silently discard
received ICMP Source Quench packets and SHOULD log such drops as a security
fault with at least minimal details (IP Source Address, IP Destination
Address, ICMP message type, and date/time the packet was seen)." -/
def IcmpRecommended {Message : Type} (ports : List ReceivePort) (hostAddresses : List Address)
    (sendTunnelPorts : TunnelPorts) (e : IcmpError Message) (r : IcmpResult Message) : Prop :=
  IcmpAllowed ports hostAddresses sendTunnelPorts e r ∧
  ∀ logged, r = .discarded logged → sourceQuench e.isV4 e.type = true → logged = true

/-! ## Sending (RFC 768 User Interface, RFC 1122 3.4 SEND, 4.1.3, 4.1.4) -/

/-- A send an application asks for.

RFC 768 User Interface: "an operation that allows a datagram to be sent,
specifying the data, source and destination ports and addresses to be sent."

* `srcPort`: RFC 768 Fields: "Source Port is an optional field, when
  meaningful, it indicates the port of the sending process ... If not used,
  a value of zero is inserted."
* `source`: RFC 1122 4.1.3.5: "An application program MUST be able to
  specify the IP source address to be used for sending a UDP datagram or to
  leave it unspecified (in which case the networking software will choose an
  appropriate source address)."
* `options`: RFC 1122 4.1.3.2: "An application MUST be able to specify IP
  options to be sent in its UDP datagrams".
* `ttl`, `tos`: RFC 1122 4.1.4: "An application-layer program MUST be able
  to set the TTL and TOS values as well as IP options for sending a UDP
  datagram". `none` leaves IP's default.
* `dontFragment`: "The application interface to UDP MUST provide the full
  services of the IP/transport interface described in Section 3.4 of this
  document." (RFC 1122 4.1.4). RFC 1122 3.4: "SEND(src, dst, prot, TOS, TTL,
  BufPTR, len, Id, DF, opt => result )".
* `checksumOff`: RFC 1122 4.1.3.4: "An application MAY optionally be able to
  control whether a UDP checksum will be generated, but it MUST default to
  checksumming on."
* `requireChecksum`: per-datagram override requiring a calculated UDP checksum
  even on a port enabled for IPv6 zero-checksum mode.
  RFC 6936 section 4, item 4:
  "4.   IPv6 nodes MUST provide a method to allow an application/
        protocol to indicate that a particular UDP datagram is required to be
        sent with a UDP checksum.  This needs to be allowed by the operating
        system at any time (e.g., to send keepalive datagrams), not just when
        a socket is established in zero checksum mode."
* `receiverLimit`: explicit receiver reassembly assurance from the application,
  or `none` to keep IP's conservative limit (576 octets IPv4 / 1500 octets
  IPv6).
  "A host doing PMTU Discovery must obey the rule that it not send IP
  datagrams larger than 576 octets unless it has permission from the
  receiver." (RFC 1191 3.1).
  RFC 8200 5: "An upper-layer protocol or application that depends on IPv6
  fragmentation to send packets larger than the MTU of a path should not send
  packets larger than 1500 octets unless it has assurance that the destination
  is capable of reassembling packets of that larger size." -/
structure SendRequest where
  srcPort : Nat
  source : Option Address := none
  destination : Address
  dstPort : Nat
  data : Bytes
  options : Bytes := []
  ttl : Option UInt8 := none
  tos : Option UInt8 := none
  dontFragment : Bool := false
  checksumOff : Bool := false
  requireChecksum : Bool := false
  receiverLimit : Option Nat := none

/-- The facts a send depends on that are not in the request.
* `hostAddresses`: the host's own IP addresses (RFC 1122 4.1.3.6).
* `bootstrap`: the sending binding holds the permission to send from the
  unspecified address while the host acquires its address, which the
  application gives a binding of its own (`BootstrapBinding`). Off unless
  given; it names no port. A send is part of "an initialization procedure
  by which the host learns its own IP address" (RFC 1122 3.2.1.3 (a)) when
  it goes under that permission (`InitializationSend`).
* `ownsSourcePort`: the source port is the sending process's (RFC 768
  Fields), or zero.
* `chosenSource`: IP's GET_SRCADDR for the destination and TOS (RFC 1122
  3.3.4.3: "If the application does not specify it, the transport layer must
  ask the IP layer to perform the conceptual mapping").
* `route`: the IPv6 Routing header addresses IP puts on the send (RFC 8200
  4.4, 8.1); `routeSegmentsLeft`: its `Segments Left` field (defaulting to
  `route.length`).
* `tunnelPorts`, `receiverTunnelPorts`: the zero-checksum port settings of
  RFC 6936 (`Udp.SendCtx`).
* `mmsS`: GET_MAXSIZES's MMS_S for the source, destination and TOS;
  `localFragmentation`: IP fragments outgoing datagrams (RFC 1122 3.3.3).
  IP's MMS_S follows the PMTU of the path (RFC 1191 6.1; RFC 8201 5.2), so a
  send is bounded by the current PMTU. -/
structure SendFacts where
  hostAddresses : List Address
  bootstrap : Bool := false
  ownsSourcePort : Bool
  chosenSource : Option Address
  route : List Ipv6Address := []
  routeSegmentsLeft : Nat := route.length
  tunnelPorts : TunnelPorts := noTunnelPorts
  receiverTunnelPorts : TunnelPorts := noTunnelPorts
  mmsS : Nat
  localFragmentation : Bool := false
  /-- Optional per-socket outbound send buffer capacity in octets of UDP data
  (`none` for unbounded). -/
  sendBuffer : Option Nat := none
  /-- Whether outbound send queues already hold un-drained datagrams waiting
  for the network interface (RFC 8085 section 5). -/
  sendQueueBusy : Bool := false
  /-- Optional maximum outbound IP option octets the IP SEND interface carries
  (`none` for full RFC 791 / RFC 8200 option support). -/
  maxOptions : Option Nat := none

/-- What UDP gives IP: the shared boundary record `StackBoundary.IpSend`.
RFC 1122 3.4 "SEND(src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt =>
result ) where the parameters are defined in RFC-791. Passing an Id
parameter is optional". `payload` is the UDP datagram; `hopLimit` is TTL. -/
abbrev IpSend := StackBoundary.IpSend

/-- The send names `src` and `dst` as its addresses: their octets, and the
IP version of the destination (RFC 768, IP Interface; RFC 8200 8.1). -/
def IpSend.Addressed (o : IpSend) (src dst : Address) : Prop :=
  o.ipv6 = !dst.isV4 ∧ o.source = src.octets ∧ o.destination = dst.octets

/-- RFC 1122 3.2.1.6: "The IP layer MUST provide a means for the transport
layer to set the TOS field of every datagram that is sent; the default is
all zero bits." The TOS UDP gives IP: the application's, or the default
when the application leaves it. -/
def sendTos (tos : Option UInt8) : Nat := (tos.map UInt8.toNat).getD 0

/-- RFC 1122 3.2.1.3 (a), RFC 2131 4.1: a send is part of the host's address
initialization exactly when the sending binding holds the permission
(`bootstrap`), it goes from 0.0.0.0, and to the limited broadcast address
255.255.255.255 ("The client broadcasts a DHCPDISCOVER message on its local
physical subnet", RFC 2131 3.1). Read per datagram, from the binding's
permission as it is when the datagram goes; no port enters into it. -/
def InitializationSend (f : SendFacts) (src dst : Address) : Bool :=
  f.bootstrap && src.isV4 && src.zero && dst.limitedBroadcast

/-- A valid source for a send.

RFC 1122 4.1.3.6: "When a host sends a UDP datagram, the source address MUST
be (one of) the IP address(es) of the host."

RFC 1122 3.2.1.3: "When a host sends any datagram, the IP source address MUST
be one of its own IP addresses (but not a broadcast or multicast address)."
And the exceptions:
"(a)  { 0, 0 }
      This host on this network.  MUST NOT be sent, except as a source
      address as part of an initialization procedure by which the host
      learns its own IP address."
"(b)  { 0, <Host-number> }
      Specified host on this network.  It MUST NOT be sent, except as a
      source address as part of an initialization procedure by which the
      host learns its full IP address."

RFC 4291 2.5.2 (The Unspecified Address):
"The address 0:0:0:0:0:0:0:0 is called the unspecified address.  It must never
be assigned to any node.  It indicates the absence of an address.  One example
of its use is in the Source Address field of any IPv6 packets sent by an
initializing host before it has learned its own address."

Outside initialization, the source must be one of `f.hostAddresses`, neither a
group address nor the unspecified address. During initialization
(`InitializationSend`) the IPv4 unspecified address 0.0.0.0 is permitted, to
the limited broadcast address: this host's initialization procedure, DHCP's
acquisition, sends that way (RFC 2131 4.1: "DHCP messages broadcast by a
client prior to that client obtaining its IP address must have the source
address field in the IP header set to 0"). Strengthened: before, `::` and an
IPv4 `{ 0, <Host-number> }` source were permitted during initialization too,
to any destination. -/
def SourceOk (f : SendFacts) (a dst : Address) : Prop :=
  (a ∈ f.hostAddresses ∧ a.groupAddress = false ∧ a.zero = false) ∨
    InitializationSend f a dst = true

/-- RFC 1122 3.2.1.3 (a), RFC 2131 4.1: the binding `p` may hold the
permission to send from the unspecified address while the host acquires its
address: it is bound to a port, to every IPv4 address (no address, or
0.0.0.0) and to no remote, and no other receive port of `ports` holds its
port, so what it sends and takes for the acquisition is its own. -/
def BootstrapBinding (ports : List ReceivePort) (p : ReceivePort) : Prop :=
  p.port ≠ 0 ∧ (p.address = none ∨ (∃ a, p.address = some a ∧ a.isV4 = true ∧ a.zero = true)) ∧
    p.remote = none ∧ ∀ q ∈ ports, q ≠ p → q.port ≠ p.port

/-- GET_SRCADDR's answer is one of the host's addresses, of the remote's
family (RFC 1122 4.1.3.6 and 3.3.4.3). Stated over any address type, so the
rule reads the same for every representation of addresses. -/
def SourceAnswerOk {A : Type} (sameFamily : A → A → Bool) (hostAddresses : List A)
    (remote answer : A) : Prop :=
  answer ∈ hostAddresses ∧ sameFamily answer remote = true

/-- The largest UDP Length IP can carry with `optionOctets` octets of IP
options or IPv6 extension headers. RFC 791 3.1: "Total Length is the length
of the datagram, measured in octets, including internet header and data.
This field allows the length of a datagram to be up to 65,535 octets"; the
header is 20 octets plus options. RFC 8200 3: "Payload Length 16-bit unsigned
integer. Length of the IPv6 payload, i.e., the rest of the packet following
this IPv6 header, in octets. (Note that any extension headers ... present
are considered part of the payload, i.e., included in the length count.)" -/
def lengthLimit (v4 : Bool) (optionOctets : Nat) : Nat :=
  (if v4 then 65535 - 20 else 65535) - optionOctets

/-- Option octet length rounded up to a 32-bit boundary for IPv4 (RFC 791 3.1),
or raw extension-header octet length for IPv6.

RFC 791 3.1:
"Internet Header Length is the length of the internet header in 32 bit words,
and thus points to the beginning of the data."
"The internet header padding is used to ensure that the internet header ends
on a 32 bit boundary.  The padding is zero." -/
def paddedOptionLen (v4 : Bool) (optionOctets : Nat) : Nat :=
  if v4 then ((optionOctets + 3) / 4) * 4 else optionOctets

/-- Octet length of an IPv6 Routing header added by IP for `route` (8-octet
fixed header plus 16 octets per 128-bit address), or 0 for IPv4 or an empty
route.

"Each extension header is an integer multiple of 8 octets long, in order to
retain 8-octet alignment for subsequent headers." (RFC 8200 4).
RFC 8085 3.2: "To determine an appropriate UDP payload size, applications MUST
subtract the size of the IP header (which includes any IPv4 optional headers or
IPv6 extension headers) as well as the length of the UDP header (8 bytes) from
the PMTU size." -/
def routingHeaderLen (v4 : Bool) (route : List Ipv6Address) : Nat :=
  if v4 || route.isEmpty then 0 else 8 + 16 * route.length

/-- Effective IP option / extension-header octet overhead for a send: IPv4
options padded to a 32-bit boundary plus any IPv6 Routing header added by IP. -/
def effectiveOptionLen (f : SendFacts) (req : SendRequest) : Nat :=
  paddedOptionLen req.destination.isV4 req.options.length +
    routingHeaderLen req.destination.isV4 f.route

/-- The send's datagram fits: header plus data fit the UDP Length field and
the IP length field (`lengthLimit`, accounting for 32-bit-padded IPv4 options
and any IPv6 Routing header), IPv4 options fit the 4-bit IHL field (at most
40 octets), and, without local fragmentation or when DF is set
(`req.dontFragment = true`), header plus data plus effective option/extension
length fit MMS_S.

RFC 791 3.1 (Internet Header Format):
"IHL:  4 bits
  Internet Header Length is the length of the internet header in 32
  bit words, and thus points to the beginning of the data.  Note that
  the minimum value for a correct header is 5."
"The internet header padding is used to ensure that the internet header ends
on a 32 bit boundary.  The padding is zero."
With a 4-bit IHL the maximum IPv4 header length is 15 × 4 = 60 octets, leaving
at most 40 octets for IPv4 options beyond the 20-octet fixed header.

RFC 1122 3.3.3: "A host that does not implement local fragmentation MUST
ensure that the transport layer (for TCP) or the application layer (for UDP)
obtains MMS_S from the IP layer and does not send a datagram exceeding MMS_S
in size." "Note that <IP header size> in this equation will be 20, unless
the IP reserves space to insert IP options for its own purposes in addition
to any options inserted by the transport layer."

RFC 1191 6.2: "In this approach, when an attempt is made to SEND a datagram
with the DF bit set, and the datagram is larger than the PMTU estimate, the
SEND function should fail and return a suitable error indication."

RFC 8085 3.2: "To determine an appropriate UDP payload size, applications MUST
subtract the size of the IP header (which includes any IPv4 optional headers or
IPv6 extension headers) as well as the length of the UDP header (8 bytes) from
the PMTU size." -/
def SendFits (f : SendFacts) (req : SendRequest) : Prop :=
  let optLen := effectiveOptionLen f req
  (Datagram.mk req.srcPort req.dstPort req.data).Fits ∧
    (req.destination.isV4 = true → req.options.length ≤ 40) ∧
    headerLen + req.data.length ≤ lengthLimit req.destination.isV4 optLen ∧
    ((f.localFragmentation = false ∨ req.dontFragment = true) →
      headerLen + req.data.length + optLen ≤ f.mmsS)

/-- Why UDP may refuse a send: sending it would break the rule named. No RFC
requires UDP to send a datagram that breaks one of these rules, and none
gives another reason to refuse.

An application's request to send without a checksum is no reason: a datagram
with its checksum computed breaks no rule, over IPv4 or IPv6. RFC 8200 8.1:
"whenever originating a UDP packet, an IPv6 node must compute a UDP
checksum". RFC 6936 section 4, item 1: "An IPv6 sending node MAY use a
calculated RFC 2460 checksum for all datagrams that it sends." Over IPv4 the
application's control is a MAY (RFC 1122 4.1.3.4: "An application MAY
optionally be able to control whether a UDP checksum will be generated").
* `doesNotFit`: not `SendFits` (RFC 768 Fields, RFC 791 3.1, RFC 8200 3,
  RFC 1122 3.3.3).
* `sourceNotLocal`: the named source is not `SourceOk` (RFC 1122 4.1.3.6).
* `noSourceAddress`: the source is unspecified and IP has none for the
  destination (RFC 1122 3.3.4.3).
* `familyMismatch`: the source and destination are not of one IP version,
  so there is no pseudo-header (RFC 768, RFC 8200 8.1).
* `portNotSenders`: the source port is not the sending process's (RFC 768
  Fields: it "indicates the port of the sending process").
* `bufferFull`: the sending host's outbound send queue is full because
  earlier datagrams await the outbound interface or the datagram exceeds the
  configured send buffer capacity.
  RFC 8085 5: "This loss can also occur within the sending host, when an
  application sends data faster than the line rate of the outbound network
  interface."
* `optionsUnsupported`: the request names outbound IP options exceeding the
  configured IP SEND interface option limit (`SendFacts.maxOptions`). -/
inductive SendRefusal where
  | doesNotFit
  | sourceNotLocal
  | noSourceAddress
  | familyMismatch
  | portNotSenders
  | bufferFull
  | optionsUnsupported
  deriving DecidableEq

/-- The source a send uses: the named one, or IP's choice. -/
def sendSource (f : SendFacts) (req : SendRequest) : Option Address :=
  match req.source with
  | some a => some a
  | none => f.chosenSource

/-- The wire rules' send context for a send from `src`. -/
def sendCtx (f : SendFacts) (req : SendRequest) (addrs : IpAddrs) : SendCtx :=
  { addrs, checksumOff := req.checksumOff, route := f.route,
    routeSegmentsLeft := f.routeSegmentsLeft, tunnelPorts := f.tunnelPorts,
    receiverTunnelPorts := f.receiverTunnelPorts, requireChecksum := req.requireChecksum }

/-- What UDP does with a send: give IP `o`, reporting `reportedSource` to the
application, or refuse it. -/
inductive SendOutcome where
  | sent (o : IpSend) (reportedSource : Option Address)
  | refused (r : SendRefusal)

/-- The refusal's rule applies to this send. -/
def RefusalAllowed (f : SendFacts) (req : SendRequest) : SendRefusal → Prop
  | .doesNotFit => ¬ SendFits f req
  | .sourceNotLocal => ∃ a, req.source = some a ∧ ¬ SourceOk f a req.destination
  | .noSourceAddress => req.source = none ∧ f.chosenSource = none
  | .familyMismatch => ∃ a, sendSource f req = some a ∧ a.sameFamily req.destination = false
  | .portNotSenders => f.ownsSourcePort = false
  | .bufferFull =>
      f.sendQueueBusy = true ∨ ∃ cap, f.sendBuffer = some cap ∧ cap < req.data.length
  | .optionsUnsupported => ∃ m, f.maxOptions = some m ∧ m < req.options.length

/-- Every outcome the RFCs allow for a send.

A sent datagram:
* goes to the destination the application named, as protocol 17 (RFC 768
  Protocol Number: "This is protocol 17 (21 octal) when used in the Internet
  Protocol");
* carries the application's options, TTL, TOS, and DF flag unchanged, and the
  initialization flag of the send (`InitializationSend`):
  "UDP MUST pass these options to the IP layer." (RFC 1122 4.1.3.2).
  "The application interface to UDP MUST provide the full services of the
  IP/transport interface described in Section 3.4 of this document." (RFC
  1122 4.1.4). "An application-layer program MUST be able to set the TTL and
  TOS values as well as IP options for sending a UDP datagram, and these
  values must be passed transparently to the IP layer." (RFC 1122 4.1.4).
  "SEND(src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt => result ) where
  the parameters are defined in RFC-791." (RFC 1122 3.4).
  RFC 1122 3.2.1.6: "the default is all zero bits."
* uses `sendSource f req` — the source the application named, or IP's
  `GET_SRCADDR` choice (`f.chosenSource`) when unspecified — and that source
  is valid (`SourceOk`). When `reportedSource` is given, it equals that source.
  "An application program MUST be able to specify the IP source address to be
  used for sending a UDP datagram or to leave it unspecified (in which case
  the networking software will choose an appropriate source address).  There
  SHOULD be a way to communicate the chosen source address up to the
  application layer" (RFC 1122 4.1.3.5).
  RFC 1122 3.3.4.3: "If the application does not specify it, the transport
  layer must ask the IP layer to perform the conceptual mapping".
* is from a source port of the sending process (RFC 768 Fields);
* is an encoding the wire rules allow for its addresses (`Udp.Encodes`);
* fits (`SendFits`, RFC 791 3.1, RFC 1122 3.3.3).

* carries `o.receiverLimit = req.receiverLimit` (UDP never fabricates receiver
  reassembly assurance beyond what the application supplied):
  "A host doing PMTU Discovery must obey the rule that it not send IP
  datagrams larger than 576 octets unless it has permission from the
  receiver." (RFC 1191 3.1).
  RFC 8200 5: "An upper-layer protocol or application that depends on IPv6
  fragmentation to send packets larger than the MTU of a path should not send
  packets larger than 1500 octets unless it has assurance that the destination
  is capable of reassembling packets of that larger size."

A refused send has a reason the RFCs give (`RefusalAllowed`). -/
def SendAllowed (f : SendFacts) (req : SendRequest) : SendOutcome → Prop
  | .sent o reported =>
      ∃ src, o.Addressed src req.destination ∧
        o.protocol = protocolNumber.toNat ∧ o.options = req.options ∧
        o.hopLimit = req.ttl.map UInt8.toNat ∧ o.tos = sendTos req.tos ∧
        o.dontFragment = req.dontFragment ∧
        o.initializing = InitializationSend f src req.destination ∧
        o.receiverLimit = req.receiverLimit ∧
        sendSource f req = some src ∧ (∀ a, reported = some a → a = src) ∧
        SourceOk f src req.destination ∧ f.ownsSourcePort = true ∧
        SendFits f req ∧
        ∃ addrs, ipAddrs src req.destination = some addrs ∧
          Encodes (sendCtx f req addrs) ⟨req.srcPort, req.dstPort, req.data⟩ o.payload
  | .refused r => RefusalAllowed f req r

/-- The allowed outcomes with the SHOULDs added.
* "There SHOULD be a way to communicate the chosen source address up to the
  application layer (e.g, so that the application can later receive a reply
  datagram only from the corresponding interface)." (RFC 1122 4.1.3.5).
* RFC 8085 5.1: "A UDP sender SHOULD NOT use a source port value of zero"
  (`Udp.EncodesRecommended`). -/
def SendRecommended (f : SendFacts) (req : SendRequest) (r : SendOutcome) : Prop :=
  SendAllowed f req r ∧
  ∀ o reported, r = .sent o reported → ∃ src, o.Addressed src req.destination ∧
    reported = some src ∧ ∃ addrs, ipAddrs src req.destination = some addrs ∧
      EncodesRecommended (sendCtx f req addrs) ⟨req.srcPort, req.dstPort, req.data⟩ o.payload

/-! ## The IP/transport interface calls (RFC 1122 4.1.4, 3.4) -/

/-- IP's calls of RFC 1122 3.4 that UDP gives the application.
* "GET_SRCADDR(remote, TOS) -> local".
* "GET_MAXSIZES(local, remote, TOS) -> MMS_R, MMS_S ... MMS_R = maximum
  receive transport-message size. MMS_S = maximum send transport-message
  size." -/
structure IpCalls where
  getSrcAddr : Address → UInt8 → Option Address
  getMaxSizes : Address → Address → UInt8 → Nat × Nat

/-- The host's current addresses and the IP calls that answer for them: the
shared boundary record `StackBoundary.HostView`, over this file's addresses. -/
abbrev HostView := StackBoundary.HostView Address IpCalls

/-- RFC 1122 3.2.1.3 and 4.1.3.6, and RFC 4291 2.5.2, of IP: the host's
assigned addresses are unicast and nonzero, and GET_SRCADDR answers one of
them, of the remote's family (so every GET_SRCADDR answer satisfies `SourceOk`).

"When a host sends any datagram, the IP source address MUST be one of its own
IP addresses (but not a broadcast or multicast address)." (RFC 1122 3.2.1.3).
RFC 4291 2.5.2: "The address 0:0:0:0:0:0:0:0 is called the unspecified address.
It must never be assigned to any node." -/
def HostView.SourceSound (host : HostView) : Prop :=
  (∀ a ∈ host.addresses, a.groupAddress = false ∧ a.zero = false) ∧
  ∀ remote tos a, host.services.getSrcAddr remote tos = some a →
    SourceAnswerOk Address.sameFamily host.addresses remote a

/-- An application's call. RFC 1122 4.1.4: "The application interface to UDP
MUST provide the full services of the IP/transport interface described in
Section 3.4 of this document. Thus, an application using UDP needs the
functions of the GET_SRCADDR(), GET_MAXSIZES(), ADVISE_DELIVPROB(), and
RECV_ICMP() calls described in Section 3.4." RECV_ICMP is `IcmpAllowed`.
RFC 1122 3.4: "ADVISE_DELIVPROB(sense, local, remote, TOS) Here the parameter
sense is a 1-bit flag indicating whether positive or negative advice is
being given". -/
abbrev Query := StackBoundary.Query Address

/-- UDP's answer: GET_SRCADDR's result, GET_MAXSIZES's MMS_R and MMS_S, and
the advice as UDP passes it to IP: the shared boundary record
`StackBoundary.Reply`. -/
abbrev Reply := StackBoundary.Reply Address

/-- Each call gives IP's answer, and advice goes to IP as the application
gave it: the application has "the full services of the IP/transport
interface" (RFC 1122 4.1.4), so UDP hands on what IP answers. IP's
`GET_MAXSIZES` answers the MMS_S of the path to `remote`, which follows its
PMTU (RFC 1122 3.4; RFC 1191 6.1; RFC 8201 5.2), so the answer UDP gives
follows a reduced PMTU.
RFC 1122 4.1.4: "For example, GET_MAXSIZES() can be used to learn the effective
maximum UDP maximum datagram size for a particular {interface,remote host,TOS}
triplet." -/
def QueryAllowed (host : HostView) : Query → Reply → Prop
  | .srcAddr remote tos, .srcAddr l => l = host.services.getSrcAddr remote tos
  | .maxSizes l remote tos, .maxSizes r s =>
      let (r0, s0) := host.services.getMaxSizes l remote tos
      r = r0 ∧ s = s0
  | .advise p l r t, .advise p' l' r' t' => p' = p ∧ l' = l ∧ r' = r ∧ t' = t
  | _, _ => False

/-! ## Creating receive ports (RFC 768 User Interface, RFC 6056, RFC 8085 5.1) -/

/-- An application's request to create a receive port: the port, within one
local address or within every local address (`address = none`).

RFC 768 User Interface: "A user interface should allow the creation of new
receive ports".

RFC 1122 4.1.5, the MUSTs of section 4.1.3.5: "Applic layer can specify Local
IP addr" and "Applic layer specify wild Local IP addr". `remote`: the remote
address and port to filter on, if the application asks for that
(`ReceivePort`, RFC 8085 5).

`port = 0` names no port: RFC 6056 3.5's "bind(s, IP_address, port = *)",
for which "In some BSD-derived systems, the call to bind() will result in the
selection of an ephemeral port number." (RFC 6056 3.5). Zero is the value
RFC 768 gives a port field that is not used (RFC 768 Fields: "If not used,
a value of zero is inserted"). -/
structure BindRequest where
  address : Option Address
  port : Nat
  remote : Option (Address × Nat) := none

/-- The receive port a request asks for. -/
def BindRequest.receivePort (req : BindRequest) : ReceivePort := ⟨req.address, req.port, req.remote⟩

/-- The receive port a request asks for, on port `port`. -/
def BindRequest.withPort (req : BindRequest) (port : Nat) : ReceivePort :=
  ⟨req.address, port, req.remote⟩

/-- Why UDP may refuse to create a receive port. No RFC gives another reason.
* `portRange`: the port does not fit the 16-bit Destination Port field (RFC
  768 Format).
* `portZero`: RFC 8085 5.1: "A UDP receiver SHOULD NOT bind to port zero."
  The selection of an ephemeral port for a request that names none is what
  "some BSD-derived systems" do (RFC 6056 3.5), so a host need not select
  one.
* `notLocal`: the named address is not one of the host's: the application
  specifies a "Local IP addr" (RFC 1122 4.1.5).
* `familyMismatch`: the named local address and remote filter address are of
  different IP address families, so no IP datagram can match both (RFC 768;
  RFC 8200 8.1).
* `inUse`: a receive port already takes datagrams the requested one would
  take: the same port, an address both cover, and a remote both accept. UDP
  may refuse; no RFC requires the refusal, and when both are open a datagram
  goes to one receive port that takes it (`ArrivalAllowed`). No RFC sentence
  names this refusal; it is a reading of two.
  "Destination Port has a meaning within the context of a particular internet
  destination address." (RFC 768 Fields). RFC 7605 5, which RFC 8085 5.1
  gives for the use of UDP ports ("Recommendations for use of UDP ports are
  provided in [RFC7605]"): "The first purpose requires that each transport
  endpoint association (e.g., TCP connection or UDP pairwise association)
  using a given transport between a given pair of IP addresses use a
  different pair of port numbers". A second receive port that takes the
  datagrams of the same local address and port would give that port two
  meanings at one address.
* `noEphemeralPort`: the request names no port, and the selection of an
  ephemeral port ends in the pseudocode's "return ERROR" (RFC 6056 2.2,
  3.3; `Udp.Ephemeral.SelectsFor`).
* `tableFull`: the host has a configured receive-port table capacity
  (`maxPorts = some k`) and already holds at least `k` open receive ports. -/
inductive BindRefusal where
  | portRange
  | portZero
  | notLocal
  | familyMismatch
  | inUse
  | noEphemeralPort
  | tableFull
  deriving DecidableEq

/-- The result of a request to create a receive port: the port created, or a
refusal. -/
inductive BindOutcome where
  | bound (p : ReceivePort)
  | refused (r : BindRefusal)

/-- The IP address family a receive port constrains datagrams to, if any: its
local address's family when bound to a specific address, otherwise its remote
filter's family when connected, otherwise `none` (dual-stack wildcard). -/
def ReceivePort.family (p : ReceivePort) : Option Bool :=
  match p.address, p.remote with
  | some a, _ => some a.isV4
  | none, some (ra, _) => some ra.isV4
  | none, none => none

/-- Two receive ports overlap: the same port, an address both cover, a remote
both accept, and compatible IP address families (a socket bound to an IPv4
address and a wildcard-local socket connected to an IPv6 remote can never
match a common datagram). -/
def ReceivePort.Overlaps (p q : ReceivePort) : Prop :=
  p.port = q.port ∧ (p.address = none ∨ q.address = none ∨ p.address = q.address) ∧
    (p.remote = none ∨ q.remote = none ∨ p.remote = q.remote) ∧
    (p.family = none ∨ q.family = none ∨ p.family = q.family)

/-- The five-tuples of receive port `q` are unique among `ports`: no receive
port already takes a datagram `q` would take.

RFC 6056 2.2: "As each communication instance is identified by the
five-tuple {protocol, local IP address, local port, remote IP address,
remote port}, the selection of ephemeral port numbers must result in a
unique five-tuple." A receive port of every local address, or one that names
no remote, stands for each five-tuple it takes datagrams of; two receive
ports share a five-tuple exactly when they overlap. -/
def ReceivePort.Unique (ports : List ReceivePort) (q : ReceivePort) : Prop :=
  ∀ p ∈ ports, ¬ p.Overlaps q

/-- Port `port` is in use: a receive port has it. RFC 6056 2.2's
check_suitable_port "may, in addition, check that the port number is not in
use". -/
def ReceivePort.InUse (ports : List ReceivePort) (port : Nat) : Prop :=
  ∃ p ∈ ports, p.port = port

/-- The selection of an ephemeral port for request `req` (RFC 6056) gives
`result`: check_suitable_port reads the five-tuples of the receive port the
request would make on each port (`ReceivePort.Unique`) and the ports in use
(`ReceivePort.InUse`). When no remote endpoint is known (`req.remote = none`),
hash-based Algorithms 3 and 4 cannot compute `F(local_IP, remote_IP,
remote_port, secret_key)`.

"The remote IP address is the primary separator and must be included in the
offset calculation." (RFC 6056 3.3.3).
RFC 6056 3.5: "However, as neither the remote IP address nor the remote port
will be available to the ephemeral port selection function, the hash function
F() used in Algorithm 3 and Algorithm 4 will not have all the required
arguments, and thus the result of the hash function will be impossible to
compute." -/
def EphemeralSelects (f : Ephemeral.Facts) (d : Ephemeral.Draw) (ports : List ReceivePort)
    (req : BindRequest) (result : Option Nat) : Prop :=
  (req.remote = none → f.algorithm ≠ .hash ∧ f.algorithm ≠ .doubleHash) ∧
  Ephemeral.SelectsFor f d (fun port => ReceivePort.Unique ports (req.withPort port))
    (ReceivePort.InUse ports) result

/-- The refusal's rule applies to this request.
"Source Port is an optional field, when meaningful, it indicates the port of
the sending process, and may be assumed to be the port to which a reply
should be addressed in the absence of any other information.  If not used, a
value of zero is inserted." (RFC 768 Fields).
RFC 8085 5.1: "A UDP receiver SHOULD NOT bind to port zero." -/
def BindRefusalAllowed (hostAddresses : List Address) (ports : List ReceivePort)
    (f : Ephemeral.Facts) (d : Ephemeral.Draw) (req : BindRequest)
    (maxPorts : Option Nat := none) : BindRefusal → Prop
  | .portRange => 65536 ≤ req.port ∨ ∃ ra rp, req.remote = some (ra, rp) ∧ 65536 ≤ rp
  | .portZero => req.port = 0 ∨ ∃ ra, req.remote = some (ra, 0)
  | .notLocal => ∃ a, req.address = some a ∧ a ∉ hostAddresses
  | .familyMismatch => ∃ la ra rp, req.address = some la ∧ req.remote = some (ra, rp) ∧
      la.sameFamily ra = false
  | .inUse => ∃ q ∈ ports, q.Overlaps req.receivePort
  | .noEphemeralPort => req.port = 0 ∧ EphemeralSelects f d ports req none
  | .tableFull => ∃ k, maxPorts = some k ∧ k ≤ ports.length

/-- Every outcome the RFCs allow for a request to create a receive port: the
port the application named, within a local address of the host or every
address ("Applic layer can specify Local IP addr", "Applic layer specify wild
Local IP addr", RFC 1122 4.1.5), with any named remote port nonzero and in the
16-bit range (RFC 768 Format, Fields: port zero means unused Source Port, so
`ReceivePort.FromRemote` can never match a remote port of zero; RFC 8085 5.1)
and matching the local address family when both are named, and not already
present as an identical receive port (`p ∉ ports`); for a request that names no
port, the ephemeral port selected from the environment-supplied draw `d`
(RFC 6056 3.5: "the call to bind() will result in the selection of an ephemeral
port number"; `EphemeralSelects`); or a refusal with a reason
(`BindRefusalAllowed`). -/
def BindAllowed (hostAddresses : List Address) (ports : List ReceivePort) (f : Ephemeral.Facts)
    (d : Ephemeral.Draw) (req : BindRequest) (maxPorts : Option Nat := none) : BindOutcome → Prop
  | .bound p =>
      (∀ a, req.address = some a → a ∈ hostAddresses) ∧
      (∀ ra rp, req.remote = some (ra, rp) →
        1 ≤ rp ∧ rp < 65536 ∧ ∀ la, req.address = some la → la.sameFamily ra = true) ∧
      p ∉ ports ∧
      ((p = req.receivePort ∧ req.port < 65536) ∨
        (req.port = 0 ∧ ∃ port, p = req.withPort port ∧ EphemeralSelects f d ports req (some port)))
  | .refused r => BindRefusalAllowed hostAddresses ports f d req maxPorts r

/-- RFC 8085 5.1: "A UDP receiver SHOULD NOT bind to port zero." -/
def BindRecommended : BindOutcome → Prop
  | .bound p => p.port ≠ 0
  | .refused _ => True

/-! ## Receive operations (RFC 768 User Interface, RFC 1122 4.1.4 and 3.4 RECV) -/

/-- Every outcome the RFCs allow for a receive operation on receive port `p`:
a datagram held for `p`, or nothing when none is held. RFC 768 User Interface:
"receive operations on the receive ports that return the data octets and an
indication of source port and source address". RFC 1122 4.1.4: "The
application interface to UDP MUST provide the full services of the
IP/transport interface described in Section 3.4 of this document." Its
receive is RFC 1122 3.4's "RECV(BufPTR, prot => result, src, dst, SpecDest,
TOS, len, opt)": a held datagram carries its source and destination and
specific destination (`Udp.Delivered`), its options and, when UDP passes it,
its TOS (`Held`). A datagram goes to the application only as the result of a
receive operation. The RFCs fix no order among the held datagrams (RFC 8085
5: "UDP-based applications need to be robust to reordering and delay").
`held'` is what stays held. -/
def ReceiveAllowed (held : List Held) (p : ReceivePort) : Option Held → List Held → Prop
  | some h, held' => ∃ pre post, held = pre ++ h :: post ∧ h.port = p ∧ held' = pre ++ post
  | none, held' => (∀ h ∈ held, h.port ≠ p) ∧ held' = held

/-! ## Path MTU notices from IP (RFC 1191 3, 6.2; RFC 8201 4, 5.2) -/

/-- The effective destination address for PMTU lookup when an IPv6 Routing
header has nonzero Segments Left (RFC 8201 5.2).

RFC 8201 5.2: "If Segments Left is greater than zero, the destination address
is the last address (Address[n]) in the Routing header." -/
def effectiveDestination (f : SendFacts) (dst : Address) : Address :=
  match dst with
  | .v4 _ _ => dst
  | .v6 d hd =>
      if 0 < f.routeSegmentsLeft then
        match f.route.getLast? with
        | some last => .v6 last.val last.property
        | none => .v6 d hd
      else .v6 d hd

/-- What UDP does with IP's notice that a path's estimate may be probed for
a larger one.
"Hosts MAY detect increases in Path MTU" (RFC 1191 3);
"Nodes may detect increases in PMTU" (RFC 8201 4);
RFC 8201 5.4: "A packetization layer (e.g., TCP) must use the PMTU for the
path(s) in use by a connection".
UDP holds no connection and sends no datagram of its own, so it may either
pass the notice to the application (`notified`) or let the probe go
(`declined`). -/
inductive ProbeResult where
  | notified (n : PathNotice)
  | declined

/-! ## The host across events

The host's state that the rules read is its receive ports, what is held for
them, and the count of sends handed to IP whose
error indication has not been consumed (`State`). Only the application changes
the receive ports: creating a receive port adds it (RFC 768 User Interface:
"the creation of new receive ports"), and closing one removes it. RFC 8085 5:
"One application may close a socket or terminate, followed in time by another
application receiving on the same port. This later application may then receive
packets intended for the first application that were delayed in the network." A
closed port holds nothing more, and a datagram can again arrive "addressed to a
UDP port for which there is no pending LISTEN call" (RFC 1122 4.1.3.1). A
delivery adds to what is held for its port; a receive operation takes one held
datagram. Each event's facts from IP and the application (`ReceiveSettings`,
the host's addresses, `TunnelPorts`, `SendFacts`, `HostView`, the host's facts
for selecting ephemeral ports) come with the event. `Message` is the semantic
ICMP type of the errors IP hands up (`IcmpError`). -/

/-- What UDP does when IP answers a SEND with an error indication.

"The application interface to UDP MUST provide the full services of the
IP/transport interface described in Section 3.4 of this document." (RFC 1122
4.1.4).
"SEND(src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt
     => result )
where the parameters are defined in RFC-791." (RFC 1122 3.4).
RFC 791 3.3: "result = response OK = datagram sent ok Error = error in
arguments or local network error".

* `passedUp reason`: UDP passes IP's SEND refusal indication up to the
  application. -/
inductive SendErrorResult where
  | passedUp (reason : StackBoundary.SendRefusal)

/-- What became of a call about the bootstrap permission: the receive port
holds it (`permitted`), was not given it (`refused`), or no longer holds it
(`ended`). -/
inductive BootstrapResult where
  | permitted
  | refused
  | ended

/-- What happens at UDP's two interfaces. -/
inductive Event (Message : Type) where
  | arrival (s : ReceiveSettings) (a : Arrival)
  | acquiredArrival (s : ReceiveSettings) (a : Arrival)
  | icmp (hostAddresses : List Address) (sendTunnelPorts : TunnelPorts) (e : IcmpError Message)
  | send (f : SendFacts) (req : SendRequest)
  | query (host : HostView) (q : Query)
  | bind (hostAddresses : List Address) (f : Ephemeral.Facts) (d : Ephemeral.Draw)
      (req : BindRequest) (maxPorts : Option Nat := none)
  | close (p : ReceivePort)
  | receive (p : ReceivePort) (bufCap : Option Nat := none)
  | probeDue (n : PathNotice)
  | sendError (reason : StackBoundary.SendRefusal)
  | permitBootstrap (p : ReceivePort)
  | endBootstrap (p : ReceivePort)

/-- What UDP gives back for an event. -/
inductive Result (Message : Type) where
  | arrival (r : ArrivalResult)
  | icmp (r : IcmpResult Message)
  | send (r : SendOutcome)
  | reply (r : Reply)
  | bind (r : BindOutcome)
  | closed
  | received (r : Option Held)
  | receiveTooSmall (needed : Nat)
  | probe (r : ProbeResult)
  | sendError (r : SendErrorResult)
  | bootstrap (r : BootstrapResult)

/-- The state after an arrival's outcome: a delivered datagram is held for its
receive port. -/
def State.afterArrival (st : State) : ArrivalResult → State
  | .deliver p d o t => { st with held := st.held ++ [⟨p, d, o, t⟩] }
  | _ => st

/-- One step of the host: from state `st`, event `e` gets result `r` and
leaves state `st'`.

RFC 1122 4.1.4: "For example, GET_MAXSIZES() can be used to learn the effective
maximum UDP maximum datagram size for a particular {interface,remote host,TOS}
triplet." Accordingly, `.query host q` gives IP's answer (`QueryAllowed`),
which follows the PMTU, and a send is bounded by IP's MMS_S (`SendFacts.mmsS`).
UDP learns of a decreased PMTU as IP's Packet Too Big or Fragmentation Needed
error about a datagram it sent, which goes up to the sending receive port
(`IcmpAllowed`, `too_big_reaches_sender`), or as IP's error indication for a
SEND larger than the PMTU (`sendError`) (RFC 1191 6.2; RFC 8201 5.2). -/
def Step {Message : Type} (st : State) : Event Message → Result Message → State → Prop
  | .arrival s a, .arrival r, st' => ArrivalAllowed st s a r ∧ st' = st.afterArrival r
  | .acquiredArrival s a, .arrival r, st' =>
      AcquiredArrivalAllowed st s a r ∧ st' = st.afterArrival r
  | .icmp h tp e, .icmp r, st' => IcmpAllowed st.ports h tp e r ∧ st' = st
  | .send f req, .send r, st' =>
      SendAllowed f req r ∧
      st' = match r with
        | .sent _ _ => { st with sent := st.sent + 1 }
        | .refused _ => st
  | .query host q, .reply r, st' => QueryAllowed host q r ∧ st' = st
  | .bind h f d req mp, .bind r, st' => BindAllowed h st.ports f d req mp r ∧
      st' = { st with ports := match r with
        | .bound p => p :: st.ports
        | .refused _ => st.ports }
  | .close p, .closed, st' =>
      st' = { st with ports := st.ports.erase p, held := st.held.filter (fun h => h.port != p),
                      bootstrap := st.bootstrap.filter (fun q => q != p) }
  | .receive p _, .received r, st' =>
      ∃ held', ReceiveAllowed st.held p r held' ∧ st' = { st with held := held' }
  | .receive p (some cap), .receiveTooSmall needed, st' =>
      (∃ h ∈ st.held, h.port = p ∧ needed = h.datagram.data.length + h.options.length ∧
        cap < needed) ∧ st' = st
  | .probeDue n, .probe (.notified n'), st' => n' = n ∧ st' = st
  | .probeDue _, .probe .declined, st' => st' = st
  | .sendError reason, .sendError (.passedUp reason'), st' =>
      0 < st.sent ∧ reason' = reason ∧ st' = { st with sent := st.sent - 1 }
  | .permitBootstrap p, .bootstrap .permitted, st' =>
      p ∈ st.ports ∧ BootstrapBinding st.ports p ∧
        st' = { st with bootstrap := p :: st.bootstrap.filter (fun q => q != p) }
  | .permitBootstrap _, .bootstrap .refused, st' => st' = st
  | .endBootstrap p, .bootstrap .ended, st' =>
      st' = { st with bootstrap := st.bootstrap.filter (fun q => q != p) }
  | _, _, _ => False

/-! ## Facts about the rules -/

/-- A datagram whose checksum is nonzero and wrong is silently discarded: no
outcome delivers it or asks for an ICMP message
(RFC 1122 4.1.3.4). -/
theorem bad_checksum_silent (st : State) (s : ReceiveSettings) (a : Arrival)
    (ctx : RecvCtx) (hc : a.ctx s = some ctx)
    (h : Header) (hp : parseHeader a.bytes = some h) (hz : h.checksum ≠ noChecksum)
    (bad : ¬ ChecksumMatches ctx a.bytes h) (r : ArrivalResult)
    (allowed : ArrivalAllowed st s a r) : ∃ e l z, r = .reject e l z := by
  have never : ∀ d, ¬ Receive ctx a.bytes (.accept d) := by
    rintro d ⟨h', hp', _, _, (⟨_, hm, _⟩ | ⟨hz', _⟩), _⟩
    · rw [hp] at hp'; cases hp'; exact bad hm
    · rw [hp] at hp'; cases hp'; exact hz hz'
  obtain ⟨ctx', hc', allowed⟩ := allowed
  rw [hc] at hc'
  cases hc'
  cases r with
  | deliver p d o t => exact absurd allowed.1 (never d)
  | lost p d => exact absurd allowed.1 (never d)
  | reject e l z => exact ⟨e, l, z, rfl⟩
  | unclaimed pu => obtain ⟨⟨d, hd, _⟩, _⟩ := allowed; exact absurd hd (never d)

/-- A datagram from an invalid source is never delivered (RFC 1122
4.1.3.6). -/
theorem invalid_source_not_delivered (st : State) (s : ReceiveSettings) (a : Arrival)
    (addrs : IpAddrs) (ha : a.addrs = some addrs)
    (invalid : InvalidSource a.sourceFacts (srcOf addrs) = true) (p : ReceivePort) (d : Delivered)
    (o : Bytes) (t : Option UInt8) : ¬ ArrivalAllowed st s a (.deliver p d o t) := by
  rintro ⟨ctx, hc, ⟨_, _, _, hs, _⟩, _⟩
  simp only [Arrival.ctx, ha, Option.map_some, Option.some.injEq] at hc
  subst hc
  simp [Arrival.ctxAt, invalid] at hs

/-- A Source Quench is never passed up (RFC 6633 5). -/
theorem source_quench_discarded {Message : Type} (ports : List ReceivePort) (hosts : List Address)
    (tp : TunnelPorts) (e : IcmpError Message) (q : sourceQuench e.isV4 e.type = true)
    (p : ReceivePort) (e' : IcmpError Message) : ¬ IcmpAllowed ports hosts tp e (.passedUp p e') := by
  rintro ⟨_, hq, _⟩
  rw [q] at hq
  cases hq

/-- The ICMP error reports a decreased PMTU: ICMPv4 Destination Unreachable,
code 4, "fragmentation needed and DF set" (RFC 792; RFC 1191 4), or ICMPv6
Packet Too Big, type 2 (RFC 4443 3.2; RFC 8201 4). -/
def PathTooBig {Message : Type} (e : IcmpError Message) : Prop :=
  if e.isV4 then e.type = 3 ∧ e.control.bytes.getD 1 0 = 4 else e.type = 2

/-- A Packet Too Big or Fragmentation Needed about a datagram a receive port
sent reaches that port as an ICMP error, whole, and is never discarded: the
notification of a decreased PMTU UDP owes the application (RFC 1191 6.2: "The
packetization layers must be notified about decreases in the PMTU"; RFC 1122
4.1.3.3: "UDP MUST pass to the application layer all ICMP error messages that
it receives from the IP layer"). The check of RFC 6936 section 4, item 10
(`IcmpActOk`) still applies. -/
theorem too_big_reaches_sender {Message : Type} (ports : List ReceivePort)
    (hosts : List Address) (tp : TunnelPorts) (e : IcmpError Message) (hptb : PathTooBig e)
    (p : ReceivePort) (hp : p ∈ ports) (hsent : p.Sent hosts e)
    (hact : IcmpActOk ports hosts tp e) :
    IcmpAllowed ports hosts tp e (.passedUp p e) ∧
      ∀ logged, ¬ IcmpAllowed ports hosts tp e (.discarded logged) := by
  have hsq : sourceQuench e.isV4 e.type = false := by
    unfold PathTooBig at hptb
    unfold sourceQuench
    cases h4 : e.isV4
    · rfl
    · simp only [h4, ↓reduceIte] at hptb
      rw [hptb.1]; decide
  refine ⟨⟨rfl, hsq, hp, hsent, hact⟩, fun logged h => ?_⟩
  rcases h with h | h | h
  · rw [hsq] at h; cases h
  · exact h p hp hsent
  · exact h hact

/-- A refused send needs a reason: a send that fits, from a valid named source
of the destination's family and a port of the sending process, cannot be
refused, whatever it asks of the checksum. -/
theorem refusal_needs_reason (f : SendFacts) (req : SendRequest) (a : Address)
    (fits : SendFits f req) (named : req.source = some a) (ok : SourceOk f a req.destination)
    (family : a.sameFamily req.destination = true)
    (owns : f.ownsSourcePort = true)
    (hbuf : f.sendQueueBusy = false ∧ ∀ cap, f.sendBuffer = some cap → req.data.length ≤ cap)
    (hopt : ∀ m, f.maxOptions = some m → req.options.length ≤ m)
    (r : SendRefusal) : ¬ RefusalAllowed f req r := by
  cases r with
  | doesNotFit => exact fun h => h fits
  | sourceNotLocal => rintro ⟨b, hb, hn⟩; rw [named] at hb; cases hb; exact hn ok
  | noSourceAddress => rintro ⟨hn, _⟩; rw [named] at hn; cases hn
  | familyMismatch =>
      rintro ⟨b, hb, hf⟩
      simp only [sendSource, named] at hb
      cases hb
      rw [family] at hf
      cases hf
  | portNotSenders =>
      intro h
      have h' : f.ownsSourcePort = false := h
      rw [owns] at h'
      cases h'
  | bufferFull =>
      rintro (hb | ⟨cap, hcap, hlt⟩)
      · rw [hbuf.1] at hb; cases hb
      · exact absurd hlt (Nat.not_lt.2 (hbuf.2 cap hcap))
  | optionsUnsupported =>
      rintro ⟨m, hm, hlt⟩
      exact absurd hlt (Nat.not_lt.2 (hopt m hm))

/-! ## Examples from the RFC rules -/

private def exHost : Address := .v4 [192, 0, 2, 1] rfl

/-- RFC 1122 3.2.1.3 (c) and Class D: limited broadcast and multicast are
invalid sources; a unicast host address is not, and neither is a loopback
address from inside the host. -/
example : addressInvalidAsSource (.v4 [255, 255, 255, 255] rfl) = true := by decide
example : addressInvalidAsSource (.v4 [224, 0, 0, 1] rfl) = true := by decide
example : addressInvalidAsSource exHost = false := by decide
example : InvalidSource {} (.v4 [127, 0, 0, 1] rfl) = true := by decide
example : InvalidSource { fromOutside := false } (.v4 [127, 0, 0, 1] rfl) = false := by decide
example : InvalidSource { directedBroadcast := true } exHost = true := by decide

/-- RFC 6633 5: ICMPv4 type 4 is Source Quench; ICMPv6 type 4 is Parameter
Problem (RFC 4443 3.4). -/
example : sourceQuench true 4 = true := by decide
example : sourceQuench false 4 = false := by decide
example : sourceQuench true 3 = false := by decide

/-- Send facts with no host address yet, from a binding with the bootstrap
permission or without it. -/
private def exFacts (boot : Bool) : SendFacts where
  hostAddresses := []
  bootstrap := boot
  ownsSourcePort := true
  chosenSource := none
  mmsS := 0

private def exBcast : Address := .v4 [255, 255, 255, 255] rfl

/-- RFC 1122 3.2.1.3 (a): 0.0.0.0 is a valid source only for a send under the
bootstrap permission, to the limited broadcast address; `::`, a unicast
destination, and a broadcast source never are, and without the permission
0.0.0.0 is not either. -/
example : SourceOk (exFacts true) (.v4 [0, 0, 0, 0] rfl) exBcast :=
  Or.inr rfl

example : ¬ SourceOk (exFacts true) (.v6 (List.replicate 16 0) rfl)
    (.v6 (List.replicate 16 0xff) rfl) := by
  rintro (⟨h, _⟩ | h)
  · cases h
  · revert h; decide

example : ¬ SourceOk (exFacts true) (.v4 [0, 0, 0, 0] rfl) (.v4 [192, 0, 2, 1] rfl) := by
  rintro (⟨h, _⟩ | h)
  · cases h
  · revert h; decide

example : ¬ SourceOk (exFacts true) exBcast exBcast := by
  rintro (⟨h, _⟩ | h)
  · cases h
  · revert h; decide

example : ¬ SourceOk (exFacts false) (.v4 [0, 0, 0, 0] rfl) exBcast := by
  rintro (⟨h, _⟩ | h)
  · cases h
  · revert h; decide

/-- RFC 8085 5.1: a receive port on port zero is not the recommended bind. -/
example : ¬ BindRecommended (.bound ⟨none, 0, none⟩) := fun h => h rfl

/-! ## Concrete witnesses for `ReceiveSettings.receiveBuffer` (`ExceedsBuffer`) -/

private def exBufPort : ReceivePort := ⟨none, 53, none⟩

private def exBufAddrs : IpAddrs := .v4 [192, 0, 2, 1] [198, 51, 100, 2] rfl rfl

private def mkV4ZeroCksumArrival (hi lo : UInt8) (payloadLen : Nat) : Arrival :=
  { source := [192, 0, 2, 1]
    destination := [198, 51, 100, 2]
    specificDestination := some [198, 51, 100, 2]
    bytes := [4, 210, 0, 53, hi, lo, 0, 0] ++ List.replicate payloadLen 0x61
    options := []
    tos := 0
    replyAllowed := true
    directedBroadcast := false
    interfaceAddresses := [[198, 51, 100, 2]]
    link := .unicast
    sourceDirectedBroadcast := false
    fromOutside := true
    sourceAnycast := false }

private def mkV4ZeroCksumDelivered (payloadLen : Nat) : Delivered :=
  { srcPort := some 1234
    dstPort := 53
    data := List.replicate payloadLen 0x61
    addrs := exBufAddrs
    checksummed := false
    specificDestination := some [198, 51, 100, 2] }

private theorem mkV4ZeroCksum_accept (s : ReceiveSettings) (hs : s.refuseNoChecksum = false)
    (hi lo : UInt8) (payloadLen : Nat) (hbe : be16 hi lo = 8 + payloadLen) :
    let a := mkV4ZeroCksumArrival hi lo payloadLen
    let ctx := a.ctxAt s exBufAddrs
    a.ctx s = some ctx ∧ Receive ctx a.bytes (.accept (mkV4ZeroCksumDelivered payloadLen)) := by
  intro a ctx
  have hctx : a.ctx s = some ctx := by
    simp [Arrival.ctx, Arrival.addrs, ipAddrsOf, a, mkV4ZeroCksumArrival, ctx, exBufAddrs]
  refine ⟨hctx, ?_⟩
  let h : Header := ⟨1234, 53, 8 + payloadLen, 0⟩
  have hbytes : a.bytes = [4, 210, 0, 53, hi, lo, 0, 0] ++ List.replicate payloadLen 0x61 := rfl
  have hparse : parseHeader a.bytes = some h := by
    rw [hbytes]
    simp only [parseHeader, List.cons_append]
    congr 1
    rw [Header.mk.injEq]
    exact ⟨by decide, by decide, hbe, by decide⟩
  have hblen : a.bytes.length = 8 + payloadLen := by
    rw [hbytes, List.length_append, List.length_replicate]
    rfl
  have hdata : datagramData a.bytes h = List.replicate payloadLen 0x61 := by
    rw [datagramData, datagramBytes]
    have htake : a.bytes.take h.length = a.bytes :=
      List.take_of_length_le (by rw [hblen])
    rw [htake, hbytes]
    exact List.drop_left' rfl
  refine ⟨h, hparse, ⟨by simp [h, headerLen], by rw [hblen]⟩, ?_,
    Or.inr ⟨rfl, Or.inl rfl, Or.inl rfl, ?_, rfl⟩,
    rfl, rfl, hdata.symm, rfl, rfl, ?_⟩
  · show InvalidSource { directedBroadcast := false, fromOutside := true, anycast := false }
      (srcOf exBufAddrs) = false
    decide
  · simp [RefusesNoChecksum, ctx, Arrival.ctxAt, exBufAddrs, IpAddrs.isV6, hs]
  · show SpecificDestinationValid ctx
    simp [SpecificDestinationValid, ctx, Arrival.ctxAt, exBufAddrs, a, mkV4ZeroCksumArrival]

/-- Positive witness (`ReceiveSettings.receiveBuffer`): with an 8192-octet
receive buffer (`net`'s real configuration, `548 ≤ 8192`), an empty receive
port (`held = []`) may drop (`.lost`) a valid 8193-octet datagram because
`8192 < 0 + 8193` exceeds the configured receive buffer capacity. -/
theorem receiveBuffer_pos_oversize_lost :
    ArrivalAllowed { ports := [exBufPort], held := [] } { receiveBuffer := some 8192 }
      (mkV4ZeroCksumArrival 32 9 8193) (.lost exBufPort (mkV4ZeroCksumDelivered 8193)) := by
  obtain ⟨hctx, hacc⟩ := mkV4ZeroCksum_accept { receiveBuffer := some 8192 } rfl 32 9 8193 (by decide)
  refine ⟨_, hctx, hacc, List.mem_singleton_self _, ⟨rfl, Or.inl rfl, trivial⟩, Or.inr ⟨?_, ?_⟩⟩
  · simp only [minReceiveBuffer, mkV4ZeroCksumDelivered, exBufAddrs]
    decide
  · dsimp only [mkV4ZeroCksumArrival, mkV4ZeroCksumDelivered]
    rw [List.length_nil, List.length_replicate]
    decide

/-- Negative witness 1 (`ReceiveSettings.receiveBuffer`): with the same
8192-octet receive buffer and empty receive port (`held = []`), `ArrivalAllowed`
rejects `.lost` for a valid 548-octet datagram that fits (`548 ≤ 8192`): it
MUST be delivered. -/
theorem receiveBuffer_neg_fits_not_lost :
    ¬ ArrivalAllowed { ports := [exBufPort], held := [] } { receiveBuffer := some 8192 }
        (mkV4ZeroCksumArrival 2 44 548) (.lost exBufPort (mkV4ZeroCksumDelivered 548)) := by
  rintro ⟨ctx, _, _, _, _, hw | he⟩
  · obtain ⟨_, hmem, _⟩ := hw
    cases hmem
  · have hlt := he.2
    dsimp only [mkV4ZeroCksumArrival, mkV4ZeroCksumDelivered] at hlt
    rw [List.length_nil, List.length_replicate] at hlt
    exact absurd hlt (by decide)

/-- Negative witness 2 (`ReceiveSettings.receiveBuffer`): configuring a tiny
100-octet receive buffer below RFC 1122 3.3.2's 548-octet IPv4 minimum does NOT
permit dropping a mandatory-minimum 500-octet datagram into an empty buffer. -/
theorem receiveBuffer_neg_below_rfc_min_not_lost :
    ¬ ArrivalAllowed { ports := [exBufPort], held := [] } { receiveBuffer := some 100 }
        (mkV4ZeroCksumArrival 1 252 500) (.lost exBufPort (mkV4ZeroCksumDelivered 500)) := by
  rintro ⟨ctx, _, _, _, _, hw | he⟩
  · obtain ⟨_, hmem, _⟩ := hw
    cases hmem
  · have hmin : minReceiveBuffer true ≤ 100 := he.1
    exact absurd hmin (by decide)

#print axioms receiveBuffer_pos_oversize_lost
#print axioms receiveBuffer_neg_fits_not_lost
#print axioms receiveBuffer_neg_below_rfc_min_not_lost

/-! ## Concrete witnesses for RFC 2131 pre-address broadcast and finite-resource refusals -/

private def dhcpUnspec : Address := .v4 [0, 0, 0, 0] rfl
private def dhcpBcast : Address := .v4 [255, 255, 255, 255] rfl
private def dhcpServer : Address := .v4 [192, 0, 2, 1] rfl
private def dhcpWildPort : ReceivePort := ⟨none, 68, none⟩
private def dhcpBoundPort : ReceivePort := ⟨some exHost, 68, none⟩

private def dhcpDiscoverReq : SendRequest :=
  { srcPort := 68, source := some dhcpUnspec, destination := dhcpBcast, dstPort := 67,
    data := [1, 2, 3, 4] }

private def dhcpSendFacts (boot : Bool) : SendFacts :=
  { hostAddresses := [], bootstrap := boot, ownsSourcePort := true,
    chosenSource := none, mmsS := 1480 }

/-- Positive witness (RFC 2131 4.1, RFC 1122 3.2.1.3 (a)):
RFC 2131 4.1: "DHCP uses UDP as its transport protocol.  DHCP messages from a client
to a server are sent to the 'DHCP server' port (67), and DHCP
messages from a server to a client are sent to the 'DHCP client' port
(68)."
A binding with the bootstrap permission sending `0.0.0.0:68 -> 255.255.255.255:67`
is allowed by `SendAllowed` with `o.initializing = true`. -/
theorem dhcp_pre_address_send_pos :
    ∃ o, SendAllowed (dhcpSendFacts true) dhcpDiscoverReq (.sent o (some dhcpUnspec)) ∧
      o.initializing = true ∧ o.source = [0, 0, 0, 0] ∧ o.destination = [255, 255, 255, 255] := by
  let addrs : IpAddrs := .v4 [0, 0, 0, 0] [255, 255, 255, 255] rfl rfl
  let dg : Datagram := ⟨68, 67, [1, 2, 3, 4]⟩
  let ck := transmittedChecksum (computedChecksum addrs (layout dg 0))
  let o : IpSend :=
    { ipv6 := false, source := [0, 0, 0, 0], destination := [255, 255, 255, 255],
      protocol := protocolNumber.toNat, tos := 0, hopLimit := none, dontFragment := false,
      options := [], payload := layout dg ck, initializing := true, receiverLimit := none }
  refine ⟨o, ⟨dhcpUnspec, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (fun _ h => (Option.some.inj h).symm), Or.inr rfl, rfl, ?_, addrs, rfl,
    by decide, by decide, by decide, ck, rfl, Or.inl rfl⟩, rfl, rfl, rfl⟩
  simp [SendFits, Datagram.Fits, lengthLimit, effectiveOptionLen, paddedOptionLen,
    routingHeaderLen, dhcpSendFacts, dhcpDiscoverReq, dhcpBcast, Address.isV4, headerLen, maxLength]

/-- Negative witness (RFC 1122 3.2.1.3 (a)): port numbers alone give no
permission. A binding without it (an ordinary wildcard binding on port 68)
sending `0.0.0.0:68 -> 255.255.255.255:67` is rejected by `SendAllowed`. -/
theorem dhcp_pre_address_send_neg (o : IpSend) (rep : Option Address) :
    ¬ SendAllowed (dhcpSendFacts false) dhcpDiscoverReq (.sent o rep) := by
  rintro ⟨src, -, -, -, -, -, -, -, -, hsrc, -, hok, -⟩
  simp only [sendSource, dhcpDiscoverReq, Option.some.injEq] at hsrc
  subst hsrc
  rcases hok with ⟨hmem, -⟩ | hinit
  · cases hmem
  · revert hinit; decide

/-- Negative witness (RFC 1122 3.2.1.3 (a)): the permission covers the
acquisition's broadcast only; a unicast from 0.0.0.0 is rejected even under
it. -/
theorem bootstrap_unicast_send_neg (o : IpSend) (rep : Option Address) :
    ¬ SendAllowed (dhcpSendFacts true) { dhcpDiscoverReq with destination := dhcpServer }
      (.sent o rep) := by
  rintro ⟨src, -, -, -, -, -, -, -, -, hsrc, -, hok, -⟩
  simp only [sendSource, dhcpDiscoverReq, Option.some.injEq] at hsrc
  subst hsrc
  rcases hok with ⟨hmem, -⟩ | hinit
  · cases hmem
  · revert hinit; decide

/-- Negative witness: a send from one of the host's addresses is never
initializing, with the permission or without it (a renewal goes as any
datagram, RFC 2131 4.4.5). -/
theorem held_source_send_not_initializing (b : Bool) (dst : Address) :
    InitializationSend { dhcpSendFacts b with hostAddresses := [exHost] } exHost dst = false := by
  have hz : exHost.zero = false := by decide
  simp [InitializationSend, hz]

/-- Witnesses for `BootstrapBinding`: a wildcard binding of port 68 alone may
hold the permission; one sharing its port, one bound to one of the host's
addresses, or one naming a remote may not. -/
theorem bootstrap_binding_pos : BootstrapBinding [dhcpWildPort] dhcpWildPort := by
  refine ⟨by decide, Or.inl rfl, rfl, ?_⟩
  intro q hq hne
  simp only [List.mem_singleton] at hq
  exact absurd hq hne

theorem bootstrap_binding_shared_neg :
    ¬ BootstrapBinding [dhcpWildPort, dhcpBoundPort] dhcpWildPort := by
  rintro ⟨-, -, -, h⟩
  exact h dhcpBoundPort (by simp) (by decide) rfl

theorem bootstrap_binding_bound_neg : ¬ BootstrapBinding [dhcpBoundPort] dhcpBoundPort := by
  rintro ⟨-, h | ⟨a, ha, -, hz⟩, -, -⟩
  · cases h
  · simp only [dhcpBoundPort, Option.some.injEq] at ha
    subst ha
    revert hz; decide

theorem bootstrap_binding_remote_neg :
    ¬ BootstrapBinding [⟨none, 68, some (dhcpServer, 67)⟩] ⟨none, 68, some (dhcpServer, 67)⟩ := by
  rintro ⟨-, -, h, -⟩
  cases h

private def dhcpOfferArrival : Arrival :=
  { source := [192, 0, 2, 1], destination := [255, 255, 255, 255],
    specificDestination := none,
    bytes := [0, 67, 0, 68, 0, 11, 0, 0, 97, 98, 99],
    options := [], tos := 0, replyAllowed := false, directedBroadcast := false,
    interfaceAddresses := [], link := .broadcast, sourceDirectedBroadcast := false,
    fromOutside := true, sourceAnycast := false }

private def dhcpOfferDelivered : Delivered :=
  { srcPort := some 67, dstPort := 68, data := [97, 98, 99],
    addrs := .v4 [192, 0, 2, 1] [255, 255, 255, 255] rfl rfl,
    checksummed := false, specificDestination := none }

/-- Positive witness (RFC 2131 4.1, RFC 1122 3.2.1.3): a limited-broadcast DHCP
reply (`192.0.2.1:67 -> 255.255.255.255:68`, `specificDestination = none`) is
delivered to a wildcard receive port on port 68. -/
theorem dhcp_limited_broadcast_recv_pos :
    ArrivalAllowed { ports := [dhcpWildPort], held := [] } {} dhcpOfferArrival
      (.deliver dhcpWildPort dhcpOfferDelivered [] none) := by
  let addrs : IpAddrs := .v4 [192, 0, 2, 1] [255, 255, 255, 255] rfl rfl
  refine ⟨dhcpOfferArrival.ctxAt {} addrs, rfl, ?_, List.mem_singleton_self _,
    ⟨rfl, Or.inl rfl, trivial⟩, rfl, Or.inl rfl⟩
  refine ⟨⟨67, 68, 11, 0⟩, by decide, ⟨by decide, by decide⟩, by decide,
    Or.inr ⟨rfl, Or.inl rfl, Or.inl rfl, by decide, rfl⟩, rfl, rfl, by decide, rfl, rfl,
    Or.inr ⟨rfl, fun _ h => by cases h⟩⟩

/-- Negative witness (RFC 1122 3.2.1.3): the same pre-address limited-broadcast
arrival (`specificDestination = none`) MUST NOT be delivered to a receive port
bound to a specific local address, and if unclaimed MUST NOT send ICMP Port
Unreachable (RFC 1122 3.2.2). -/
theorem dhcp_limited_broadcast_recv_neg :
    (¬ ArrivalAllowed { ports := [dhcpBoundPort], held := [] } {} dhcpOfferArrival
        (.deliver dhcpBoundPort dhcpOfferDelivered [] none)) ∧
    (¬ ArrivalAllowed { ports := [], held := [] } {} dhcpOfferArrival (.unclaimed true)) := by
  constructor
  · rintro ⟨_, _, _, _, ⟨_, haddr, _⟩, _⟩
    rcases haddr with h | h <;> simp [dhcpBoundPort, dhcpOfferDelivered] at h
  · rintro ⟨ctx, hctx, _, hforb⟩
    have hctx' : ctx = dhcpOfferArrival.ctxAt {} (.v4 [192, 0, 2, 1] [255, 255, 255, 255] rfl rfl) := by
      simpa [Arrival.ctx, Arrival.addrs, ipAddrsOf, dhcpOfferArrival] using hctx.symm
    subst hctx'
    exact hforb rfl (Or.inl (by decide))

/-- The unicast DHCPOFFER RFC 2131 4.1 has a server send "to the client's
hardware address and 'yiaddr' address" (192.0.2.77) before the client holds
it: an arrival IP took only for the host's address acquisition. -/
private def acquiredOfferArrival : Arrival :=
  { source := [192, 0, 2, 1], destination := [192, 0, 2, 77],
    specificDestination := some [192, 0, 2, 77],
    bytes := [0, 67, 0, 68, 0, 11, 0, 0, 97, 98, 99],
    options := [], tos := 0, replyAllowed := false, directedBroadcast := false,
    interfaceAddresses := [], link := .unicast, sourceDirectedBroadcast := false,
    fromOutside := true, sourceAnycast := false }

private def acquiredOfferDelivered : Delivered :=
  { srcPort := some 67, dstPort := 68, data := [97, 98, 99],
    addrs := .v4 [192, 0, 2, 1] [192, 0, 2, 77] rfl rfl,
    checksummed := false, specificDestination := some [192, 0, 2, 77] }

/-- Positive witness (RFC 2131 4.1): the acquired unicast offer goes to the
wildcard binding of port 68 that holds the bootstrap permission. -/
theorem acquired_offer_pos :
    AcquiredArrivalAllowed { ports := [dhcpWildPort], bootstrap := [dhcpWildPort] } {}
      acquiredOfferArrival (.deliver dhcpWildPort acquiredOfferDelivered [] none) := by
  refine ⟨⟨acquiredOfferArrival.ctxAt {} (.v4 [192, 0, 2, 1] [192, 0, 2, 77] rfl rfl), rfl, ?_,
    List.mem_singleton_self _, ⟨rfl, Or.inl rfl, trivial⟩, rfl, Or.inl rfl⟩, by simp⟩
  exact ⟨⟨67, 68, 11, 0⟩, by decide, ⟨by decide, by decide⟩, by decide,
    Or.inr ⟨rfl, Or.inl rfl, Or.inl rfl, by decide, rfl⟩, rfl, rfl, by decide, rfl, rfl,
    by simp [SpecificDestinationValid, Arrival.ctxAt, acquiredOfferArrival]⟩

/-- Negative witnesses (RFC 1122 3.2.1.3): the acquired unicast never goes to
a binding without the bootstrap permission, an ordinary wildcard binding of
the same port among them, and never asks for a Port Unreachable. -/
theorem acquired_offer_neg :
    (¬ AcquiredArrivalAllowed { ports := [dhcpWildPort] } {} acquiredOfferArrival
        (.deliver dhcpWildPort acquiredOfferDelivered [] none)) ∧
    (∀ st : State, ¬ AcquiredArrivalAllowed st {} acquiredOfferArrival (.unclaimed true)) := by
  refine ⟨?_, fun st h => h.2 rfl⟩
  rintro ⟨⟨_, _, _, hm, _⟩, _⟩
  cases hm

/-- Positive witness: a lone wildcard binding of port 68 is given the
permission, and a send from port 68 then reads it (`State.Boots`). -/
theorem permit_bootstrap_pos :
    Step (Message := Unit) { ports := [dhcpWildPort] } (.permitBootstrap dhcpWildPort)
      (.bootstrap .permitted) { ports := [dhcpWildPort], bootstrap := [dhcpWildPort] } ∧
    State.Boots { ports := [dhcpWildPort], bootstrap := [dhcpWildPort] } 68 = true :=
  ⟨⟨List.mem_singleton_self _, bootstrap_binding_pos, rfl⟩, by decide⟩

/-- Negative witnesses: a binding that shares its port is not given the
permission; without it a send from that port does not read it; closing the
binding takes it back. -/
theorem permit_bootstrap_neg :
    (∀ st', ¬ Step (Message := Unit) { ports := [dhcpWildPort, dhcpBoundPort] }
        (.permitBootstrap dhcpWildPort) (.bootstrap .permitted) st') ∧
    State.Boots { ports := [dhcpWildPort] } 68 = false ∧
    (∀ st', Step (Message := Unit) { ports := [dhcpWildPort], bootstrap := [dhcpWildPort] }
        (.close dhcpWildPort) .closed st' → State.Boots st' 68 = false) := by
  refine ⟨fun st' h => bootstrap_binding_shared_neg h.2.1, by decide, ?_⟩
  intro st' h
  subst h
  decide

/-- Positive and negative witnesses for `BindRefusal.tableFull`. -/
theorem bind_tableFull_pos :
    BindRefusalAllowed [exHost] [exBufPort]
      { range := Ephemeral.Range.whole, algorithm := .simple } {} ⟨none, 54, none⟩ (some 1)
      .tableFull :=
  ⟨1, rfl, Nat.le_refl 1⟩

theorem bind_tableFull_neg :
    (¬ BindRefusalAllowed [exHost] [exBufPort]
        { range := Ephemeral.Range.whole, algorithm := .simple } {} ⟨none, 54, none⟩ (some 2)
        .tableFull) ∧
    (¬ BindRefusalAllowed [exHost] [exBufPort]
        { range := Ephemeral.Range.whole, algorithm := .simple } {} ⟨none, 54, none⟩ none
        .tableFull) := by
  constructor
  · rintro ⟨k, hk, hle⟩
    cases hk
    exact absurd hle (by decide)
  · rintro ⟨_, hk, _⟩
    cases hk

/-- Positive and negative witnesses for `Result.receiveTooSmall`. -/
theorem receiveTooSmall_pos :
    let h : Held := ⟨exBufPort, mkV4ZeroCksumDelivered 5, [], none⟩
    Step (Message := Unit) { ports := [exBufPort], held := [h] }
      (.receive exBufPort (some 4)) (.receiveTooSmall 5)
      { ports := [exBufPort], held := [h] } := by
  refine ⟨⟨_, List.mem_singleton_self _, rfl, ?_, by decide⟩, rfl⟩
  simp [mkV4ZeroCksumDelivered]

theorem receiveTooSmall_neg :
    let h : Held := ⟨exBufPort, mkV4ZeroCksumDelivered 5, [], none⟩
    (¬ Step (Message := Unit) { ports := [exBufPort], held := [h] }
        (.receive exBufPort (some 5)) (.receiveTooSmall 5)
        { ports := [exBufPort], held := [h] }) ∧
    (¬ Step (Message := Unit) { ports := [exBufPort], held := [h] }
        (.receive exBufPort none) (.receiveTooSmall 5)
        { ports := [exBufPort], held := [h] }) := by
  constructor
  · rintro ⟨⟨x, hx, -, hneed, hlt⟩, -⟩
    simp only [List.mem_singleton] at hx
    subst hx
    simp [mkV4ZeroCksumDelivered] at hneed
    omega
  · intro hs; cases hs

/-- Positive and negative witnesses for `SendRefusal.bufferFull` (RFC 8085 5)
and `SendRefusal.optionsUnsupported`. -/
theorem send_bufferFull_and_options_witnesses :
    let req0 : SendRequest :=
      { srcPort := 1234, source := some exHost, destination := dhcpServer, dstPort := 53,
        data := [1, 2, 3], options := [] }
    let reqOpt : SendRequest := { req0 with options := [148, 4, 0, 0] }
    let fBusy : SendFacts :=
      { hostAddresses := [exHost], ownsSourcePort := true, chosenSource := some exHost,
        mmsS := 1480, sendBuffer := some 8192, sendQueueBusy := true, maxOptions := some 0 }
    let fFree : SendFacts := { fBusy with sendQueueBusy := false }
    let fFull : SendFacts := { fFree with maxOptions := none }
    RefusalAllowed fBusy req0 .bufferFull ∧
    ¬ RefusalAllowed fFree req0 .bufferFull ∧
    RefusalAllowed fFree reqOpt .optionsUnsupported ∧
    ¬ RefusalAllowed fFree req0 .optionsUnsupported ∧
    ¬ RefusalAllowed fFull reqOpt .optionsUnsupported := by
  refine ⟨Or.inl rfl, ?_, ⟨0, rfl, by decide⟩, ?_, ?_⟩
  · rintro (hb | ⟨cap, hcap, hlt⟩)
    · cases hb
    · cases hcap; exact absurd hlt (by decide)
  · rintro ⟨m, hm, hlt⟩
    cases hm; exact absurd hlt (by decide)
  · rintro ⟨_, hm, _⟩
    cases hm

#print axioms dhcp_pre_address_send_pos
#print axioms dhcp_pre_address_send_neg
#print axioms bootstrap_unicast_send_neg
#print axioms held_source_send_not_initializing
#print axioms bootstrap_binding_pos
#print axioms bootstrap_binding_shared_neg
#print axioms bootstrap_binding_bound_neg
#print axioms bootstrap_binding_remote_neg
#print axioms acquired_offer_pos
#print axioms acquired_offer_neg
#print axioms permit_bootstrap_pos
#print axioms permit_bootstrap_neg
#print axioms dhcp_limited_broadcast_recv_pos
#print axioms dhcp_limited_broadcast_recv_neg
#print axioms bind_tableFull_pos
#print axioms bind_tableFull_neg
#print axioms receiveTooSmall_pos
#print axioms receiveTooSmall_neg
#print axioms send_bufferFull_and_options_witnesses

end Udp.Host

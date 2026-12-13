import Std

/-! Values exchanged between adjacent layers. These records carry data and
metadata; address validation, codecs, routing and admission remain in the
protocol specifications. Parameters retain each codec's existing byte and
address representation without a second serialization.

## What does not cross between IP and the link

* Collection of Neighbor and Destination Cache entries. The link collects its
  own: "To limit the storage needed for the Destination and Neighbor Caches, a
  node may need to garbage-collect old entries" (RFC 4861 5.3).
* Link-specific failure information. It comes to the link from the medium, not
  from IP: "In some cases, link-specific information may indicate that a path to
  a neighbor has failed (e.g., the resetting of a virtual circuit). In such
  cases, link-specific information may be used to purge Neighbor Cache entries
  before the Neighbor Unreachability Detection would do so" (RFC 4861 7.3.3).
  What crosses up is a failed transmission (`LinkFailure`).
* Reinitialization of the interface and a change of its link-layer address.
  They are the interface's own events: "The interface is reinitialized after a
  temporary interface failure or after being temporarily disabled by system
  management" (RFC 4861 6.3.7); "a node may be able to determine that its
  link-layer address has changed (e.g., hot-swap of an interface card)" (RFC
  4861 7.2.6).
* For IPv6, the Prefix List, the Default Router List and next-hop choice. They
  stay in the link with Neighbor Discovery; only the link MTU, CurHopLimit and
  the default router the link selects from its Default Router List cross up
  (`LinkParameters`).
* A missing translation, a datagram larger than the link MTU, no route and an
  invalid source are not reported up. "The link layer MUST NOT report a
  Destination Unreachable error to IP solely because there is no ARP cache
  entry for a destination" (RFC 1122 2.4); IP never hands the link a datagram
  larger than the link MTU (`rfc/ip`'s `HandsLink4`, `HandsLink6`). -/

namespace StackBoundary

/-- How a received frame was addressed: "The classification of the packet's
destination physical address as a Link Layer unicast, broadcast, or
multicast" (RFC 1812 section 3.2). The link's own codec classifies it. -/
inductive LinkCast where
  | unicast
  | multicast
  | broadcast
  deriving DecidableEq, Repr

/-- A transmission failed through this particular resolved hop. The route
cache may have changed since the packet was queued. -/
structure LinkFailure where
  ipv6 : Bool
  source : List UInt8
  destination : List UInt8
  tos : Nat
  nextHop : List UInt8
  deriving DecidableEq, Repr

/-- A packet or failure handed up by the link. The link metadata comes from the link header,
including for malformed IP bytes. IPv4 keeps the full classification, since
a router must tell link multicast from link broadcast and unicast (RFC 1812
section 4.3.2.7) and a host link broadcast from both (RFC 1122 sections
3.2.2 and 3.3.6). IPv6 treats link multicast and link broadcast alike (RFC
4443 section 2.4 (e.4) and (e.5)), so one group flag suffices. -/
inductive IpInput (Bytes : Type) where
  | ipv4 (bytes : Bytes) (link : LinkCast)
  | ipv6 (bytes : Bytes) (multicast : Bool)
  | failure (report : LinkFailure)

/-- A complete encoded IP datagram, the next hop selected by IP, and the
datagram's type of service. RFC 1122 2.4: "The packet send interface between
the IP and link layers MUST include the 5-bit TOS field (see Section
3.2.1.6)." `tos` is the whole Type of Service octet of the IPv4 header, which
holds that field in its low-order 5 bits; RFC 1122 3.2.1.6 adds that the use
of precedence "will most likely require that its value be passed between
protocol layers in just the same way as the TOS field is passed". For IPv6 the
same field carries the header's Traffic Class (RFC 8200 7). -/
structure Frame where
  nextHop : List UInt8
  bytes : List UInt8
  tos : Nat
  deriving DecidableEq, Repr

/-- IPv4 resolution request. Destination is the selected on-link hop,
whereas the original remote destination remains in the packet bytes. -/
structure Packet4 where
  source : List UInt8
  destination : List UInt8
  bytes : List UInt8
  deriving DecidableEq, Repr

/-- IPv6 link request, with locally defined data or control content. -/
structure Packet6 (Address Content : Type) where
  source : Address
  destination : Address
  content : Content
  /-- A hop selected by the upper layer; link-owned sends can select their own. -/
  nextHop : Option Address := none
  deriving DecidableEq, Repr

/-- Reachability advice for a neighbor, from above the link: the confirmation
that "packets sent recently to the neighbor were received by its IP layer"
(RFC 4861 7.3.1), gathered from "hints from upper-layer protocols that
indicate a connection is making "forward progress"". `neighbor` is the
next-hop address the advice is about. -/
structure Confirm where
  neighbor : List UInt8
  deriving DecidableEq, Repr

/-- An IPv6 address IP gives the link to put on the interface, or takes
back. IP holds the host's address list and passes each change down. A new
unicast address is tested before it is assigned: "Duplicate Address Detection
MUST be performed on all unicast addresses prior to assigning them to an
interface, regardless of whether they are obtained through stateless
autoconfiguration, DHCPv6, or manual configuration" (RFC 4862 5.4). `anycast`
says the address is an anycast address, which the link cannot tell from the
address itself: "Duplicate Address Detection MUST NOT be performed on anycast
addresses (note that anycast addresses cannot syntactically be distinguished
from unicast addresses)" (RFC 4862 5.4). `preferredLifetime` and `validLifetime` are the
address's lifetimes in seconds, `none` for infinity: "A preferred address
becomes deprecated when its preferred lifetime expires" (RFC 4862 5.5.4), and
"A valid address becomes invalid when its valid lifetime expires" (RFC 4862 2).
No prefix length crosses: "an IPv6 address isn't automatically associated with
an IPv6 on-link prefix" (RFC 5942 Abstract), and "The on-link determination is
separate from the address assignment" (RFC 5942 1). -/
inductive AddressRequest where
  | install (address : List UInt8) (anycast : Bool)
      (preferredLifetime validLifetime : Option Nat)
  | withdraw (address : List UInt8)
  deriving DecidableEq, Repr

/-- An IPv4 address IP gives the link to answer for, or takes back. "A
multihomed host has multiple IP addresses, which we may think of as "logical
interfaces"" (RFC 1122 3.3.4.1). ARP answers for each: "?Am I the target
protocol address?", and a request the link makes carries "ar$spa with the
protocol address of itself" (RFC 826). -/
inductive Address4Request where
  | install (address : List UInt8)
  | withdraw (address : List UInt8)
  deriving DecidableEq, Repr

/-- What the link reports about an address IP installed. RFC 4862 5.4: "An
address on which the Duplicate Address Detection procedure is applied is said
to be tentative until the procedure has completed successfully. A tentative
address is not considered "assigned to an interface" in the traditional
sense."
* `assigned`: "Once an address is determined to be unique, it may be assigned
  to an interface" (RFC 4862 5.4).
* `duplicate`: "A tentative address that is determined to be a duplicate as
  described above MUST NOT be assigned to an interface" (RFC 4862 5.4.5).
  `ipv6Disabled`: the link disabled IP operation on the interface for it: "If
  the address is a link-local address formed from an interface identifier
  based on the hardware address, which is supposed to be uniquely assigned
  (e.g., EUI-64 for an Ethernet interface), IP operation on the interface
  SHOULD be disabled" (RFC 4862 5.4.5).
* `deprecated`: "A preferred address becomes deprecated when its preferred
  lifetime expires. A deprecated address SHOULD continue to be used as a
  source address in existing communications, but SHOULD NOT be used to
  initiate new communications if an alternate (non-deprecated) address of
  sufficient scope can easily be used instead" (RFC 4862 5.5.4).
* `preferred`: a deprecated address is preferred again, its preferred lifetime
  renewed (RFC 4862 5.5.3 e)): "preferred address - an address assigned to an
  interface whose use by upper-layer protocols is unrestricted" (RFC 4862 2).
* `invalid`: "A valid address becomes invalid when its valid lifetime
  expires", and an invalid address is "an address that is not assigned to any
  interface" (RFC 4862 2). -/
inductive AddressReport where
  | assigned (address : List UInt8)
  | duplicate (address : List UInt8) (ipv6Disabled : Bool)
  | deprecated (address : List UInt8)
  | preferred (address : List UInt8)
  | invalid (address : List UInt8)
  deriving DecidableEq, Repr

/-- A packet the link could not send because address resolution for its next
hop failed, handed back to IP with that hop. RFC 4861 7.2.2: "If no Neighbor
Advertisement is received after MAX_MULTICAST_SOLICIT solicitations, address
resolution has failed. The sender MUST return ICMP destination unreachable
indications with code 3 (Address Unreachable) for each packet queued awaiting
address resolution." Returning the indication needs the packet: on the
originating node "an implementation is not required to actually create and
send an ICMP error packet to the source, as long as the upper-layer sender is
notified through an appropriate mechanism" (RFC 4861 2.1). -/
structure AddressUnreachable where
  nextHop : List UInt8
  packet : List UInt8
  deriving DecidableEq, Repr

/-- IP's advice to the link that delivery to a neighbor is failing. RFC 1122
2.3.2.1 lists it among the ways to flush an out-of-date ARP entry: "(4)
Higher-layer Advice -- Provide a call from the Internet layer to the link
layer to indicate a delivery problem. The effect of this call would be to
invalidate the corresponding cache entry." -/
structure DeliveryProblem where
  neighbor : List UInt8
  deriving DecidableEq, Repr

/-- The link's current IPv6 link MTU and CurHopLimit, and the default router
it selects, handed up whenever any changes. RFC 4861 6.3.2 defines the first
two as host variables: "LinkMTU The MTU of the link." and "CurHopLimit The
default hop limit to be used when sending IP packets." The link keeps them
from Router Advertisements (RFC 4861 6.3.4): "If the received Cur Hop Limit
value is non-zero, the host SHOULD set its CurHopLimit variable to the
received value", and "If the MTU option is present, hosts SHOULD copy the
option's value into LinkMTU so long as the value is greater than or equal to
the minimum link MTU [IPv6] and does not exceed the maximum LinkMTU value
specified in the link-type-specific document (e.g., [IPv6-ETHER])" (RFC 4861
6.3.4). `router` is the router the link selects from its Default Router List
for a destination off the link, `none` while the list is empty: "Next-hop
determination for a given unicast destination operates as follows. ... If
the destination is determined to be off-link, the next-hop address will be
selected from the Default Router List" (RFC 4861 5.2), by the policy of RFC
4861 6.3.6. -/
structure LinkParameters where
  linkMtu : Nat
  curHopLimit : Nat
  router : Option (List UInt8)
  deriving DecidableEq, Repr

/-- A multicast group IP asks the link to deliver, or to stop delivering: RFC
1112 7.3's "JoinLocalGroup ( group-address )" and "LeaveLocalGroup (
group-address )". "The JoinLocalGroup operation requests the local network
module to accept and deliver up subsequently arriving packets destined to the
given IP host group address. The LeaveLocalGroup operation requests the local
network module to stop delivering up packets destined to the given IP host
group address." For IPv6 the link joins Neighbor Discovery's own groups itself:
"the node MUST join the all-nodes multicast address on that interface, as well
as the solicited-node multicast address corresponding to each of the IP
addresses assigned to the interface" (RFC 4861 7.2.1). -/
inductive Membership where
  | join (group : List UInt8)
  | leave (group : List UInt8)
  deriving DecidableEq, Repr

/-- IP's delivery, including the unchanged context for an error or release
callback. Header options and the specific destination cross this seam. -/
structure IpDelivery where
  ipv6 : Bool
  source : List UInt8
  destination : List UInt8
  protocol : Nat
  header : List UInt8
  specDest : Option (List UInt8)
  payload : List UInt8
  invoking : List UInt8
  reportable : Bool
  deriving DecidableEq

/-- ICMP's received envelope; checksum and ND validation remain with their
protocols. Headers, fragmentation history and the specific destination are
retained for those decisions. -/
structure Control where
  ipv6 : Bool
  source : List UInt8
  destination : List UInt8
  hopLimit : Nat
  fragmentHeader : Bool
  header : List UInt8
  specDest : Option (List UInt8)
  bytes : List UInt8

/-- An error handed to the quoted packet's transport, including the entire
quote. The protocol owns the semantic ICMP message type. -/
structure TransportError (Message : Type) where
  control : Control
  protocol : Nat
  originalHeader : List UInt8
  quoted : List UInt8
  message : Message

/-- The IPv4 Don't Fragment policy requested by a transport. -/
inductive DfMode where
  | Dont
  | Want
  | Do
  deriving DecidableEq, Repr

namespace DfMode

/-- The mapping for transport APIs that take an explicit DF flag. -/
def ofBool (df : Bool) : DfMode :=
  if df then .Do else .Dont

/-- The requested DF bit before applying an IPv4 path lock. -/
def requestsDf : DfMode → Bool
  | .Dont => false
  | .Want | .Do => true

end DfMode

/-- A transport's SEND request; IP owns source validation, fragmentation,
path limits and refusal. -/
structure IpSend where
  ipv6 : Bool
  source : List UInt8
  destination : List UInt8
  protocol : Nat
  tos : Nat
  hopLimit : Option Nat
  dfMode : DfMode
  options : List UInt8
  payload : List UInt8
  /-- Receiver assurance under RFC 1191 section 3 or RFC 8200 section 5;
  absent assurance leaves IP's conservative limit in force. -/
  receiverLimit : Option Nat := none
  /-- Unspecified sources are restricted to address initialization,
  including Neighbor Discovery's Duplicate Address Detection. -/
  initializing : Bool := false

/-- Whether the transport requested a nonfragmenting send before IP applies an
IPv4 path lock. -/
def IpSend.dontFragment (req : IpSend) : Bool := req.dfMode.requestsDf

/-- The datagram-facing IP metadata, independent of UDP validation. -/
structure Datagram (Address Octet : Type) (Specific : Type := Address) where
  source : Address
  destination : Address
  specificDestination : Specific
  bytes : List Octet
  options : List Octet
  tos : Octet
  replyAllowed : Bool
  directedBroadcast : Bool
  deriving DecidableEq

/-- What IP knows of a datagram it hands up beyond its header, from the
host's address masks and the interface it arrived on (RFC 1122 3.2.1.3).
* `interfaceAddresses`: each "IP address assigned to the physical interface
  on which the datagram arrived" (RFC 1122 3.2.1.3).
* `link`: how the link frame carrying it was addressed (RFC 1122 2.4, 3.2.2
  "a datagram sent as a link-layer broadcast"; RFC 4443 2.4 (e.4), (e.5)).
* `sourceDirectedBroadcast`: the IPv4 source is a directed broadcast address,
  forms (d), (e) and (f) of RFC 1122 3.2.1.3: "It MUST NOT be used as a
  source address."
* `fromOutside`: it arrived on a network interface, not from inside the
  host (RFC 1122 3.2.1.3 (g); RFC 4291 2.5.3).
* `sourceAnycast`: the IPv6 source is "an address known by the ICMP message
  originator to be an IPv6 anycast address" (RFC 4443 2.4 (e.6)). -/
structure AddressFacts (Address : Type) where
  interfaceAddresses : List Address
  link : LinkCast
  sourceDirectedBroadcast : Bool
  fromOutside : Bool
  sourceAnycast : Bool
  deriving DecidableEq

/-- A datagram IP hands a transport: the RECV parameters (`Datagram`) and
what IP knows of its addresses (`AddressFacts`). IP's receive rules give it
and a transport's rules take it, so both are stated over this one record. -/
structure Received (Address Octet : Type) (Specific : Type := Address)
    extends Datagram Address Octet Specific, AddressFacts Address

/-- The decoded segment-facing metadata. The segment's codec owns its
validity; the transport owns its connection and batch handling. -/
structure Arrival (Segment : Type) where
  segment : Segment
  broadcastDestination : Bool := false
  sourceValid : Bool := true
  more : Bool := false
  ce : Bool := false
  returnRoute : Option (List Nat) := none
  /-- The source address identifies no remote endpoint. -/
  sourceUnspecified : Bool := false
  deriving DecidableEq

/-- An addressed, decoded transport input. Socket selection belongs to
the transport; the lower layer supplies the actual IP addresses and the IP
options it received: "The parameter opt contains all the IP options
received in the datagram; these MUST also be passed to the transport
layer" (RFC 1122 3.4). -/
structure Incoming (Address Arrival Options : Type) where
  source : Address
  destination : Address
  arrival : Arrival
  options : Options

/-- The host's current unicast addresses and the IP services that answer
for them (source selection, size limits). The host and IP composition owns
this view. An address configuration protocol changes it: DHCP acquiring an
address, or giving one up when its lease expires (RFC 2131 4.4.5). Each
transport above IP receives every change as one trusted configuration step,
ordered before any later send at that time, and stops using an address the
new view no longer lists. -/
structure HostView (Address Services : Type) where
  addresses : List Address
  services : Services

/-- A call of the IP/transport interface that asks or advises IP: RFC 1122
3.4's "GET_SRCADDR(remote, TOS)  -> local", "GET_MAXSIZES(local, remote,
TOS) -> MMS_R, MMS_S" and "ADVISE_DELIVPROB(sense, local, remote, TOS)",
where "the parameter sense is a 1-bit flag indicating whether positive or
negative advice is being given". A UDP application has the same calls: "The
application interface to UDP MUST provide the full services of the
IP/transport interface described in Section 3.4 of this document" (RFC 1122
4.1.4). Positive advice from a transport is the upper-layer hint RFC 4861
7.3.1 asks for: "In TCP, for example, receipt of a (new) acknowledgment
indicates that previously sent data reached the peer." -/
inductive Query (Address : Type) where
  | srcAddr (remote : Address) (tos : UInt8)
  | maxSizes (localAddress remote : Address) (tos : UInt8)
  | advise (positive : Bool) (localAddress remote : Address) (tos : UInt8)

/-- The answer to a `Query`: GET_SRCADDR's local address (none when there is
none), GET_MAXSIZES's MMS_R and MMS_S, and the advice as it is passed on. -/
inductive Reply (Address : Type) where
  | srcAddr (localAddress : Option Address)
  | maxSizes (receive send : Nat)
  | advise (positive : Bool) (localAddress remote : Address) (tos : UInt8)

/-- Why IP refused a SEND: the request breaks one of IP's send rules
(`arguments`), its destination has no first hop (`noRoute`), the datagram
is larger than IP may send whole and IP may not fragment it (`tooLarge`), or
the host could not hand the datagram to the link (`localNetwork`, the "local
network error" of RFC 791 3.3). RFC 791 3.3: "result = response OK = datagram
sent ok Error = error in arguments or local network error". RFC 1122 3.4:
"SEND(src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt => result ) where
the parameters are defined in RFC-791." -/
inductive SendRefusal where
  | arguments
  | noRoute
  | tooLarge
  | localNetwork
  /-- IPv6 neighbour resolution exhausted its solicitations for this
  waiting datagram. The originating transport receives ICMPv6
  Destination Unreachable, code 3 (RFC 4861 7.2.2, RFC 4443 3.1). -/
  | addressUnreachable6
  deriving DecidableEq, Repr

/-- The result of a SEND, handed back to the transport that made it, one for
each SEND and in the order of the SENDs: RFC 1122 3.4's "SEND(src, dst, prot,
TOS, TTL, BufPTR, len, Id, DF, opt => result )". -/
inductive SendResult where
  | sent
  | refused (reason : SendRefusal)
  deriving DecidableEq, Repr

/-- A transport hands IP back a datagram IP gave it, for IP to answer with
an ICMP Port Unreachable: "If a datagram arrives addressed to a UDP port for
which there is no pending LISTEN call, UDP SHOULD send an ICMP Port
Unreachable message" (RFC 1122 4.1.3.1). IP builds the message. -/
structure PortUnreachable (Datagram : Type) where
  datagram : Datagram

/-- What IP passes up toward its transports, by protocol number: a received
datagram for the transport `protocol` names (`transport`), an ICMP error for
the transport of the protocol named in the quoted original header (`error`),
or nothing. RFC 1122 3.2.2: "the IP protocol number MUST be extracted from the
original header and used to select the appropriate transport protocol entity
to handle the error." The demux routes on `protocol`. -/
inductive Upward (Datagram Error : Type) where
  | transport (protocol : Nat) (d : Datagram)
  | error (protocol : Nat) (e : Error)
  | none

end StackBoundary

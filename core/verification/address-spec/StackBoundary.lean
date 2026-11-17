import Std

/-! Values exchanged between adjacent layers. These records carry data and
metadata; address validation, codecs, routing and admission remain in the
protocol specifications. Parameters retain each codec's existing byte and
address representation without a second serialization. -/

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

/-- A complete encoded IP datagram and the next hop selected by IP. -/
structure Frame where
  nextHop : List UInt8
  bytes : List UInt8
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

/-- A transport's SEND request; IP owns source validation, fragmentation,
path limits and refusal. -/
structure IpSend where
  ipv6 : Bool
  source : List UInt8
  destination : List UInt8
  protocol : Nat
  tos : Nat
  hopLimit : Option Nat
  dontFragment : Bool
  options : List UInt8
  payload : List UInt8
  /-- Receiver assurance under RFC 1191 section 3 or RFC 8200 section 5;
  absent assurance leaves IP's conservative limit in force. -/
  receiverLimit : Option Nat := none
  /-- Unspecified sources are restricted to address initialization,
  including Neighbor Discovery's Duplicate Address Detection. -/
  initializing : Bool := false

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

/-- The decoded segment-facing metadata. The segment's codec owns its
validity; the transport owns its connection and batch handling. -/
structure Arrival (Segment : Type) where
  segment : Segment
  broadcastDestination : Bool := false
  sourceValid : Bool := true
  more : Bool := false
  ce : Bool := false
  returnRoute : Option (List Nat) := none
  deriving DecidableEq

/-- An addressed, decoded transport input. Socket selection belongs to
the transport; the lower layer supplies the actual IP addresses. -/
structure Incoming (Address Arrival : Type) where
  source : Address
  destination : Address
  arrival : Arrival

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

end StackBoundary

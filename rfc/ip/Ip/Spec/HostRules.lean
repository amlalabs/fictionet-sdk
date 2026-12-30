import Ip.Spec.ProtoSpec
import Ip.Spec.IcmpErrorKinds

section

/-!
# IPv4 and IPv6 host rules

The rules of the RFCs for an IPv4 host and an IPv6 node, stated on the octets
a host receives and sends: what a host accepts (RFC 791 3.1, 3.2; RFC 1122
3.2.1, 3.2.2, 3.3.6; RFC 8200 3, 4, 4.5, 5; RFC 4291 2.5, 2.7, 2.8), how it
reassembles (RFC 791 3.2; RFC 815; RFC 8200 4.5; RFC 5722; RFC 3168 5.3), when
it may report an error and with what message (RFC 792; RFC 1122 3.2.2; RFC
4443 2.2, 2.4, 3), what it may send (RFC 1122 3.2.1.3, 3.2.1.8, 3.3.1; RFC 2675;
RFC 6980 5), its security associations (RFC 4301; RFC 4302; RFC 4303; RFC
6040) and Path MTU Discovery (RFC 1191 3; RFC 8201 1, 3, 4).

`IpProtoSpec` states the same rules on decoded headers. The theorems in the
section "Host contracts of the protocol spec" show that the octet rules here
and its host contracts agree (`addressed4_iff`, `addressed6_iff`,
`routeOpen4_iff`, `hostDelivery4_accept`, `hostDelivery4_discard`,
`hostDelivery6`, `wellFormed4_iff`).

`IpHostPaths` states the host's routing, Path MTU and SEND rules on top of these.
-/

namespace FictionetSpec.Ip.Host

open FictionetSpec.Ip (byteAt be16 be32 slice natBytes overwrite ChecksumVerifies toWire v4Ihl v4TotalLength v4Identification v4DF v4MF v4FragmentOffset v4Ttl v4Protocol v6PayloadLength Icmp4Message Icmp6Message withChecksum)

/- RFC text (verbatim):
RFC 1812 3.2:
  (4) The classification of the packet's destination physical address
       as a Link Layer unicast, broadcast, or multicast [4.3.2],
       [5.3.4].
-/
/-- How an IPv4 datagram's frame was addressed at the link layer: unicast,
multicast or broadcast (RFC 1812 3.2), from the shared boundary. -/
abbrev LinkCast := StackBoundary.LinkCast

/- RFC text (verbatim):
RFC 792 Message Formats:
  ICMP messages are sent using the basic IP header.  The first octet of
  the data portion of the datagram is a ICMP type field; the value of
  this field determines the format of the remaining data.  Any field
  labeled "unused" is reserved for later extensions and must be zero
  when sent, but receivers should not use these fields (except to
  include them in the checksum).  Unless otherwise noted under the
  individual format descriptions, the values of the internet header
  fields are as follows:
-/
/-- The semantic result of the protocol decoder at the existing octet receive
boundary. Validation remains `ValidIcmp`; this total interpretation cannot be
configured to refuse all messages. Code and unused fields are carried or ignored
as the protocol message types specify. -/
def icmp4Message (b : List UInt8) : Icmp4Message :=
  let c := BitVec.ofNat 8 (byteAt b 1)
  let id := BitVec.ofNat 16 (be16 b 4)
  let sq := BitVec.ofNat 16 (be16 b 6)
  match byteAt b 0 with
  | 0 => .echoReply c id sq (b.drop 8)
  | 3 => .destinationUnreachable c
      (if byteAt b 1 = 4 then some (BitVec.ofNat 16 (be16 b 6)) else none) (b.drop 8)
  | 4 => .sourceQuench c (b.drop 8)
  | 5 => .redirect c (BitVec.ofNat 32 (be32 b 4)) (b.drop 8)
  | 8 => .echo c id sq (b.drop 8)
  | 11 => .timeExceeded c (b.drop 8)
  | 12 => .parameterProblem c (BitVec.ofNat 8 (byteAt b 4)) (b.drop 8)
  | 13 => .timestamp c id sq (BitVec.ofNat 32 (be32 b 8))
      (BitVec.ofNat 32 (be32 b 12)) (BitVec.ofNat 32 (be32 b 16))
  | 14 => .timestampReply c id sq (BitVec.ofNat 32 (be32 b 8))
      (BitVec.ofNat 32 (be32 b 12)) (BitVec.ofNat 32 (be32 b 16))
  | 15 => .informationRequest c id sq
  | 16 => .informationReply c id sq
  | k => .unknown (BitVec.ofNat 8 k) c (b.drop 4)

/- RFC text (verbatim):
RFC 4443 2.1:
  ICMPv6 messages are grouped into two classes: error messages and
  informational messages.  Error messages are identified as such by a
  zero in the high-order bit of their message Type field values.  Thus,
  error messages have message types from 0 to 127; informational
  messages have message types from 128 to 255.
-/
def icmp6Message (b : List UInt8) : Icmp6Message :=
  let c := BitVec.ofNat 8 (byteAt b 1)
  let id := BitVec.ofNat 16 (be16 b 4)
  let sq := BitVec.ofNat 16 (be16 b 6)
  match byteAt b 0 with
  | 1 => .destinationUnreachable c (b.drop 8)
  | 2 => .packetTooBig (BitVec.ofNat 32 (be32 b 4)) (b.drop 8)
  | 3 => .timeExceeded c (b.drop 8)
  | 4 => .parameterProblem c (BitVec.ofNat 32 (be32 b 4)) (b.drop 8)
  | 128 => .echoRequest c id sq (b.drop 8)
  | 129 => .echoReply c id sq (b.drop 8)
  | k => if k < 128 then .otherError (BitVec.ofNat 8 k) c (b.drop 4)
      else .otherInformational (BitVec.ofNat 8 k) c (b.drop 4)

/- RFC text (verbatim):
RFC 1191 5:
  The strategy we recommend, then, is to use as the next PMTU estimate
  the greatest plateau value that is less than the returned Total
  Length field (corrected, if necessary, according to the Note above).

RFC 1191 5:
  Note: routers based on implementations derived from 4.2BSD
  Unix send an incorrect value for the Total Length of the
  original IP datagram.  The value sent by these routers is the
  sum of the original Total Length and the original Header
  Length (expressed in octets).  Since it is impossible for the
  host receiving such a Datagram Too Big message to know if it
  sent by one of these routers, the host must be conservative
  and assume that it is.  If the Total Length field returned is
  not less than the current PMTU estimate, it must be reduced by
  4 times the value of the returned Header Length field.

RFC 1191 5:
  Any search strategy must have some "memory" of previous estimates in
  order to chose the next one.  One approach is to use the
  currently-cached estimate of the Path MTU, but in fact there is
  better information available in the Datagram Too Big message itself.
  All ICMP Destination Unreachable messages, including this one,
  contain the IP header of the original datagram, which contains the
  Total Length of the datagram that was too big to be forwarded without
  fragmentation.  Since this Total Length may be less than the current
  PMTU estimate, but is nonetheless larger than the actual PMTU, it may
  be a good input to the method for choosing the next PMTU estimate.
-/
/-- RFC 1191 5 and Table 7-1: the recommended old-router search. The BSD
correction subtracts the returned header length when Total Length is not below
the current estimate; the next estimate is the greatest smaller plateau.
These are protocol constants, not a list of permitted network interfaces. -/
def legacyMtu (current total headerOctets : Nat) : Nat :=
  let corrected := if current ≤ total then total - headerOctets else total
  ([65535, 32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296, 68].find?
    (fun n => n < min current corrected)).getD 68

/-! ## The host's parameters (RFC 1122, RFC 8200, RFC 4291, RFC 4443, RFC 1191, RFC 8201) -/

/- RFC text (verbatim):
RFC 1122 3.3.1.3:
  Each route cache entry needs to include the following
  fields:

  (1)  Local IP address (for a multihomed host)

  (2)  Destination IP address

  (3)  Type(s)-of-Service

  (4)  Next-hop gateway IP address

  Field (2) MAY be the full IP address of the destination
  host, or only the destination network number.  Field (3),
  the TOS, SHOULD be included.

RFC 1191 6.2:
  In general, the IP layer should associate each PMTU value that it has
  learned with a specific path.  A path is identified by a source
  address, a destination address and an IP type-of-service.

RFC 8201 5.2:
  Rather, a node must associate a PMTU value with some local
  representation of a path.  It is left to the implementation to select
  the local representation of a path.
-/
/-- A path as RFC 1191 6.2 identifies one (source address, destination address
and type of service), which is also the key of a route cache entry (RFC 1122
3.3.1.3 fields (1) to (3)). Field (2) is the full destination address: RFC 1122
3.3.1.3 allows it, and RFC 1122 3.3.1.2 has Redirects update "the cache entry
for the destination host (only)". For IPv6, RFC 8201 5.2 leaves "the local
representation of a path" to the implementation; `tos` is then the Traffic
Class. -/
structure PathKey where
  ipv6 : Bool
  source : List UInt8
  destination : List UInt8
  tos : Nat
  deriving DecidableEq

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  For most purposes, a datagram addressed to a broadcast or
  multicast destination is processed as if it had been
  addressed to one of the host's IP addresses; we use the term
  "specific-destination address" for the equivalent local IP
  address of the host.  The specific-destination address is
  defined to be the destination address in the IP header
  unless the header contains a broadcast or multicast address,
  in which case the specific-destination is an IP address
  assigned to the physical interface on which the datagram
  arrived.

RFC 8200 4.5:
  o  If the first fragment does not include all headers through an
     Upper-Layer header, then that fragment should be discarded and
     an ICMP Parameter Problem, Code 3, message should be sent to
     the source of the fragment, with the Pointer field set to zero.
  o  If any of the fragments being reassembled overlap with any
     other fragments being reassembled for the same packet,
     reassembly of that packet must be abandoned and all the
     fragments that have been received for that packet must be
     discarded, and no ICMP error messages should be sent.

RFC 1122 3.3.1.2:
  When there is no route cache entry for the destination host
  address (and the destination is not on the connected
  network), the IP layer MUST pick a gateway from its list of
  "default" gateways.  The IP layer MUST support multiple
  default gateways.

RFC 1122 3.3.1.6:
  (2)  Address mask(s).

  (3)  A list of default gateways, with a preference level.

RFC 1122 3.3.1.1:
  The host IP layer MUST operate correctly in a minimal
  network environment, and in particular, when there are no
  gateways.  For example, if the IP layer of a host insists on
  finding at least one gateway to initialize, the host will be
  unable to operate on a single isolated broadcast net.

RFC 8201 5.2:
  Rather, a node must associate a PMTU value with some local
  representation of a path.  It is left to the implementation to select
  the local representation of a path.

RFC 8201 5.2:
  Minimally, an implementation could maintain a single PMTU value to be
  used for all packets originated from the node.  This PMTU value would
  be the minimum PMTU learned across the set of all paths in use by the
  node.
-/
/-- The host's addresses, protocols and the parameters the RFCs name. Address
sets are `Bool` functions so that rules can branch on them. -/
structure HostConfig where
  /-- RFC 1122 3.2.1.3: the host's own IPv4 addresses. One interface (one
  `mtu4`, one `mtu6`), so each of them is "an IP address assigned to the
  physical interface on which the datagram arrived". -/
  local4 : List UInt8 → Bool
  /-- RFC 1122 3.2.1.3: the broadcast addresses valid for the connected
  networks (directed and subnet broadcasts), including the forms with 0 in
  place of -1 that RFC 1122 3.3.6 says a host SHOULD accept. -/
  broadcast4 : List UInt8 → Bool
  /-- RFC 1122 3.2.1.3 (3): IPv4 multicast groups joined on the interface. -/
  groups4 : List UInt8 → Bool
  /-- The host's own IPv6 unicast addresses. -/
  own6 : List UInt8 → Bool
  /-- Addresses known to be anycast, including this node's own anycast
  addresses (RFC 4443 2.2, 2.4(e.6), 4.2). -/
  anycast6 : List UInt8 → Bool
  /-- IPv6 multicast groups joined. -/
  groups6 : List UInt8 → Bool
  /-- Transport protocols present above IPv4, besides ICMP (1). -/
  upper4 : Nat → Bool
  /-- Upper-layer protocols present above IPv6, besides ICMPv6 (58). -/
  upper6 : Nat → Bool
  /-- Octets of an upper-layer header that a first fragment must hold
  (RFC 8200 4.5, "all headers through an Upper-Layer header"). -/
  upperHeader : Nat → Nat
  /-- IPv6 option types recognised besides Pad1 and PadN (RFC 8200 4.2). -/
  knownOption6 : Nat → Bool
  /-- RFC 1122 3.2.1.3 and 3.3.1.1: the configured address masks of a local
  IPv4 address, one for each of its address entries; an address held with
  two masks has both. Masks need not have contiguous one bits. -/
  masks4 : List UInt8 → List (BitVec 32)
  /-- RFC 1122 3.2.2.2 and 3.3.1.1: whether an IPv4 address is on a connected
  network of the host, by the mask of any of its address entries. An address
  held with two masks is on two networks. -/
  onNet4 : List UInt8 → Bool
  /-- IPv6 destinations Neighbor Discovery has found on-link (RFC 4861 5.2,
  6.3.4). Link-local destinations are on-link without it (`onLinkTo6`). -/
  onLink6 : List UInt8 → Bool
  /-- RFC 1122 3.3.1.2: "The IP layer MUST support multiple default
  gateways" (RFC 1122 3.3.1.2), and RFC 1122 3.3.1.6: "A list of default gateways, with a preference
  level" MUST be configurable. The list is in preference order. RFC 1122
  3.3.1.5 IMPLEMENTATION allows round-robin among them, so the order does not
  bind which usable gateway a new route takes. The list may be empty: the IP
  layer "MUST operate correctly ... when there are no gateways" (3.3.1.1). -/
  gateways4 : List (List UInt8)
  /-- The IPv6 Default Router List (RFC 4861 5.1, 6.3.6), kept by Neighbor
  Discovery. -/
  gateways6 : List (List UInt8)
  /-- Link MTUs. -/
  mtu4 : Nat
  mtu6 : Nat
  /-- EMTU_R for each family (RFC 1122 3.3.2; RFC 8200 5). -/
  emtu4 : Nat
  emtu6 : Nat
  /-- The IPv4 reassembly timeout in milliseconds (RFC 1122 3.3.2). -/
  timeout4 : Nat
  /-- The IPv4 reassembly timeouts in milliseconds the host takes when a call
  sets one (`Whole.Ev.setReassemblyTimeout`); it keeps its timeout for any
  other. RFC 1122 3.3.2: "There MUST be a reassembly timeout", so without a
  narrower range every positive value. -/
  timeoutOk : Nat → Bool := fun ms => decide (0 < ms)
  /-- The maximum datagram lifetime (MDL) in milliseconds (RFC 6864 1, 4.3). -/
  mdl : Nat
  /-- TTL and Hop Limit used when a send names none (RFC 1122 3.2.1.7). -/
  defaultTtl : Nat
  defaultHopLimit : Nat
  /-- RFC 4443 3.1: sending Destination Unreachable can be disabled. -/
  unreachable6 : Bool
  /-- RFC 1191 and RFC 8201 discovery can be disabled independently; the
  conservative RFC 1122 and RFC 8200 limits then apply. -/
  discover4 : Bool
  discover6 : Bool
  /-- RFC 8201 5.2: "a node must associate a PMTU value with some local
  representation of a path. It is left to the implementation to select the
  local representation of a path." An IPv6 path keeps its PMTU estimate under
  `pmtuPath6` of it (`pmtuKey`): paths with the same representation share one
  estimate, the least learned for any of them (RFC 8201 5.2: "This PMTU value
  would be the minimum PMTU learned across the set of all paths in use by the
  node"; "The PMTU value associated with a destination would be the minimum
  PMTU learned across the set of all paths in use to that destination"). The
  default represents each path by itself. -/
  pmtuPath6 : PathKey → PathKey := id
  /-- Whether the host's interface is a loopback interface: what arrives on it
  was sent by this host. -/
  loopback : Bool
  /-- Whether ingress rejects a source assigned to this host. -/
  rejectOwnSource4 : Bool := false
  /-- RFC 1191 3 requires support for routers reporting zero MTU. Section 5
  leaves the convergent search strategy open; its recommended plateau search
  is the default. Validity requires every alternative to lower an estimate
  above 68 and never to go below 68 (`HostConfig.Valid.oldMtu`,
  `HostConfig.Valid.oldMtuDescends`). -/
  oldMtu : Nat → Nat → Nat → Nat := legacyMtu

/- RFC text (verbatim):
RFC 3927 2.6.2:
   Whichever interface is used, if the destination address is in the
   169.254/16 prefix (excluding the address 169.254.255.255, which is
   the broadcast address for the Link-Local prefix), then the sender
   MUST ARP for the destination address and then send its packet
   directly to the destination on the same physical link.
-/
/-- 169.254.255.255, "the broadcast address for the Link-Local prefix", whether or not the host is on a network of that prefix. -/
def linkLocalBroadcast4 (a : List UInt8) : Bool := a == [169, 254, 255, 255]

/- RFC text (verbatim):
RFC 791 3.2:
  Every internet module must be able to forward a datagram of 68
  octets without further fragmentation.  This is because an internet
  header may be up to 60 octets, and the minimum fragment is 8 octets.

RFC 8200 5:
  IPv6 requires that every link in the Internet have an MTU of 1280
  octets or greater.  This is known as the IPv6 minimum link MTU.  On
  any link that cannot convey a 1280-octet packet in one piece, link-
  specific fragmentation and reassembly must be provided at a layer
  below IPv6.

RFC 1122 3.3.2:
  We designate the largest datagram size that can be reassembled
  by EMTU_R ("Effective MTU to receive"); this is sometimes
  called the "reassembly buffer size".  EMTU_R MUST be greater
  than or equal to 576, SHOULD be either configurable or
  indefinite, and SHOULD be greater than or equal to the MTU of
  the connected network(s).

RFC 8200 5:
  A node must be able to accept a fragmented packet that, after
  reassembly, is as large as 1500 octets.  A node is permitted to
  accept fragmented packets that reassemble to more than 1500 octets.
  An upper-layer protocol or application that depends on IPv6
  fragmentation to send packets larger than the MTU of a path should
  not send packets larger than 1500 octets unless it has assurance that
  the destination is capable of reassembling packets of that larger
  size.

RFC 8200 5:
  From each link to which a node is directly attached, the node must be
  able to accept packets as large as that link's MTU.

RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).

RFC 4861 5.2:
  When sending a packet to a destination, a node uses a combination of
  the Destination Cache, the Prefix List, and the Default Router List
  to determine the IP address of the appropriate next hop, an operation
  known as "next-hop determination".  Once the IP address of the next
  hop is known, the Neighbor Cache is consulted for link-layer
  information about that neighbor.

RFC 6864 1:
  In IPv4, the Identification (ID) field is a 16-bit value that is
  unique for every datagram for a given source address, destination
  address, and protocol, such that it does not repeat within the
  maximum datagram lifetime (MDL) [RFC791] [RFC1122].  As currently
  specified, all datagrams between a source and destination of a given
  protocol must have unique IPv4 ID values over a period of this MDL,
  which is typically interpreted as two minutes and is related to the
  recommended reassembly timeout [RFC1122].  This uniqueness is
  currently specified as for all datagrams, regardless of fragmentation
  settings.

RFC 6864 3.2:
  Note also that 120 seconds is only an estimate on the MDL.  It is
  related to the reassembly timeout as a lower bound and the TCP
  Maximum Segment Lifetime as an upper bound (both as noted in
  [RFC1122]).  Network delays are incurred in other ways, e.g.,
  satellite links, which can add seconds of delay even though the Time
  to Live (TTL) is not decremented by a corresponding amount.  There is
  thus no enforcement mechanism to ensure that datagrams older than 120
  seconds are discarded.

RFC 1122 3.2.1.7:
  A host MUST NOT send a datagram with a Time-to-Live (TTL)
  value of zero.

RFC 8200 4.5:
  o  If the first fragment does not include all headers through an
     Upper-Layer header, then that fragment should be discarded and
     an ICMP Parameter Problem, Code 3, message should be sent to
     the source of the fragment, with the Pointer field set to zero.
  o  If any of the fragments being reassembled overlap with any
     other fragments being reassembled for the same packet,
     reassembly of that packet must be abandoned and all the
     fragments that have been received for that packet must be
     discarded, and no ICMP error messages should be sent.

RFC 1191 3:
  A host MUST never reduce its estimate of the Path MTU below 68
  octets.

RFC 1191 3:
  A host MUST not increase its estimate of the Path MTU in response to
  the contents of a Datagram Too Big message.  A message purporting to
  announce an increase in the Path MTU might be a stale datagram that
  has been floating around in the Internet, a false packet injected as
  part of a denial-of-service attack, or the result of having multiple
  paths to the destination.

RFC 1191 3:
  When a host receives a Datagram Too Big message, it MUST reduce its
  estimate of the PMTU for the relevant path, based on the value of the
  Next-Hop MTU field in the message (see section 4).  We do not specify
  the precise behavior of a host in this circumstance, since different
  applications may have different requirements, and since different
  implementation architectures may favor different strategies.

RFC 1191 3:
  We do require that after receiving a Datagram Too Big message, a host
  MUST attempt to avoid eliciting more such messages in the near
  future.  The host may either reduce the size of the datagrams it is
  sending along the path, or cease setting the Don't Fragment bit in
  the headers of those datagrams.  Clearly, the former strategy may
  continue to elicit Datagram Too Big messages for a while, but since
  each of these messages (and the dropped datagrams they respond to)
  consume Internet resources, the host MUST force the PMTU Discovery
  process to converge.
-/
/-- The limits the RFCs place on the host's parameters. -/
structure HostConfig.Valid (cfg : HostConfig) : Prop where
  /-- RFC 791 3.2: "Every internet module must be able to forward a datagram
  of 68 octets without further fragmentation." -/
  mtu4 : 68 ≤ cfg.mtu4
  /-- RFC 8200 5: "IPv6 requires that every link in the Internet have an MTU
  of 1280 octets or greater." -/
  mtu6 : 1280 ≤ cfg.mtu6
  /-- RFC 8201 5.2 leaves the local representation of an IPv6 path to the
  implementation (`HostConfig.pmtuPath6`); RFC 1191 6.2 keeps each IPv4 PMTU
  with its own path. An IPv6 path is represented by an IPv6 path, so it never
  shares an estimate with an IPv4 one. -/
  pmtuPath6 : ∀ k : PathKey, k.ipv6 = true → (cfg.pmtuPath6 k).ipv6 = true
  /-- RFC 1122 3.3.2: "EMTU_R MUST be greater than or equal to 576" and
  "SHOULD be greater than or equal to the MTU of the connected network". -/
  emtu4 : 576 ≤ cfg.emtu4 ∧ cfg.mtu4 ≤ cfg.emtu4
  /-- RFC 8200 5: "A node must be able to accept a fragmented packet that,
  after reassembly, is as large as 1500 octets", and "From each link to
  which a node is directly attached, the node must be able to accept packets
  as large as that link's MTU." -/
  emtu6 : 1500 ≤ cfg.emtu6 ∧ cfg.mtu6 ≤ cfg.emtu6
  /-- RFC 1122 3.3.2: "There MUST be a reassembly timeout." A configured
  constant is a fixed value, as the SHOULD that follows asks ("The reassembly
  timeout value SHOULD be a fixed value, not set from the remaining TTL").
  The recommended range is `HostConfig.TimeoutRecommended`. -/
  timeout4 : 0 < cfg.timeout4
  /-- A default gateway is used as the next hop's IP address (RFC 1122
  3.3.1.2; RFC 4861 5.2: "determine the IP address of the appropriate next
  hop"), and an address has the length of its family: 32 bits for IPv4
  (RFC 791 3.1), 128 bits for IPv6 (RFC 4291 2, RFC 8200 3). -/
  gateways : (∀ g ∈ cfg.gateways4, g.length = 4) ∧ ∀ g ∈ cfg.gateways6, g.length = 16
  /-- RFC 6864 1: the MDL "is typically interpreted as two minutes" (RFC 6864 1), and
  RFC 6864 3.2: "120 seconds is only an estimate on the MDL. It is related to the
  reassembly timeout as a lower bound". The configured positive MDL is at
  least this host's reassembly timeout, without fixing a two-minute minimum. -/
  mdl : 0 < cfg.mdl ∧ cfg.timeout4 ≤ cfg.mdl
  /-- RFC 1122 3.2.1.7: "A host MUST NOT send a datagram with a Time-to-Live
  (TTL) value of zero." TTL and Hop Limit are 8-bit fields. -/
  ttl : 0 < cfg.defaultTtl ∧ cfg.defaultTtl ≤ 255
  hopLimit : cfg.defaultHopLimit ≤ 255
  /-- RFC 8200 4.5 ("all headers through an Upper-Layer header") with RFC
  4443 2.1, which gives the ICMPv6 header as the 8-bit Type, the 8-bit Code
  and the 16-bit Checksum, followed by the Message Body:
  ```
       0                   1                   2                   3
       0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
      |     Type      |     Code      |          Checksum             |
      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
      |                                                               |
      +                         Message Body                          +
      |                                                               |
  ```
  So an ICMPv6 message of a type without its own format here has a 4-octet
  header. The types RFC 4443 3 and 4 define carry 32 more bits of fixed
  fields in their own formats (`FictionetSpec.Ip.upperHeaderSize`). -/
  icmpHeader : cfg.upperHeader 58 = 4
  /-- RFC 8200 4.5, RFC 768 and RFC 9293 3.1: first fragments carry the
  complete upper-layer header; TCP's actual Data Offset is checked below. -/
  udpHeader : cfg.upperHeader 17 = 8
  tcpHeader : cfg.upperHeader 6 = 20
  /-- Configured addresses name real interface addresses (RFC 1122 3.2.1.3:
  not {0, ...}, not {127, ...}, not multicast or Class E, not a broadcast).
  IPv6 requires a usable unicast source whenever the interface can receive
  IPv6 (RFC 4291 2.8; RFC 4443 2.2 and 4.2). Anycast cannot satisfy that
  source obligation. -/
  local4 : ∀ a, cfg.local4 a = true → a.length = 4 ∧
    byteAt a 0 ≠ 0 ∧ byteAt a 0 ≠ 127 ∧ byteAt a 0 < 224 ∧ cfg.broadcast4 a = false ∧ linkLocalBroadcast4 a = false
  own6 : ∀ a, cfg.own6 a = true → a.length = 16 ∧ byteAt a 0 ≠ 255 ∧
    a.all (· == 0) = false
  source6 : ∃ a, a.length = 16 ∧ cfg.own6 a = true ∧ byteAt a 0 ≠ 255 ∧
      cfg.anycast6 a = false ∧ a.all (· == 0) = false ∧ a ≠ List.replicate 15 0 ++ [1]
  /-- RFC 1191 3: "A host MUST never reduce its estimate of the Path MTU below
  68 octets", and "A host MUST not increase its estimate of the Path MTU in
  response to the contents of a Datagram Too Big message". -/
  oldMtu : ∀ current total headerOctets, 68 ≤ current →
    68 ≤ cfg.oldMtu current total headerOctets ∧
    cfg.oldMtu current total headerOctets ≤ current
  /-- RFC 1191 3: "When a host receives a Datagram Too Big message, it MUST
  reduce its estimate of the PMTU for the relevant path, based on the value of
  the Next-Hop MTU field in the message", and "the host MUST force the PMTU
  Discovery process to converge" (`Ipv4PmtuConverges`). A message from an
  unmodified router has no Next-Hop MTU, so the host's search reduces the
  estimate by itself: every estimate above 68 is lowered. At 68 it cannot be
  ("A host MUST never reduce its estimate of the Path MTU below 68
  octets"). -/
  oldMtuDescends : ∀ current total headerOctets, 68 < current →
    cfg.oldMtu current total headerOctets < current
  /-- RFC 4291 2.8: every host recognizes all-nodes multicast and the
  solicited-node group for each of its unicast or anycast addresses. -/
  allNodes6 : cfg.groups6 ([255, 1] ++ List.replicate 13 0 ++ [1]) = true ∧
    cfg.groups6 ([255, 2] ++ List.replicate 13 0 ++ [1]) = true
  solicitedNodes6 : ∀ a, cfg.own6 a = true → a.length = 16 →
    cfg.groups6 ([255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255] ++ a.drop 13) = true

/- RFC text (verbatim):
RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).
-/
/-- RFC 1122 3.3.2: "It is recommended that the value lie between 60 seconds
and 120 seconds." A recommendation, not a requirement of `HostConfig.Valid`:
the configured IPv4 reassembly timeout, in milliseconds, in that range
(`FictionetSpec.Ip.Ipv4ReassemblyTimeoutRecommended` in seconds). -/
def HostConfig.TimeoutRecommended (cfg : HostConfig) : Prop :=
  60000 ≤ cfg.timeout4 ∧ cfg.timeout4 ≤ 120000

/- RFC text (verbatim):
  None: this definition states no RFC rule (conversion of four octets to a 32-bit address, no RFC rule).
-/
/-- An IPv4 address as the protocol spec reads it. -/
def addr4 (a : List UInt8) : BitVec 32 := BitVec.ofNat 32 (FictionetSpec.Ip.beNat a 0 4)

/- RFC text (verbatim):
  None: this definition states no RFC rule (the host's recognition profile passed to the protocol spec, no RFC rule).
-/
/-- The protocol's IPv6 recognition profile is the host's configured
option and upper-layer services, including their first-header sizes. -/
def protocolConfig6 (cfg : HostConfig) : FictionetSpec.Ip.Ipv6Config :=
  { recognizesOption := cfg.knownOption6
    recognizesUpper := cfg.upper6
    upperHeaderLen := cfg.upperHeader }

/-! ## IPv4 addresses (RFC 1122 3.2.1.3) -/

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  There are now five classes of IP addresses: Class A through
  Class E.  Class D addresses are used for IP multicasting
  [IP:4], while Class E addresses are reserved for
  experimental use.
-/
def multicast4 (a : List UInt8) : Bool := byteAt a 0 / 16 == 14
/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  There are now five classes of IP addresses: Class A through
  Class E.  Class D addresses are used for IP multicasting
  [IP:4], while Class E addresses are reserved for
  experimental use.
-/
def classE4 (a : List UInt8) : Bool := byteAt a 0 / 16 == 15
/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  (g)  { 127, <any> }

  Internal host loopback address.  Addresses of this form
  MUST NOT appear outside a host.
-/
def loopback4 (a : List UInt8) : Bool := byteAt a 0 == 127
/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  (c)  { -1, -1 }

  Limited broadcast.  It MUST NOT be used as a source
  address.
-/
def limited4 (a : List UInt8) : Bool := a == [255, 255, 255, 255]
/- RFC text (verbatim):
RFC 1122 3.3.6:
           There is a class of hosts* that use non-standard broadcast
           address forms, substituting 0 for -1.  All hosts SHOULD
  _________________________
  *4.2BSD Unix and its derivatives, but not 4.3BSD.
           recognize and accept any of these non-standard broadcast
           addresses as the destination address of an incoming datagram.
           A host MAY optionally have a configuration option to choose the
           0 or the -1 form of broadcast address, for each physical
           interface, but this option SHOULD default to the standard (-1)
           form.
-/
def zero4 (a : List UInt8) : Bool := a == [0, 0, 0, 0]

/- RFC text (verbatim):
RFC 1122 3.3.6:
           There is a class of hosts* that use non-standard broadcast
           address forms, substituting 0 for -1.  All hosts SHOULD
  _________________________
  *4.2BSD Unix and its derivatives, but not 4.3BSD.
           recognize and accept any of these non-standard broadcast
           addresses as the destination address of an incoming datagram.
           A host MAY optionally have a configuration option to choose the
           0 or the -1 form of broadcast address, for each physical
           interface, but this option SHOULD default to the standard (-1)
           form.
-/
/-- An IP broadcast destination. RFC 1122 3.2.1.3: the limited broadcast
{-1, -1} and the broadcasts of the connected networks (`broadcast4`). RFC 1122
RFC 1122 3.3.6: "All hosts SHOULD" "recognize and accept any of these
non-standard broadcast addresses as the destination address of an incoming
datagram", the forms "substituting 0 for -1": {0, 0} here, and the network forms in
`broadcast4`. -/
def broadcastTo4 (cfg : HostConfig) (a : List UInt8) : Bool :=
  limited4 a || zero4 a || cfg.broadcast4 a

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  (g)  { 127, <any> }

  Internal host loopback address.  Addresses of this form
  MUST NOT appear outside a host.
-/
/-- RFC 1122 3.2.1.3: a datagram is destined for the host if its destination
is one of the host's addresses, a broadcast address valid for the connected
network, or a multicast group the host has joined. A loopback destination
never arrives from a link: {127, any} "MUST NOT appear outside a host". -/
def destined4 (cfg : HostConfig) (a : List UInt8) : Bool :=
  !loopback4 a &&
    (cfg.local4 a || broadcastTo4 cfg a || (multicast4 a && cfg.groups4 a))

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  (c)  { -1, -1 }

  Limited broadcast.  It MUST NOT be used as a source
  address.

RFC 1122 3.2.1.3:
  (g)  { 127, <any> }

  Internal host loopback address.  Addresses of this form
  MUST NOT appear outside a host.
-/
/-- RFC 1122 3.2.1.3: broadcast addresses "MUST NOT be used as a source
address", loopback addresses "MUST NOT appear outside a host", and a source
is never multicast. `{0, 0}` stays valid: it is the source used while a host
learns its address. A Class E source is taken, as Linux takes it
(`ip_route_input_slow`); no ICMP error goes to it (`singleHost4`). The broadcast
address of the Link-Local prefix is no source at a host that is not on that
prefix either (`rfc/ip/DEVIATIONS.md`). -/
def validSource4 (cfg : HostConfig) (a : List UInt8) : Bool :=
  !limited4 a && !linkLocalBroadcast4 a && !cfg.broadcast4 a && !multicast4 a && !loopback4 a

/-- Source validation for an interface that rejects its own assigned IPv4 sources. -/
def validSource4InProfile (cfg : HostConfig) (a : List UInt8) (rejectOwnSource : Bool) : Bool :=
  validSource4 cfg a && !(rejectOwnSource && cfg.local4 a)

theorem validSource4InProfile_unrestricted (cfg : HostConfig) (a : List UInt8) :
    validSource4InProfile cfg a false = validSource4 cfg a := by
  simp [validSource4InProfile]

/- RFC text (verbatim):
RFC 1122 3.2.2:
  *    a non-initial fragment, or

  *    a datagram whose source address does not define a single
       host -- e.g., a zero address, a loopback address, a
       broadcast address, a multicast address, or a Class E
       address.
-/
/-- RFC 1122 3.2.2: a source that defines a single host (not zero, loopback,
broadcast, multicast or Class E). -/
def singleHost4 (cfg : HostConfig) (a : List UInt8) : Bool :=
  byteAt a 0 != 0 && !loopback4 a && !limited4 a && !linkLocalBroadcast4 a && !cfg.broadcast4 a &&
    !multicast4 a && !classE4 a

/-! ## IPv4 header (RFC 791 3.1) -/

/- RFC text (verbatim):
RFC 791 3.1:
  Source Address:  32 bits

  The source address.  See section 3.2.
-/
def source4 (p : List UInt8) : List UInt8 := slice p 12 4
/- RFC text (verbatim):
RFC 791 3.1:
  Destination Address:  32 bits

  The destination address.  See section 3.2.
-/
def destination4 (p : List UInt8) : List UInt8 := slice p 16 4
/- RFC text (verbatim):
RFC 791 3.1:
  IHL:  4 bits

  Internet Header Length is the length of the internet header in 32
  bit words, and thus points to the beginning of the data.  Note that
  the minimum value for a correct header is 5.
-/
/-- The header with its options: IHL 32-bit words. -/
def header4 (p : List UInt8) : List UInt8 := p.take (v4Ihl p * 4)
/- RFC text (verbatim):
RFC 791 3.1:
  Total Length:  16 bits

  Total Length is the length of the datagram, measured in octets,
  including internet header and data.  This field allows the length of
  a datagram to be up to 65,535 octets.  Such long datagrams are
  impractical for most hosts and networks.  All hosts must be prepared
  to accept datagrams of up to 576 octets (whether they arrive whole
  or in fragments).  It is recommended that hosts only send datagrams
  larger than 576 octets if they have assurance that the destination
  is prepared to accept the larger datagrams.

RFC 791 3.1:
  IHL:  4 bits

  Internet Header Length is the length of the internet header in 32
  bit words, and thus points to the beginning of the data.  Note that
  the minimum value for a correct header is 5.
-/
/-- The data: from the end of the header up to Total Length. Octets past Total
Length are link padding and are not part of the datagram. -/
def payload4 (p : List UInt8) : List UInt8 :=
  slice p (v4Ihl p * 4) (v4TotalLength p - v4Ihl p * 4)
/- RFC text (verbatim):
RFC 791 3.1:
  Total Length:  16 bits

  Total Length is the length of the datagram, measured in octets,
  including internet header and data.  This field allows the length of
  a datagram to be up to 65,535 octets.  Such long datagrams are
  impractical for most hosts and networks.  All hosts must be prepared
  to accept datagrams of up to 576 octets (whether they arrive whole
  or in fragments).  It is recommended that hosts only send datagrams
  larger than 576 octets if they have assurance that the destination
  is prepared to accept the larger datagrams.
-/
/-- The datagram as received, without link padding. -/
def datagram4 (p : List UInt8) : List UInt8 := p.take (v4TotalLength p)

/- RFC text (verbatim):
RFC 1122 3.1:
  In the following, the action specified in certain cases is to
  "silently discard" a received datagram.  This means that the
  datagram will be discarded without further processing and that the
  host will not send any ICMP error message (see Section 3.2.2) as a
  result.  However, for diagnosis of problems a host SHOULD provide
  the capability of logging the error (see Section 1.2.3), including
  the contents of the silently-discarded datagram, and SHOULD record
  the event in a statistics counter.

RFC 1122 3.2.1.1:
  A datagram whose version number is not 4 MUST be silently
  discarded.

RFC 791 3.1:
  IHL:  4 bits

  Internet Header Length is the length of the internet header in 32
  bit words, and thus points to the beginning of the data.  Note that
  the minimum value for a correct header is 5.

RFC 1122 3.2.1.2:
  A host MUST verify the IP header checksum on every received
  datagram and silently discard every datagram that has a bad
  checksum.

RFC 1122 3.2.1.7:
  A host MUST NOT discard a datagram just because it was
  received with TTL less than 2.
-/
/-- The receive checks whose failure means "silently discard".
* RFC 1122 3.2.1.1: "A datagram whose version number is not 4 MUST be silently
  discarded." (RFC 1122 3.2.1.1)
* RFC 791 3.1: "the minimum value for a correct header is 5" words; Total
  Length counts header and data.
* RFC 1122 3.2.1.2: "A host MUST verify the IP header checksum on every received
  datagram and silently discard every datagram that has a bad checksum."
Nothing here looks at the TTL: "A host MUST NOT discard a datagram just because
it was received with TTL less than 2" (RFC 1122 3.2.1.7). Nothing looks at the
reserved flag ("must be zero" binds the sender, RFC 791 3.1) or at Don't
Fragment, which only forbids fragmenting. -/
def WellFormed4 (p : List UInt8) : Prop :=
  20 ≤ p.length ∧ byteAt p 0 / 16 = 4 ∧ 5 ≤ v4Ihl p ∧ v4Ihl p * 4 ≤ v4TotalLength p ∧
  v4TotalLength p ≤ p.length ∧ ChecksumVerifies (header4 p)

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  A host MUST silently discard an incoming datagram that is
  not destined for the host.  An incoming datagram is destined
  for the host if the datagram's destination address field is:

RFC 1122 3.2.1.3:
  A host MUST silently discard an incoming datagram containing
  an IP source address that is invalid by the rules of this
  section.  This validation could be done in either the IP
  layer or by each protocol in the transport layer.

RFC 1122 3.3.6:
  A host SHOULD silently discard a datagram that is received via
  a link-layer broadcast (see Section 2.4) but does not specify
  an IP multicast or broadcast destination address.
-/
/-- RFC 1122 3.2.1.3: "A host MUST silently discard an incoming datagram that
is not destined for the host" and one "containing an IP source address that is
invalid by the rules of this section." (RFC 1122 3.2.1.3) RFC 1122 3.3.6: "A host SHOULD
silently discard a datagram that is received via a link-layer broadcast (see
Section 2.4) but does not specify an IP multicast or broadcast destination
address." `link` says how the datagram arrived; only a link-layer broadcast
matters here, not a link-layer multicast. -/
def Addressed4 (cfg : HostConfig) (p : List UInt8) (link : LinkCast) : Prop :=
  destined4 cfg (destination4 p) = true ∧ validSource4InProfile cfg (source4 p) cfg.rejectOwnSource4 = true ∧
  (link = .broadcast →
    (broadcastTo4 cfg (destination4 p) || multicast4 (destination4 p)) = true)

/- RFC 791 3.1 (Options): an option is a single octet (End of Option List 0,
No Operation 1) or a type, a length counting type and length octets, and data.
End of Option List ends the list. The options with a pointer have a smallest
legal pointer: Loose and Strict Source Route (131, 137) and Record Route (7)
"the smallest legal value for the pointer is 4"; Timestamp (68) "The smallest
legal value is 5". The result is the offset of the first option that does not
fit or has an illegal pointer, if any. Timestamp areas with insufficient room
for a complete entry, or a full area whose overflow count would overflow,
are errors under RFC 791 section 3.1, Timestamp; the pointer identifies the
pointer field or overflow field respectively. -/
/- RFC text (verbatim):
RFC 791 3.1:
  Options:  variable

  The options may appear or not in datagrams.  They must be
  implemented by all IP modules (host and gateways).  What is optional
  is their transmission in any particular datagram, not their
  implementation.

RFC 791 3.1:
  The option field is variable in length.  There may be zero or more
  options.  There are two cases for the format of an option:
-/
/-- RFC 791 section 3.1: framing and interpretation use the protocol's
validator, including incomplete route entries and misaligned pointers.
The fuel argument is retained for callers of the earlier interface. -/
def optionFault (_fuel : Nat) (area : List UInt8) (position : Nat)
    (timestampImplemented : Bool := true) : Option Nat :=
  let framed := FictionetSpec.Ip.frameIpv4Options position area
  let error := match framed.error with
    | some e => some e
    | none => match FictionetSpec.Ip.interpretAll framed.items false timestampImplemented with
      | .error e => some e
      | .ok _ => none
  error.map fun e => match e.report with
    | .parameterProblem _ pointer => pointer
    | _ => position

/- RFC text (verbatim):
RFC 791 3.1:
  Options:  variable

  The options may appear or not in datagrams.  They must be
  implemented by all IP modules (host and gateways).  What is optional
  is their transmission in any particular datagram, not their
  implementation.

RFC 1122 3.2.2.5:
  A host SHOULD generate Parameter Problem messages.  An
  incoming Parameter Problem message MUST be passed to the
  transport layer, and it MAY be reported to the user.
-/
def optionsFault4 (p : List UInt8) (timestampImplemented : Bool := true) : Option Nat :=
  optionFault (v4Ihl p * 4) ((header4 p).drop 20) 20 timestampImplemented

/- RFC text (verbatim):
RFC 791 3.1:
  The option begins with the option type code.  The second octet
  is the option length which includes the option type code and the
  length octet, the pointer octet, and length-3 octets of route
  data.  The third octet is the pointer into the route data
  indicating the octet which begins the next area to store a route
  address.  The pointer is relative to this option, and the
  smallest legal value for the pointer is 4.
-/
/-- The options of a list whose structure is sound, each as its octets (type,
length, data). No Operation and End of Option List carry nothing. -/
def optionList : Nat → List UInt8 → List (List UInt8)
  | _, [] => []
  | 0, _ :: _ => []
  | fuel + 1, kind :: rest =>
      if kind.toNat = 0 then []
      else if kind.toNat = 1 then optionList fuel rest
      else match rest with
        | [] => []
        | length :: data =>
            (kind :: length :: data.take (length.toNat - 2)) ::
              optionList fuel (data.drop (length.toNat - 2))

/- RFC text (verbatim):
RFC 791 3.1:
  The option field is variable in length.  There may be zero or more
  options.  There are two cases for the format of an option:

RFC 1122 3.2.1.8:
  All IP options (except NOP or END-OF-LIST) received in
  datagrams MUST be passed to the transport layer (or to ICMP
  processing when the datagram is an ICMP message).  The IP
  and transport layer MUST each interpret those IP options
  that they understand and silently ignore the others.
-/
def options4 (p : List UInt8) : List (List UInt8) :=
  optionList (v4Ihl p * 4) ((header4 p).drop 20)

/- RFC text (verbatim):
RFC 791 3.1:
  The loose source and record route (LSRR) option provides a means
  for the source of an internet datagram to supply routing
  information to be used by the gateways in forwarding the
  datagram to the destination, and to record the route
  information.

RFC 791 3.1:
  The strict source and record route (SSRR) option provides a
  means for the source of an internet datagram to supply routing
  information to be used by the gateways in forwarding the
  datagram to the destination, and to record the route
  information.
-/
/-- RFC 791 3.1: Loose Source and Record Route (131) and Strict Source and
Record Route (137). -/
def sourceRoute (o : List UInt8) : Bool := byteAt o 0 == 131 || byteAt o 0 == 137

/- RFC text (verbatim):
RFC 791 3.1:
  A route data is composed of a series of internet addresses.
  Each internet address is 32 bits or 4 octets.  If the pointer is
  greater than the length, the source route is empty (and the
  recorded route full) and the routing is to be based on the
  destination address field.

RFC 1122 3.2.1.8:
  If host receives a datagram containing a completed
  source route (i.e., the pointer points beyond the last
  field), the datagram has reached its final destination;
  the option as received (the recorded route) MUST be
  passed up to the transport layer (or to ICMP message
  processing).  This recorded route will be reversed and
  used to form a return source route for reply datagrams
  (see discussion of IP Options in Section 4).  When a
  return source route is built, it MUST be correctly
  formed even if the recorded route included the source
  host (see case (B) in the discussion below).
-/
/-- The datagram carries a source route that is not complete. RFC 791 3.1:
"If the pointer is greater than the length, the source route is empty (and the
recorded route full)". RFC 1122 3.2.1.8(c): only a "completed source route
(i.e., the pointer points beyond the last field)" has reached its final
destination. The test is the protocol spec's
(`FictionetSpec.Ip.Ipv4Option.incompleteRoute`) on the options as the
protocol spec interprets them, so the two cannot differ. -/
def routeOpen4 (p : List UInt8) (timestampImplemented : Bool := true) : Bool :=
  match FictionetSpec.Ip.interpretAll
      (FictionetSpec.Ip.frameIpv4Options 20 ((header4 p).drop 20)).items false timestampImplemented with
  | .ok opts => opts.any (fun o => o.2.incompleteRoute)
  | .error _ => false

/- RFC text (verbatim):
RFC 1122 3.2.2.5:
  A host SHOULD generate Parameter Problem messages.  An
  incoming Parameter Problem message MUST be passed to the
  transport layer, and it MAY be reported to the user.

RFC 1122 3.3.5:
  If a host receives a datagram with an incomplete source route
  but does not forward it for some reason, the host SHOULD return
  an ICMP Destination Unreachable (code 5, Source Route Failed)
  message, unless the datagram was itself an ICMP error message.
-/
/-- The options of a received datagram leave nothing for the IP layer to
report: their structure is sound (RFC 1122 3.2.2.5) and no source route is
incomplete (RFC 1122 3.3.5). -/
def Clean4 (p : List UInt8) (timestampImplemented : Bool := true) : Prop :=
  optionsFault4 p timestampImplemented = none ∧ routeOpen4 p timestampImplemented = false

/-! ## IPv6 header and addresses (RFC 8200 3) -/

/- RFC text (verbatim):
RFC 2675 2:
  The Jumbo Payload option is carried in an IPv6 Hop-by-Hop Options
  header, immediately following the IPv6 header.  This option has an
  alignment requirement of 4n + 2.  (See [IPv6, Section 4.2] for
  discussion of option alignment.)  The option has the following
  format:

RFC 2675 2:
  Opt Data Len          8-bit value 4.

  Jumbo Payload Length  32-bit unsigned integer.  Length of the IPv6
                        packet in octets, excluding the IPv6 header
                        but including the Hop-by-Hop Options header
                        and any other extension headers present.
                        Must be greater than 65,535.

RFC 2675 3:
  Nodes that understand the Jumbo Payload option are required to detect
  a number of possible format errors, and if the erroneous packet was
  not destined to a multicast address, report the error by sending an
  ICMP Parameter Problem message [ICMPv6] to the packet's source.   The
  following list of errors specifies the values to be used in the Code
  and Pointer fields of the Parameter Problem message:
-/
/-- The protocol's bounded Jumbo Payload lookup (RFC 2675 sections 2-3).
The normal option walk still decides errors in their original order. -/
def jumboFieldFrom (p : List UInt8) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, position, finish =>
    if finish ≤ position then none
    else if byteAt p position = 0 then jumboFieldFrom p fuel (position + 1) finish
    else if position + 2 + byteAt p (position + 1) > finish then none
    else if byteAt p position = 194 then
      if byteAt p (position + 1) = 4 then some (be32 p (position + 2)) else none
    else jumboFieldFrom p fuel (position + 2 + byteAt p (position + 1)) finish

/- RFC text (verbatim):
RFC 2675 2:
  Opt Data Len          8-bit value 4.

  Jumbo Payload Length  32-bit unsigned integer.  Length of the IPv6
                        packet in octets, excluding the IPv6 header
                        but including the Hop-by-Hop Options header
                        and any other extension headers present.
                        Must be greater than 65,535.
-/
def jumboField6 (p : List UInt8) : Option Nat :=
  (FictionetSpec.Ip.v6JumboField p).map Prod.snd

/- RFC text (verbatim):
RFC 2675 2:
  Opt Data Len          8-bit value 4.

  Jumbo Payload Length  32-bit unsigned integer.  Length of the IPv6
                        packet in octets, excluding the IPv6 header
                        but including the Hop-by-Hop Options header
                        and any other extension headers present.
                        Must be greater than 65,535.

RFC 2675 3:
  Nodes that understand the Jumbo Payload option are required to detect
  a number of possible format errors, and if the erroneous packet was
  not destined to a multicast address, report the error by sending an
  ICMP Parameter Problem message [ICMPv6] to the packet's source.   The
  following list of errors specifies the values to be used in the Code
  and Pointer fields of the Parameter Problem message:
-/
/-- The Jumbo Payload length when it is valid, above 65,535 (RFC 2675 3). -/
def validJumbo6 (p : List UInt8) : Option Nat :=
  (FictionetSpec.Ip.v6ValidJumboField p).map Prod.snd

/- RFC text (verbatim):
RFC 8200 3:
  Payload Length      16-bit unsigned integer.  Length of the IPv6
                      payload, i.e., the rest of the packet
                      following this IPv6 header, in octets.  (Note
                      that any extension headers (see Section 4)
                      present are considered part of the payload,
                      i.e., included in the length count.)
-/
def payloadLength6 (p : List UInt8) : Nat :=
  FictionetSpec.Ip.v6PacketPayloadLength p
/- RFC text (verbatim):
RFC 8200 3:
  Source Address      128-bit address of the originator of the
                      packet.  See [RFC4291].
-/
def source6 (p : List UInt8) : List UInt8 := slice p 8 16
/- RFC text (verbatim):
RFC 8200 3:
  Destination Address 128-bit address of the intended recipient of
                      the packet (possibly not the ultimate
                      recipient, if a Routing header is present).
                      See [RFC4291] and Section 4.4.
-/
def destination6 (p : List UInt8) : List UInt8 := slice p 24 16
/- RFC text (verbatim):
RFC 8200 3:
  Traffic Class       8-bit Traffic Class field.  See Section 7.

RFC 8200 7:
  The 8-bit Traffic Class field in the IPv6 header is used by the
  network for traffic management.  The value of the Traffic Class bits
  in a received packet or fragment might be different from the value
  sent by the packet's source.
-/
/-- The Traffic Class field, bits 4 to 11 of the IPv6 header (RFC 8200 3). -/
def trafficClass6 (p : List UInt8) : Nat := (byteAt p 0 % 16) * 16 + byteAt p 1 / 16
/- RFC text (verbatim):
RFC 4291 2.7:
  binary 11111111 at the start of the address identifies the address
  as being a multicast address.
-/
def multicast6 (a : List UInt8) : Bool := byteAt a 0 == 255
/- RFC text (verbatim):
RFC 4291 2.5.2:
  The address 0:0:0:0:0:0:0:0 is called the unspecified address.  It
  must never be assigned to any node.  It indicates the absence of an
  address.  One example of its use is in the Source Address field of
  any IPv6 packets sent by an initializing host before it has learned
  its own address.
-/
def unspecified6 (a : List UInt8) : Bool := a.all (· == 0)

/- RFC text (verbatim):
RFC 8200 3:
  Payload Length      16-bit unsigned integer.  Length of the IPv6
                      payload, i.e., the rest of the packet
                      following this IPv6 header, in octets.  (Note
                      that any extension headers (see Section 4)
                      present are considered part of the payload,
                      i.e., included in the length count.)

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
/-- RFC 8200 3: Version 6, and the Payload Length ("the rest of the packet
following this IPv6 header") fits in what arrived. Octets after it are not part
of the packet. The Hop Limit is not checked: "A node that is the destination of
a packet should not discard a packet with Hop Limit equal to zero". -/
def WellFormed6 (p : List UInt8) : Prop :=
  40 ≤ p.length ∧ byteAt p 0 / 16 = 6 ∧ 40 + payloadLength6 p ≤ p.length

/- RFC text (verbatim):
RFC 4291 2.5.3:
  The loopback address must not be used as the source address in IPv6
  packets that are sent outside of a single node.  An IPv6 packet with
  a destination address of loopback must never be sent outside of a
  single node and must never be forwarded by an IPv6 router.  A packet
  received on an interface with a destination address of loopback must
  be dropped.
-/
/-- RFC 4291 2.5.3: the loopback address ::1. -/
def loopback6 (a : List UInt8) : Bool := a == List.replicate 15 0 ++ [1]

/- RFC text (verbatim):
RFC 4291 2.7:
  Nodes must not originate a packet to a multicast address whose scop
  field contains the reserved value 0; if such a packet is received, it
  must be silently dropped.  Nodes should not originate a packet to a
  multicast address whose scop field contains the reserved value F; if
  such a packet is sent or received, it must be treated the same as
  packets destined to a global (scop E) multicast address.

RFC 4291 2.7:
  Routers must not forward any multicast packets beyond of the scope
  indicated by the scop field in the destination multicast address.
-/
/-- RFC 4291 2.7: a multicast address whose 4-bit scop field (the low half of
its second octet) holds the reserved value 0. -/
def scopeZero6 (a : List UInt8) : Bool := multicast6 a && byteAt a 1 % 16 == 0

/- RFC text (verbatim):
RFC 4291 2.7:
  Interface-Local scope spans only a single interface on a node
  and is useful only for loopback transmission of multicast.
-/
/-- RFC 4291 2.7: a multicast address of Interface-Local scope, 1. Erratum 3480
(Verified) corrects the text above to: "Interface-Local scope spans only a
single interface on a node and is useful only for loopback transmission of
multicast. Packets with interface-local scope received from another node must be
discarded." -/
def interfaceLocal6 (a : List UInt8) : Bool := multicast6 a && byteAt a 1 % 16 == 1

/- RFC text (verbatim):
RFC 4291 2.7:
  Multicast addresses must not be used as source addresses in IPv6
  packets or appear in any Routing header.

RFC 4291 2.7:
  Nodes must not originate a packet to a multicast address whose scop
  field contains the reserved value 0; if such a packet is received, it
  must be silently dropped.  Nodes should not originate a packet to a
  multicast address whose scop field contains the reserved value F; if
  such a packet is sent or received, it must be treated the same as
  packets destined to a global (scop E) multicast address.
-/
/-- The packet is for this node (RFC 8200 3, Destination Address), and its
source is not multicast (RFC 4291 2.7: "Multicast addresses must not be used as
source addresses in IPv6 packets"). RFC 4291 2.5.3 forbids a loopback source
outside the node and requires dropping loopback destinations arriving from
the network. RFC 4291 2.7: "Nodes must not originate a packet to a multicast
address whose scop field contains the reserved value 0; if such a packet is
received, it must be silently dropped", whatever groups are configured. Nor
is a group of Interface-Local scope, but on a loopback interface: RFC 4291 2.7:
"Interface-Local scope spans only a single interface on a node and is useful only
for loopback transmission of multicast". RFC Editor erratum 3480 on this section
(Verified) says that a packet of that scope from another node must be discarded.
Mandatory multicast groups are enforced by `Config.Valid`. -/
def Addressed6 (cfg : HostConfig) (p : List UInt8) : Prop :=
  loopback6 (destination6 p) = false ∧
  (cfg.own6 (destination6 p) || (multicast6 (destination6 p) && cfg.groups6 (destination6 p))) = true ∧
  multicast6 (source6 p) = false ∧ loopback6 (source6 p) = false ∧
  scopeZero6 (destination6 p) = false ∧
  (interfaceLocal6 (destination6 p) = true → cfg.loopback = true)

/-! ## IPv6 extension headers (RFC 8200 4, 4.2-4.5, 4.7) -/

/- RFC text (verbatim):
RFC 8200 4.2:
  11 - discard the packet and, only if the packet's Destination
       Address was not a multicast address, send an ICMP Parameter
       Problem, Code 2, message to the packet's Source Address,
       pointing to the unrecognized Option Type.

RFC 8200 4.2:
  01 - discard the packet.

  10 - discard the packet and, regardless of whether or not the
       packet's Destination Address was a multicast address, send an
       ICMP Parameter Problem, Code 2, message to the packet's
       Source Address, pointing to the unrecognized Option Type.
-/
/-- What option processing decided (RFC 8200 4.2). -/
inductive OptionWalk where
  | ok
  | discard
  /-- Discard and send Parameter Problem code 2 pointing at `pointer`.
  `exempt` is set for action 10, sent even to a multicast destination. -/
  | problem (pointer : Nat) (exempt : Bool)
  | malformed (pointer : Nat)
  deriving DecidableEq

/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
/-- RFC 8200 4.2: options are processed in order. Pad1 is one octet, PadN and
every other option is type, length, data. An unrecognised type acts on its two
high-order bits:
00 skip; 01 discard; 10 discard and send Parameter Problem code 2 "regardless of
whether or not the packet's Destination Address was a multicast address";
11 the same "only if the packet's Destination Address was not a multicast
address". An option running past its header cannot be processed: RFC 4443 3.4,
the node "MUST discard the packet and SHOULD originate an ICMPv6 Parameter
Problem message", Code 0, here pointing at the Opt Data Len, or at the Option
Type when the header ends before the length octet
(`FictionetSpec.Ip.Ipv6Error.optionOverrun`). -/
def optionsRaw (cfg : HostConfig) (p : List UInt8) (multicastDestination hopByHop : Bool) :
    Nat → Nat → Nat → OptionWalk
  | 0, position, finish => if finish ≤ position then .ok else .discard
  | fuel + 1, position, finish =>
      if finish ≤ position then .ok
      else if byteAt p position = 0 then optionsRaw cfg p multicastDestination hopByHop fuel (position + 1) finish
      else if finish < position + 2 + byteAt p (position + 1) then .malformed (if finish < position + 2 then position else position + 1)
      else
        let kind := byteAt p position; let next := position + 2 + byteAt p (position + 1)
        if kind = 5 ∧ hopByHop then
          if byteAt p (position + 1) ≠ 2 then .malformed (position + 1) else optionsRaw cfg p multicastDestination hopByHop fuel next finish
        else if kind = 194 then
          if ¬ hopByHop then (if multicastDestination then .discard else .problem position false)
          else if byteAt p (position + 1) ≠ 4 then .malformed (position + 1)
          else if v6PayloadLength p ≠ 0 then .malformed position
          else if be32 p (position + 2) ≤ 65535 then .malformed (position + 2)
          else optionsRaw cfg p multicastDestination hopByHop fuel next finish
        else if kind = 1 ∨ cfg.knownOption6 kind = true then optionsRaw cfg p multicastDestination hopByHop fuel next finish
        else if kind / 64 = 0 then optionsRaw cfg p multicastDestination hopByHop fuel next finish
        else if kind / 64 = 1 then .discard
        else if kind / 64 = 2 then .problem position true
        else if multicastDestination then .discard else .problem position false

/-- Options walk with RFC 8504 section 5.3 / RFC 4942 section 2.1.9.5 / Linux
`net/ipv6/exthdrs.c` `ip6_parse_tlv` and `include/net/ipv6.h`
`IP6_DEFAULT_MAX_HBH_OPTS_CNT` / `IP6_DEFAULT_MAX_DST_OPTS_CNT` receive limits:
at most 8 non-padding options, at most 7 consecutive octets of padding, and
all-zero PadN data. A limit violation is discarded silently unless an earlier
option already caused an error. -/
def options (cfg : HostConfig) (p : List UInt8) (multicastDestination hopByHop : Bool)
    (fuel position finish : Nat) : OptionWalk :=
  let res := optionsRaw cfg p multicastDestination hopByHop fuel position finish
  match FictionetSpec.Ip.optionLimitStop 8 position 0 0 (slice p position (finish - position)), res with
  | none, _ => res
  | some rejected, .malformed ptr | some rejected, .problem ptr _ => if ptr < rejected then res else .discard
  | some _, _ => .discard

/- RFC text (verbatim):
RFC 8200 4:
  If, as a result of processing a header, the destination node is
  required to proceed to the next header but the Next Header value in
  the current header is unrecognized by the node, it should discard the
  packet and send an ICMP Parameter Problem message to the source of
  the packet, with an ICMP Code value of 1 ("unrecognized Next Header
  type encountered") and the ICMP Pointer field containing the offset
  of the unrecognized value within the original packet.  The same
  action should be taken if a node encounters a Next Header value of
  zero in any header other than an IPv6 header.

RFC 8200 4.7:
  The value 59 in the Next Header field of an IPv6 header or any
  extension header indicates that there is nothing following that
  header.  If the Payload Length field of the IPv6 header indicates the
  presence of octets past the end of a header whose Next Header field
  contains 59, those octets must be ignored and passed on unchanged if
  the packet is forwarded.
-/
/-- Where the extension-header walk ended. -/
inductive Walk where
  /-- An upper-layer header with this protocol starts at `position`. -/
  | upper (protocol position : Nat)
  /-- RFC 8200 4.7: Next Header 59, nothing follows. -/
  | noNext
  /-- A Fragment header at `position`. `nextHeaderField` is the offset of the
  Next Header octet that named it. -/
  | fragment (position nextHeaderField : Nat)
  /-- Discard and send Parameter Problem with this code and pointer. -/
  | problem (code pointer : Nat) (exempt : Bool)
  /-- Discard silently. -/
  | discard
  deriving DecidableEq

/- RFC text (verbatim):
RFC 8200 4:
  If, as a result of processing a header, the destination node is
  required to proceed to the next header but the Next Header value in
  the current header is unrecognized by the node, it should discard the
  packet and send an ICMP Parameter Problem message to the source of
  the packet, with an ICMP Code value of 1 ("unrecognized Next Header
  type encountered") and the ICMP Pointer field containing the offset
  of the unrecognized value within the original packet.  The same
  action should be taken if a node encounters a Next Header value of
  zero in any header other than an IPv6 header.

RFC 8200 4.4:
  If Segments Left is zero, the node must ignore the Routing header
  and proceed to process the next header in the packet, whose type
  is identified by the Next Header field in the Routing header.

RFC 8200 4.4:
  If Segments Left is non-zero, the node must discard the packet and
  send an ICMP Parameter Problem, Code 0, message to the packet's
  Source Address, pointing to the unrecognized Routing Type.

RFC 4443 3.4:
  Description

  If an IPv6 node processing a packet finds a problem with a field in
  the IPv6 header or extension headers such that it cannot complete
  processing the packet, it MUST discard the packet and SHOULD
  originate an ICMPv6 Parameter Problem message to the packet's source,
  indicating the type and location of the problem.
-/
/-- RFC 8200 4: headers are processed strictly in order.
* Hop-by-Hop (0) is only allowed straight after the IPv6 header (4.1, 4.3). "The
  same action should be taken if a node encounters a Next Header value of zero in
  any header other than an IPv6 header": Parameter Problem code 1.
* Hop-by-Hop and Destination Options (60) carry options (4.2). Their length is
  8 + 8 * Hdr Ext Len octets.
* Routing (43): this host recognises no Routing Type. "If Segments Left is zero,
  the node must ignore the Routing header and proceed to process the next header";
  otherwise "discard the packet and send an ICMP Parameter Problem, Code 0 ...
  pointing to the unrecognized Routing Type" (4.4).
* Fragment (44): 8 octets, handled by reassembly (4.5).
* No Next Header (59): nothing follows (4.7).
* Anything else, ESP (50) and AH (51) included, is an upper-layer header if the
  node has that protocol, and
  otherwise "unrecognized": "discard the packet and send an ICMP Parameter Problem
  message ... Code value of 1 ... Pointer field containing the offset of the
  unrecognized value within the original packet" (4).
* A first Hop-by-Hop header after a zero Payload Length, with no Jumbo option
  or with a Jumbo Payload Length of at most 65,535, is read from what arrived:
  the packet declares no valid length, and RFC 2675 3 wants Parameter Problem
  code 0 pointing at the Payload Length or at the invalid Jumbo Payload Length.
* A header that runs past the end of the packet cannot be processed. RFC 4443
  3.4: the node "MUST discard the packet and SHOULD originate an ICMPv6
  Parameter Problem message ... indicating the type and location of the
  problem", Code 0. The pointer is the protocol spec's
  (`FictionetSpec.Ip.Ipv6Error.extOverrun`): the header's Hdr Ext Len, or the
  Next Header field that named the header when not even two of its octets
  arrived. For a Fragment header cut short it is the header's first octet, as
  Linux points (`FictionetSpec.Ip.Ipv6Error.fragmentCut`).
Every extension header is at least 8 octets, so `limit + 1` steps reach a
result. -/
/- RFC text (verbatim):
RFC 8200 4.5:
  If the fragment is a whole datagram (that is, both the Fragment
  Offset field and the M flag are zero), then it does not need
  any further reassembly and should be processed as a fully
  reassembled packet (i.e., updating Next Header, adjust Payload
  Length, removing the Fragment header, etc.).  Any other
  fragments that match this packet (i.e., the same IPv6 Source
  Address, IPv6 Destination Address, and Fragment Identification)
  should be processed independently.

RFC 6946 4:
  A host that receives an IPv6 packet that includes a Fragment
  Header with the "Fragment Offset" equal to 0 and the "M" flag
  equal to 0 MUST process that packet in isolation from any other
  packets/fragments, even if such packets/fragments contain the same
  set {IPv6 Source Address, IPv6 Destination Address, Fragment
  Identification}.  A received atomic fragment should be
  "reassembled" from the contents of that sole fragment.
-/
def walk (cfg : HostConfig) (p : List UInt8) (limit : Nat) (multicastDestination : Bool) :
    Nat → Nat → Nat → Nat → Bool → Walk
  | 0, _, _, _, _ => .discard
  | fuel + 1, nh, position, field, first =>
      if nh = 59 then .noNext
      else if nh = 0 ∧ first = false then .problem 1 field false
      else if nh = 44 then
        if payloadLength6 p > 65535 then .problem 0 position false
        else if limit < position + 8 then .problem 0 position false
        else if be16 p (position + 2) / 8 = 0 ∧ byteAt p position = 0 then
          .problem 1 position false
        else if be16 p (position + 2) / 8 = 0 ∧ be16 p (position + 2) % 2 = 0 then
          walk cfg p limit multicastDestination fuel (byteAt p position) (position + 8) position false
        else .fragment position field
      else if nh = 0 ∨ nh = 60 ∨ nh = 43 then
        let length := 8 + 8 * byteAt p (position + 1)
        let missingJumbo := first && nh == 0 && v6PayloadLength p == 0 && (validJumbo6 p).isNone
        let bound := if missingJumbo then p.length else limit
        if bound < position + length then
          if bound < position + 2 then .problem 0 field false
          else .problem 0 (position + 1) false
        else if nh = 43 then
          if byteAt p (position + 3) = 0 then
            walk cfg p limit multicastDestination fuel (byteAt p position) (position + length) position false
          else .problem 0 (position + 2) false
        else
          match options cfg p multicastDestination (nh == 0) (length - 2) (position + 2) (position + length) with
          | .ok => if missingJumbo then .problem 0 4 false else
              walk cfg p limit multicastDestination fuel (byteAt p position) (position + length) position false
          | .discard => .discard
          | .problem pointer exempt => .problem 2 pointer exempt
          | .malformed pointer => .problem 0 pointer false
      else if nh = 58 ∨ cfg.upper6 nh = true then .upper nh position
      else .problem 1 field false

/- RFC text (verbatim):
RFC 8200 4:
  At the destination node, normal demultiplexing on the Next Header
  field of the IPv6 header invokes the module to process the first
  extension header, or the upper-layer header if no extension header is
  present.  The contents and semantics of each extension header
  determine whether or not to proceed to the next header.  Therefore,
  extension headers must be processed strictly in the order they appear
  in the packet; a receiver must not, for example, scan through a
  packet looking for a particular kind of extension header and process
  that header prior to processing all preceding ones.
-/
/-- The walk of a whole packet, from the IPv6 header's Next Header (offset 6). -/
def walkFrom (cfg : HostConfig) (p : List UInt8) (limit nh position field : Nat) (first : Bool) : Walk :=
  walk cfg p limit (multicast6 (destination6 p)) (limit + 1) nh position field first

/-! ## The IPv6 Fragment header (RFC 8200 4.5) -/

-- Next Header, Reserved (ignored), Fragment Offset (13 bits, 8-octet units),
-- Res (ignored), M, Identification.
/- RFC text (verbatim):
RFC 8200 4.5:
  Next Header         8-bit selector.  Identifies the initial header
                      type of the Fragmentable Part of the original
                      packet (defined below).  Uses the same values
                      as the IPv4 Protocol field [IANA-PN].
-/
def fragNext (p : List UInt8) (position : Nat) : Nat := byteAt p position
/- RFC text (verbatim):
RFC 8200 4.5:
  Fragment Offset     13-bit unsigned integer.  The offset, in
                      8-octet units, of the data following this
                      header, relative to the start of the
                      Fragmentable Part of the original packet.
-/
def fragOffset (p : List UInt8) (position : Nat) : Nat := be16 p (position + 2) / 8
/- RFC text (verbatim):
RFC 8200 4.5:
  M flag              1 = more fragments; 0 = last fragment.
-/
def fragMore (p : List UInt8) (position : Nat) : Bool := be16 p (position + 2) % 2 == 1
/- RFC text (verbatim):
RFC 8200 4.5:
  For every packet that is to be fragmented, the source node generates
  an Identification value.  The Identification must be different than
  that of any other fragmented packet sent recently* with the same
  Source Address and Destination Address.  If a Routing header is
  present, the Destination Address of concern is that of the final
  destination.
-/
def fragId (p : List UInt8) (position : Nat) : Nat := be32 p (position + 4)

/-! ## Fragments and reassembly (RFC 791 3.2, RFC 815, RFC 1122 3.3.2, RFC 8200 4.5) -/

/- RFC text (verbatim):
RFC 791 3.1:
  Fragment Offset:  13 bits

  This field indicates where in the datagram this fragment belongs.

RFC 791 3.2:
  The More Fragments flag bit (MF) is set if the datagram is not the
  last fragment.  The Fragment Offset field identifies the fragment
  location, relative to the beginning of the original unfragmented
  datagram.  Fragments are counted in units of 8 octets.  The
  fragmentation strategy is designed so than an unfragmented datagram
  has all zero fragmentation information (MF = 0, fragment offset =
  0).  If an internet datagram is fragmented, its data portion must be
  broken on 8 octet boundaries.

RFC 3168 5.3:
  ECN-capable packets MAY have the DF (Don't Fragment) bit set.
  Reassembly of a fragmented packet MUST NOT lose indications of
  congestion.  In other words, if any fragment of an IP packet to be
  reassembled has the CE codepoint set, then one of two actions MUST be
  taken:
-/
structure Fragment where
  start : Nat
  bytes : List UInt8
  more : Bool
  /-- ECN from this fragment's IP header (RFC 3168 section 5.3). -/
  ecn : Nat := 0
  /-- Fragment header's Next Header (for offset-0 IPv6 duplicate comparison, RFC 8200 4.5). -/
  nextHeader : Nat := 0
  /-- Per-Fragment headers carried by this fragment (for offset-0 IPv6 duplicate comparison). -/
  headers : List UInt8 := []
  deriving DecidableEq

/- RFC text (verbatim):
RFC 791 3.2:
  The More Fragments flag bit (MF) is set if the datagram is not the
  last fragment.  The Fragment Offset field identifies the fragment
  location, relative to the beginning of the original unfragmented
  datagram.  Fragments are counted in units of 8 octets.  The
  fragmentation strategy is designed so than an unfragmented datagram
  has all zero fragmentation information (MF = 0, fragment offset =
  0).  If an internet datagram is fragmented, its data portion must be
  broken on 8 octet boundaries.
-/
def Fragment.finish (f : Fragment) : Nat := f.start + f.bytes.length

/- RFC text (verbatim):
RFC 791 3.2:
  The More Fragments flag bit (MF) is set if the datagram is not the
  last fragment.  The Fragment Offset field identifies the fragment
  location, relative to the beginning of the original unfragmented
  datagram.  Fragments are counted in units of 8 octets.  The
  fragmentation strategy is designed so than an unfragmented datagram
  has all zero fragmentation information (MF = 0, fragment offset =
  0).  If an internet datagram is fragmented, its data portion must be
  broken on 8 octet boundaries.
-/
def Fragment.byteAt (f : Fragment) (position : Nat) : Option UInt8 :=
  if f.start ≤ position then f.bytes[position - f.start]? else none

/- RFC text (verbatim):
RFC 8200 4.5:
  It should be noted that fragments may be duplicated in the
  network.  Instead of treating these exact duplicate fragments
  as overlapping fragments, an implementation may choose to
  detect this case and drop exact duplicate fragments while
  keeping the other fragments belonging to the same packet.
-/
/- RFC text (verbatim):
RFC 8200 4.5:
  The Per-Fragment headers of the reassembled packet consists of all
  headers up to, but not including, the Fragment header of the first
  fragment packet (that is, the packet whose Fragment Offset is
  zero), with the following two changes:

RFC 8200 4.5:
  Only the value from the Offset zero fragment packet is used for
  reassembly.
-/
/-- Duplicate fragment identity excludes mutable IP-header ECN/Hop Limit
metadata, but for offset-0 fragments requires matching `nextHeader` and
unfragmentable extension headers past the 40-octet IPv6 base header.
A discarded duplicate does not contribute bytes to the reassembly. -/
def SameFragment (a b : Fragment) : Prop :=
  a.start = b.start ∧ a.bytes = b.bytes ∧ a.more = b.more ∧
  (a.start = 0 → a.nextHeader = b.nextHeader ∧ a.headers.drop 40 = b.headers.drop 40)

/- RFC text (verbatim):
RFC 5722 4:
  IPv6 nodes transmitting datagrams that need to be fragmented MUST NOT
  create overlapping fragments.  When reassembling an IPv6 datagram, if
  one or more its constituent fragments is determined to be an
  overlapping fragment, the entire datagram (and any constituent
  fragments, including those not yet received) MUST be silently
  discarded.

RFC 8200 4.5:
  o  If the first fragment does not include all headers through an
     Upper-Layer header, then that fragment should be discarded and
     an ICMP Parameter Problem, Code 3, message should be sent to
     the source of the fragment, with the Pointer field set to zero.
  o  If any of the fragments being reassembled overlap with any
     other fragments being reassembled for the same packet,
     reassembly of that packet must be abandoned and all the
     fragments that have been received for that packet must be
     discarded, and no ICMP error messages should be sent.
-/
/-- Two fragments overlap when some octet lies in both, or an empty
non-atomic fragment falls strictly inside another fragment's span (matching
`IpProtoSpec.Ipv6Overlap` and RFC 5722 section 4). -/
def Overlap (a b : Fragment) : Prop :=
  (a.start < a.finish ∧ b.start < b.finish ∧ a.start < b.finish ∧ b.start < a.finish) ∨
  (a.start = a.finish ∧ b.start < a.start ∧ a.start < b.finish) ∨
  (b.start = b.finish ∧ a.start < b.start ∧ b.start < a.finish)

/- RFC text (verbatim):
RFC 8200 4.5:
  The Fragmentable Part of the original packet is divided into
  fragments.  The lengths of the fragments must be chosen such that the
  resulting fragment packets fit within the MTU of the path to the
  packet's destination(s).  Each complete fragment, except possibly the
  last ("rightmost") one, is an integer multiple of 8 octets long.
-/
/-- RFC 791 3.2 and RFC 8200 4.5: offsets count 8-octet units, and "Each complete
fragment, except possibly the last ("rightmost") one, is an integer multiple of 8
octets long." -/
def Aligned (f : Fragment) : Prop := f.more = true → f.bytes.length % 8 = 0

/- RFC text (verbatim):
  None: this predicate describes a receiver's overlap policy.
-/
/-- Part of the fragment's range is stored, and part is still missing. -/
def Fragment.PartialOverlap (incoming : Fragment) (earlier : List Fragment) : Prop :=
  (∃ pos, incoming.start ≤ pos ∧ pos < incoming.finish ∧
    ∃ old ∈ earlier, old.start ≤ pos ∧ pos < old.finish) ∧
  (∃ pos, incoming.start ≤ pos ∧ pos < incoming.finish ∧
    ¬ ∃ old ∈ earlier, old.start ≤ pos ∧ pos < old.finish)

/- RFC text (verbatim):
RFC 791 3.2:
  If this is the first fragment (that is the fragment offset is
  zero)  this header is placed in the header buffer.  If this is the
  last fragment ( that is the more fragments field is zero) the
  total data length is computed.  If this fragment completes the
  datagram (tested by checking the bits set in the fragment block
  table), then the datagram is sent to the next step in datagram
  processing; otherwise the timer is set to the maximum of the
  current timer value and the value of the time to live field from
  this fragment; and the reassembly routine gives up control.

RFC 791 3.2:
  Procedure:

  (1)  BUFID <- source|destination|protocol|identification;
  (2)  IF FO = 0 AND MF = 0
  (3)     THEN IF buffer with BUFID is allocated
  (4)             THEN flush all reassembly for this BUFID;
  (5)          Submit datagram to next step; DONE.
  (6)     ELSE IF no buffer with BUFID is allocated
  (7)             THEN allocate reassembly resources
                       with BUFID;
                       TIMER <- TLB; TDL <- 0;
  (8)          put data from fragment into data buffer with
               BUFID from octet FO*8 to
                                   octet (TL-(IHL*4))+FO*8;
  (9)          set RCVBT bits from FO
                                  to FO+((TL-(IHL*4)+7)/8);
  (10)         IF MF = 0 THEN TDL <- TL-(IHL*4)+(FO*8)
  (11)         IF FO = 0 THEN put header in header buffer
  (12)         IF TDL # 0
  (13)          AND all RCVBT bits from 0
                                       to (TDL+7)/8 are set
  (14)            THEN TL <- TDL+(IHL*4)
  (15)                 Submit datagram to next step;
  (16)                 free all reassembly resources
                       for this BUFID; DONE.
  (17)         TIMER <- MAX(TIMER,TTL);
  (18)         give up until next fragment or timer expires;
  (19) timer expires: flush all reassembly with this BUFID; DONE.
-/
/-- RFC 791 3.2 example procedure step (10): the total data length comes from
the fragment with More Fragments clear. -/
def FinalEnd (last : Option Nat) (f : Fragment) : Option Nat :=
  if f.more then last else some f.finish

/- RFC text (verbatim):
RFC 815 3:
  8. If the hole descriptor list is now empty, the datagram is now
     complete.  Pass it on to the higher level protocol  processor
     for further handling.  Otherwise, return.

RFC 815 3:
  We  start  the algorithm when the earliest fragment of the datagram
-/
/-- RFC 815 3: the datagram is complete when no hole remains between octet 0 and
the end, in whatever order the fragments came. -/
def Complete (fragments : List Fragment) (last : Option Nat) : Prop :=
  ∃ n, last = some n ∧ ∀ position, position < n →
    ∃ f ∈ fragments, f.start ≤ position ∧ position < f.finish

/- RFC text (verbatim):
RFC 791 3.2:
  The More Fragments flag bit (MF) is set if the datagram is not the
  last fragment.  The Fragment Offset field identifies the fragment
  location, relative to the beginning of the original unfragmented
  datagram.  Fragments are counted in units of 8 octets.  The
  fragmentation strategy is designed so than an unfragmented datagram
  has all zero fragmentation information (MF = 0, fragment offset =
  0).  If an internet datagram is fragmented, its data portion must be
  broken on 8 octet boundaries.
-/
/-- A fragment agrees with an original datagram's data. -/
def Agrees (original : List UInt8) (f : Fragment) : Prop :=
  ∀ position byte, f.byteAt position = some byte → original[position]? = some byte

/- RFC text (verbatim):
RFC 791 3.2:
  In the case that two or more fragments contain the same data
  either identically or through a partial overlap, this procedure
  will use the more recently arrived copy in the data buffer and
  datagram delivered.
-/
/-- The reassembled data: `n` octets, each taken from a fragment that holds that
octet. Where IPv4 fragments overlap with different data, RFC 791's example "will
use the more recently arrived copy"; the procedure is an example, so any copy
is allowed. IPv6 fragments never overlap here, so the result is unique. -/
def Reassembles (fragments : List Fragment) (n : Nat) (output : List UInt8) : Prop :=
  output.length = n ∧
  ∀ position byte, output[position]? = some byte → ∃ f ∈ fragments, f.byteAt position = some byte

/- RFC text (verbatim):
RFC 3168 5.3:
  ECN-capable packets MAY have the DF (Don't Fragment) bit set.
  Reassembly of a fragmented packet MUST NOT lose indications of
  congestion.  In other words, if any fragment of an IP packet to be
  reassembled has the CE codepoint set, then one of two actions MUST be
  taken:

RFC 3168 5.3:
  If both actions are applicable, either MAY be chosen.  Reassembly of
  a fragmented packet MUST NOT change the ECN codepoint when all of the
  fragments carry the same codepoint.
-/
/-- The protocol's ECN rule over exactly the fragments the host retained.
Incompatible CE and Not-ECT fragments cannot yield any output codepoint. -/
def ReassemblyEcn (fragments : List Fragment) (code : Nat) : Prop :=
  FictionetSpec.Ip.EcnReassembly (fragments.map Fragment.ecn) code

/- RFC text (verbatim):
RFC 8200 4.5:
  The following rules govern reassembly:

  An original packet is reassembled only from fragment packets that
  have the same Source Address, Destination Address, and Fragment
  Identification.

RFC 8200 4.5:
  The Next Header values in the Fragment headers of different
  fragments of the same original packet may differ.  Only the value
  from the Offset zero fragment packet is used for reassembly.
-/
/-- Reassembly identity. RFC 791 3.2: "source, destination, protocol, and
identification". RFC 8200 4.5: "same Source Address, Destination Address, and
Fragment Identification"; Next Header is not part of it ("The Next Header values
... may differ"). -/
inductive Key where
  | v4 (source destination : List UInt8) (protocol identification : Nat)
  | v6 (source destination : List UInt8) (identification : Nat)
  deriving DecidableEq

/- RFC text (verbatim):
RFC 8200 4.5:
  The Per-Fragment headers of the reassembled packet consists of all
  headers up to, but not including, the Fragment header of the first
  fragment packet (that is, the packet whose Fragment Offset is
  zero), with the following two changes:

RFC 1122 3.3.2:
  The tricky part of reassembly is the bookkeeping to
  determine when all bytes of the datagram have been
  reassembled.  We recommend Clark's algorithm [IP:10] that
  requires no additional data space for the bookkeeping.
  However, note that, contrary to [IP:10], the first
  fragment header needs to be saved for inclusion in a
  possible ICMP Time Exceeded (Reassembly Timeout) message.
-/
/-- What the offset-zero fragment brings.
* `header`: RFC 791 3.2 step (11) keeps the first fragment's header. RFC 8200
  4.5 keeps "all headers up to, but not including, the Fragment header of the
  first fragment packet", with the last Next Header changed to the Fragment
  header's Next Header.
* `invoking` and `reportable`: RFC 1122 3.3.2 keeps "the first fragment header
  ... for inclusion in a possible ICMP Time Exceeded (Reassembly Timeout)
  message"; `reportable` records whether 3.2.2 or RFC 4443 2.4(e) allow an
  error about that fragment. -/
structure Zero where
  header : List UInt8
  nextHeaderField : Nat
  nextHeader : Nat
  invoking : List UInt8
  reportable : Bool
  /-- Link broadcast or multicast of the offset-zero fragment, retained for
  errors after reassembly (RFC 1122 3.2.2; RFC 4443 2.4(e)). -/
  linkGroup : Bool

/- RFC text (verbatim):
RFC 791 3.2:
  An Example Reassembly Procedure

  For each datagram the buffer identifier is computed as the
  concatenation of the source, destination, protocol, and
  identification fields.  If this is a whole datagram (that is both
  the fragment offset and the more fragments  fields are zero), then
  any reassembly resources associated with this buffer identifier
  are released and the datagram is forwarded to the next step in
  datagram processing.

RFC 815 3:
  We  start  the algorithm when the earliest fragment of the datagram
-/
/-- One datagram in reassembly. `first` is when its first fragment arrived;
`deadline` is when its timeout runs out, set when it starts from the timeout
configured then (`first + timeout`), so a timeout set later applies only to
reassemblies that start after it. `abandoned` marks an IPv6 packet given up after an
overlap: RFC 5722 4 discards "the entire datagram (and any constituent
fragments, including those not yet received)". -/
structure Reassembly where
  first : Nat
  deadline : Nat
  fragments : List Fragment
  last : Option Nat
  zero : Option Zero
  abandoned : Bool

/- RFC text (verbatim):
RFC 8200 4.5:
  o  If insufficient fragments are received to complete reassembly
     of a packet within 60 seconds of the reception of the first-
     arriving fragment of that packet, reassembly of that packet
     must be abandoned and all the fragments that have been received
     for that packet must be discarded.  If the first fragment
     (i.e., the one with a Fragment Offset of zero) has been
     received, an ICMP Time Exceeded -- Fragment Reassembly Time
     Exceeded message should be sent to the source of that fragment.

RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).
-/
/-- RFC 1122 3.3.2 for IPv4 (a fixed configured value). RFC 8200 4.5 for IPv6:
abandon "within 60 seconds of the reception of the first-arriving fragment". -/
def timeout (cfg : HostConfig) : Key → Nat
  | .v4 .. => cfg.timeout4
  | .v6 .. => 60000

/- RFC text (verbatim):
RFC 815 3:
  We  start  the algorithm when the earliest fragment of the datagram

RFC 791 3.2:
  If this is the first fragment (that is the fragment offset is
  zero)  this header is placed in the header buffer.  If this is the
  last fragment ( that is the more fragments field is zero) the
  total data length is computed.  If this fragment completes the
  datagram (tested by checking the bits set in the fragment block
  table), then the datagram is sent to the next step in datagram
  processing; otherwise the timer is set to the maximum of the
  current timer value and the value of the time to live field from
  this fragment; and the reassembly routine gives up control.
-/
/-- Complete, with the offset-zero header in hand. -/
def Finished (r : Reassembly) (n : Nat) (z : Zero) : Prop :=
  r.last = some n ∧ Complete r.fragments r.last ∧ r.zero = some z

/- RFC text (verbatim):
RFC 8200 4.5:
  The Payload Length of the reassembled packet is computed from
  the length of the Per-Fragment headers and the length and
  offset of the last fragment.  For example, a formula for
  computing the Payload Length of the reassembled original packet
  is:
-/
/-- How far the fragments held reach into the Fragmentable Part. -/
def Reassembly.reach (r : Reassembly) : Nat :=
  (r.fragments.map Fragment.finish).foldr max 0

/- RFC text (verbatim):
RFC 8200 4.5:
  o  If the length and offset of a fragment are such that the
     Payload Length of the packet reassembled from that fragment
     would exceed 65,535 octets, then that fragment must be
     discarded and an ICMP Parameter Problem, Code 0, message should
     be sent to the source of the fragment, pointing to the Fragment
     Offset field of the fragment packet.

RFC 8200 4.5:
  The Payload Length of the reassembled packet is computed from
  the length of the Per-Fragment headers and the length and
  offset of the last fragment.  For example, a formula for
  computing the Payload Length of the reassembled original packet
  is:

RFC 8200 4.5:
  The number and content of the headers preceding the Fragment
  header of different fragments of the same original packet may
  differ.  Whatever headers are present, preceding the Fragment
  header in each fragment packet, are processed when the packets
  arrive, prior to queueing the fragments for reassembly.  Only
  those headers in the Offset zero fragment packet are retained in
  the reassembled packet.
-/
/-- RFC 8200 4.5: "If the length and offset of a fragment are such that the
Payload Length of the packet reassembled from that fragment would exceed
65,535 octets, then that fragment must be discarded". The reassembled
packet's Payload Length is "computed from the length of the Per-Fragment
headers and the length and offset of the last fragment", and its Per-Fragment
headers are the offset-zero fragment's ("Only those headers in the Offset zero
fragment packet are retained in the reassembled packet"). So once that
fragment is held the length is known to pass 65,535 as soon as its extension
headers (its header less the 40-octet IPv6 header) and the furthest end held
do. Before it is held, a fragment's own headers say nothing (they "may
differ"), and only its offset and length count (`Queueable`). -/
def Reassembly.TooLong (r : Reassembly) : Prop :=
  ∃ z, r.zero = some z ∧ 65535 < z.header.length - 40 + r.reach

/-! ## ICMP acceptance -/

/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary record (an ICMP message with its IP fields), no RFC rule).
-/
/-- An ICMP or ICMPv6 message with the IP fields its checks need. -/
abbrev Control := StackBoundary.Control

namespace Control
export StackBoundary.Control (mk)
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev ipv6 (c : Control) := StackBoundary.Control.ipv6 c
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev source (c : Control) := StackBoundary.Control.source c
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev destination (c : Control) := StackBoundary.Control.destination c
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev hopLimit (c : Control) := StackBoundary.Control.hopLimit c
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev fragmentHeader (c : Control) := StackBoundary.Control.fragmentHeader c
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev header (c : Control) := StackBoundary.Control.header c
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev specDest (c : Control) := StackBoundary.Control.specDest c
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev bytes (c : Control) := StackBoundary.Control.bytes c
end Control

-- RFC 4443 2.3: the ICMPv6 checksum covers the IPv6 pseudo header (RFC 8200 8.1).
-- RFC 792: the ICMP checksum covers the message.
/- RFC text (verbatim):
RFC 4443 2.3:
  The checksum is the 16-bit one's complement of the one's complement
  sum of the entire ICMPv6 message, starting with the ICMPv6 message
  type field, and prepended with a "pseudo-header" of IPv6 header
  fields, as specified in [IPv6, Section 8.1].  The Next Header value
  used in the pseudo-header is 58.  (The inclusion of a pseudo-header
  in the ICMPv6 checksum is a change from IPv4; see [IPv6] for the
  rationale for this change.)

RFC 792 Destination Unreachable Message:
  Checksum

  The checksum is the 16-bit ones's complement of the one's
  complement sum of the ICMP message starting with the ICMP Type.
  For computing the checksum , the checksum field should be zero.
  This checksum may be replaced in the future.
-/
def Control.checksumBytes (c : Control) : List UInt8 :=
  if c.ipv6 then c.source ++ c.destination ++ natBytes 4 c.bytes.length ++
    [0, 0, 0, 58] ++ c.bytes else c.bytes

/- RFC text (verbatim):
RFC 4443 2.3:
  The checksum is the 16-bit one's complement of the one's complement
  sum of the entire ICMPv6 message, starting with the ICMPv6 message
  type field, and prepended with a "pseudo-header" of IPv6 header
  fields, as specified in [IPv6, Section 8.1].  The Next Header value
  used in the pseudo-header is 58.  (The inclusion of a pseudo-header
  in the ICMPv6 checksum is a change from IPv4; see [IPv6] for the
  rationale for this change.)

RFC 792 Destination Unreachable Message:
  Checksum

  The checksum is the 16-bit ones's complement of the one's
  complement sum of the ICMP message starting with the ICMP Type.
  For computing the checksum , the checksum field should be zero.
  This checksum may be replaced in the future.
-/
def ValidChecksum (c : Control) : Prop := ChecksumVerifies c.checksumBytes

/- RFC text (verbatim):
RFC 1122 3.2.2:
  If an ICMP message of unknown type is received, it MUST be
  silently discarded.

RFC 6633 3:
  If a Source Quench message is received, the IP layer MAY silently
  discard it.

RFC 6633 8:
  Hosts, security gateways, and firewalls MUST silently discard
  received ICMP Source Quench packets and SHOULD log such drops as a
  security fault with at least minimal details (IP Source Address, IP
  Destination Address, ICMP message type, and date/time the packet was
  seen).

RFC 1122 3.2.2.7:
  A host SHOULD NOT implement these messages.

RFC 1122 3.2.2.1:
  A Destination Unreachable message that is received MUST be
  reported to the transport layer.  The transport layer SHOULD
  use the information appropriately; for example, see Sections
  4.1.3.3, 4.2.3.9, and 4.2.4 below.  A transport protocol
  that has its own mechanism for notifying the sender that a
  port is unreachable (e.g., TCP, which sends RST segments)
  MUST nevertheless accept an ICMP Port Unreachable for the
  same purpose.

RFC 1122 3.2.2:
  In those cases where the Internet layer is required to pass an
  ICMP error message to the transport layer, the IP protocol
  number MUST be extracted from the original header and used to
  select the appropriate transport protocol entity to handle the
  error.

RFC 4443 2.4:
  (a) If an ICMPv6 error message of unknown type is received at its
      destination, it MUST be passed to the upper-layer process that
      originated the packet that caused the error, where this can be
      identified (see Section 2.4, (d)).

RFC 4443 2.4:
  (b) If an ICMPv6 informational message of unknown type is received,
      it MUST be silently discarded.
-/
/-- ICMP messages the host's own ICMP processing accepts.
IPv4 (RFC 1122 3.2.2): "If an ICMP message of unknown type is received, it MUST
be silently discarded." Source Quench (4) is discarded too: RFC 6633 3 updates
RFC 1122 3.2.2.3 ("the IP layer MAY silently discard it", RFC 6633 3), and RFC 6633 8 makes
it required: "Hosts, security gateways, and firewalls MUST silently discard
received ICMP Source Quench packets". The known types are the errors 3, 5, 11 and 12, Echo
(0, 8), Timestamp (13, 14) and Address Mask (17, 18). Information Request and
Reply (15, 16) are not known: "A host SHOULD NOT implement these messages"
(3.2.2.7). Every code of a known type goes up: Destination Unreachable codes 6-12
and Parameter Problem code 1 are defined in 3.2.2.1 and 3.2.2.5, and errors "MUST
be reported to the transport layer". An error must carry the original IP header,
since "the IP protocol number MUST be extracted from the original header", so it
holds at least 8 + 20 octets.
IPv6 (RFC 4443 2.4): "If an ICMPv6 error message of unknown type is received at
its destination, it MUST be passed to the upper-layer process", so every type
below 128 goes up if it holds the 40-octet invoking IPv6 header (2.4(d)). "If an
ICMPv6 informational message of unknown type is received, it MUST be silently
discarded" (RFC 4443 2.4): Echo (128, 129) and the MLD messages are known here (Multicast
Listener Query 130, Report 131 and Done 132, RFC 2710 3; Version 2 Report 143,
RFC 3810 4). Neighbor Discovery goes to the link service. -/
/- RFC text (verbatim):
RFC 6980 5:
  Nodes MUST silently ignore the following Neighbor Discovery and
  SEcure Neighbor Discovery messages if the packets carrying them
  include an IPv6 Fragmentation Header:

  o  Neighbor Solicitation

  o  Neighbor Advertisement

  o  Router Solicitation

  o  Router Advertisement

  o  Redirect

  o  Certification Path Solicitation
-/
def ValidIcmp (c : Control) : Prop :=
  ValidChecksum c ∧ 8 ≤ c.bytes.length ∧
  let kind := byteAt c.bytes 0
  if c.ipv6 then
    (c.fragmentHeader = true → FictionetSpec.Ip.icmp6NdNoFragmentType kind = false) ∧
    (kind < 128 ∨ kind = 128 ∨ kind = 129 ∨
     kind = 130 ∨ kind = 131 ∨ kind = 132 ∨ kind = 143 ∨
     (c.fragmentHeader = false ∧ FictionetSpec.Ip.icmp6NdNoFragmentType kind = true))
  else
    (icmpError4 kind = true ∧ kind ≠ 4) ∨ kind = 0 ∨ kind = 8 ∨
    ((kind = 13 ∨ kind = 14) ∧ 20 ≤ c.bytes.length) ∨
    ((kind = 17 ∨ kind = 18) ∧ 12 ≤ c.bytes.length)

/-- Whether the IPv6 packet `p` includes a Fragment extension header (including
an atomic fragment; RFC 6980 section 5). -/
def hasFragmentHeader6 (p : List UInt8) : Bool :=
  FictionetSpec.Ip.chainHasFragment (FictionetSpec.Ip.v6NextHeader p) (FictionetSpec.Ip.v6Payload p)

/-! ## ICMP error reports -/

/- RFC text (verbatim):
RFC 1122 3.2.2:
  Every ICMP error message includes the Internet header and at
  least the first 8 data octets of the datagram that triggered
  the error; more than 8 octets MAY be sent; this header and data
  MUST be unchanged from the received datagram.
-/
/-- An ICMP error due to the source of `invoking`. -/
structure Report where
  ipv6 : Bool
  kind : Nat
  code : Nat
  pointer : Nat
  invoking : List UInt8

/- RFC text (verbatim):
RFC 1122 3.2.2:
  An ICMP error message MUST NOT be sent as the result of
  receiving:

RFC 1122 3.2.2:
  *    a non-initial fragment, or

  *    a datagram whose source address does not define a single
       host -- e.g., a zero address, a loopback address, a
       broadcast address, a multicast address, or a Class E
       address.
-/
/-- RFC 1122 3.2.2: "An ICMP error message MUST NOT be sent as the result of
receiving:" an ICMP error message, or a datagram destined to an IP broadcast or IP
multicast address, or a datagram sent as a link-layer broadcast or a link-layer
multicast, or a non-initial fragment, or a datagram whose source address does
not define a single host. RFC 1122 names only the link-layer broadcast; the
link-layer multicast follows Linux (`__icmp_send` sends no error when
`pkt_type != PACKET_HOST`), and RFC 1812 4.3.2.7 asks the same of a router: no
ICMP error about a packet sent as a link-layer broadcast or multicast. `link` is
the actual link classification.

`d` is the datagram trimmed to its total length, so `d.length ≤ v4Ihl d * 4`
is an ICMP message with no octets (native `message.is_empty()`). No error goes
about such a message, nor about one whose type `linuxIcmpError4` holds of, as
in Linux; see `linuxIcmpError4`. -/
def mayReport4 (cfg : HostConfig) (d : List UInt8) (link : LinkCast) : Bool :=
  !(v4Protocol d == 1 && (d.length ≤ v4Ihl d * 4 || linuxIcmpError4 (byteAt d (v4Ihl d * 4)))) &&
  !broadcastTo4 cfg (destination4 d) &&
  !multicast4 (destination4 d) && link == .unicast && v4FragmentOffset d == 0 &&
  singleHost4 cfg (source4 d)

/- RFC text (verbatim):
RFC 4443 2.4:
  (e) An ICMPv6 error message MUST NOT be originated as a result of
      receiving the following:
-/
def icmpErrorAt (p : List UInt8) : Walk → Bool
  | .upper protocol position => protocol == 58 && (byteAt p position < 128 || byteAt p position == 137)
  | _ => false

/- RFC text (verbatim):
RFC 4443 2.4:
  (d) In cases where the internet-layer protocol is required to pass an
      ICMPv6 error message to the upper-layer process, the upper-layer
      protocol type is extracted from the original packet (contained in
      the body of the ICMPv6 error message) and used to select the
      appropriate upper-layer process to handle the error.

RFC 4443 2.4:
  (e) An ICMPv6 error message MUST NOT be originated as a result of
      receiving the following:
-/
/-- A structural header-chain walk. This deliberately does not apply option or
routing-header receive checks: an earlier bad option does not permit an error
in response to an ICMPv6 error hidden later in the same header chain. The
result is also used on truncated quotations (RFC 4443 2.4(d)). AH can be
skipped by its length; ESP is encrypted and cannot be inspected. An AH of a
length RFC 4302 2.2 does not allow in IPv6 ends the walk, unless `pastOddAh`. -/
def quotedUpperBy (pastOddAh : Bool) : Nat → List UInt8 → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | fuel + 1, p, nh, pos =>
      if nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 51 then
        if pos + 2 ≤ p.length then
          let n := if nh = 51 then 4 * (byteAt p (pos + 1) + 2)
            else 8 * (byteAt p (pos + 1) + 1)
          if pastOddAh = false ∧ nh = 51 ∧ (n < 12 ∨ n % 8 ≠ 0) then none
          else if pos + n ≤ p.length then quotedUpperBy pastOddAh fuel p (byteAt p pos) (pos + n) else none
        else none
      else if nh = 44 then
        if pos + 8 ≤ p.length ∧ be16 p (pos + 2) / 8 = 0 then
          quotedUpperBy pastOddAh fuel p (byteAt p pos) (pos + 8)
        else none
      else if nh = 50 ∨ nh = 59 then none
      else some (nh, pos)

/- RFC text (verbatim):
RFC 4443 2.4:
  (d) In cases where the internet-layer protocol is required to pass an
      ICMPv6 error message to the upper-layer process, the upper-layer
      protocol type is extracted from the original packet (contained in
      the body of the ICMPv6 error message) and used to select the
      appropriate upper-layer process to handle the error.
-/
/-- `quotedUpperBy` for a quotation. -/
def quotedUpper : Nat → List UInt8 → Nat → Nat → Option (Nat × Nat) := quotedUpperBy false

/- RFC text (verbatim):
RFC 4443 2.4:
  (e) An ICMPv6 error message MUST NOT be originated as a result of
      receiving the following:
-/
/-- The packet is an ICMPv6 error or Redirect, seen through its extension
headers and, for a first fragment, into the fragment. An Authentication Header
of any length is stepped over, as in Linux's `is_ineligible`. -/
def icmpErrorPacket (_cfg : HostConfig) (p : List UInt8) (limit : Nat) : Bool :=
  match quotedUpperBy true limit (p.take limit) (byteAt p 6) 40 with
  | some (nh, pos) => nh == 58 && pos < limit && (byteAt p pos < 128 || byteAt p pos == 137)
  | none => false

/- RFC text (verbatim):
RFC 2675 3:
  Nodes that understand the Jumbo Payload option are required to detect
  a number of possible format errors, and if the erroneous packet was
  not destined to a multicast address, report the error by sending an
  ICMP Parameter Problem message [ICMPv6] to the packet's source.   The
  following list of errors specifies the values to be used in the Code
  and Pointer fields of the Parameter Problem message:

RFC 2675 3:
  Higher-layer protocols that use the IPv6 Payload Length field to
  compute the value of the Upper-Layer Packet Length field in the
  checksum pseudo-header described in [IPv6, Section 8.1] must instead
  use the Jumbo Payload Length field for that computation, for packets
  that carry the Jumbo Payload option.

RFC 2675 3:
  If a node that understands the Jumbo Payload option receives a packet
  whose IPv6 header carries a Payload Length of zero and a Next Header
  value of zero (meaning that a Hop-by-Hop Options header follows), and
  whose link-layer framing indicates the presence of octets beyond the
  IPv6 header, the node must proceed to process the Hop-by-Hop Options
  header in order to determine the actual length of the payload from
  the Jumbo Payload option.
-/
/-- With a zero base length and no valid Jumbo field (none, or one of at most
65,535), there is no declared payload bound. Preserve the received packet while diagnosing its Hop-by-Hop header
(RFC 2675 section 3), including the offending option and any ICMP error that
forbids a response (RFC 4443 sections 2.4(c), 2.4(e) and 3.4). -/
def errorLimit6 (p : List UInt8) (limit : Nat) : Nat :=
  if v6PayloadLength p = 0 ∧ byteAt p 6 = 0 ∧ validJumbo6 p = none then p.length else limit

/- RFC text (verbatim):
RFC 4443 2.4:
  (e) An ICMPv6 error message MUST NOT be originated as a result of
      receiving the following:

RFC 4443 2.4:
  (e.1) An ICMPv6 error message.

RFC 4443 2.4:
  (e.3) A packet destined to an IPv6 multicast address.  (There are
        two exceptions to this rule: (1) the Packet Too Big Message
        (Section 3.2) to allow Path MTU discovery to work for IPv6
        multicast, and (2) the Parameter Problem Message, Code 2
        (Section 3.4) reporting an unrecognized IPv6 option (see
        Section 4.2 of [IPv6]) that has the Option Type highest-
        order two bits set to 10).

RFC 4443 2.4:
  (e.6) A packet whose source address does not uniquely identify a
        single node -- e.g., the IPv6 Unspecified Address, an IPv6
        multicast address, or an address known by the ICMP message
        originator to be an IPv6 anycast address.
-/
/- RFC text (verbatim):
RFC 4291 2.7:
  Nodes must not originate a packet to a multicast address whose scop
  field contains the reserved value 0; if such a packet is received, it
  must be silently dropped.
-/
/-- RFC 4443 2.4(e) and RFC 4291 2.7: no error about an ICMPv6 error or
Redirect, a scope-0 multicast destination (even under an option-10 exception),
a multicast destination or link-group packet except the specified exceptions,
or a source that does not identify a single node. -/
def mayReport6 (cfg : HostConfig) (p : List UInt8) (limit : Nat) (linkMulticast exempt : Bool) : Bool :=
  !icmpErrorPacket cfg p (errorLimit6 p limit) &&
  !(multicast6 (destination6 p) && byteAt (destination6 p) 1 % 16 == 0) &&
  (exempt || (!multicast6 (destination6 p) && !linkMulticast)) &&
  !unspecified6 (source6 p) && !loopback6 (source6 p) && !multicast6 (source6 p) && !cfg.anycast6 (source6 p)

/- RFC text (verbatim):
RFC 792 Parameter Problem Message:
  Description

  If the gateway or host processing a datagram finds a problem with
  the header parameters such that it cannot complete processing the
  datagram it must discard the datagram.  One potential source of
  such a problem is with incorrect arguments in an option.  The
  gateway or host may also notify the source host via the parameter
  problem message.  This message is only sent if the error caused
  the datagram to be discarded.
-/
def problem4 (d : List UInt8) (pointer : Nat) : Report :=
  { ipv6 := false, kind := 12, code := 0, pointer := pointer, invoking := d }

/- RFC text (verbatim):
RFC 1122 3.2.2.1:
  12 = host unreachable for type of service

  A host SHOULD generate Destination Unreachable messages with
  code:

RFC 1122 3.2.2.1:
  2    (Protocol Unreachable), when the designated transport
       protocol is not supported; or
-/
/-- RFC 1122 3.2.2.1: "A host SHOULD generate Destination Unreachable messages
with code: 2 (Protocol Unreachable), when the designated transport protocol is
not supported". -/
def unreachable4 (d : List UInt8) : Report :=
  { ipv6 := false, kind := 3, code := 2, pointer := 0, invoking := d }

/- RFC text (verbatim):
RFC 1122 3.3.5:
  If a host receives a datagram with an incomplete source route
  but does not forward it for some reason, the host SHOULD return
  an ICMP Destination Unreachable (code 5, Source Route Failed)
  message, unless the datagram was itself an ICMP error message.
-/
/-- RFC 1122 3.3.5: "the host SHOULD return an ICMP Destination Unreachable
(code 5, Source Route Failed) message". -/
def routeFailed4 (d : List UInt8) : Report :=
  { ipv6 := false, kind := 3, code := 5, pointer := 0, invoking := d }

/- RFC text (verbatim):
RFC 4443 3.4:
  The pointer will point beyond the end of the ICMPv6
  packet if the field in error is beyond what can fit
  in the maximum size of an ICMPv6 error message.
-/
/-- RFC 4443 3.4: a Parameter Problem of `code`. The Pointer is a 32-bit field
of the message ("will point beyond the end of the ICMPv6 packet if the field
in error is beyond what can fit", RFC 4443 3.4), so the report keeps `pointer % 2 ^ 32`,
the value `errorMessage` writes; a walk pointer reaches 2 ^ 32 only past
octet 2 ^ 32 of a Jumbo packet (RFC 2675). -/
def problem6 (p : List UInt8) (limit code pointer : Nat) : Report :=
  { ipv6 := true, kind := 4, code := code, pointer := pointer % 2 ^ 32,
    invoking := p.take (errorLimit6 p limit) }

/- RFC text (verbatim):
RFC 8200 4.5:
  o  If insufficient fragments are received to complete reassembly
     of a packet within 60 seconds of the reception of the first-
     arriving fragment of that packet, reassembly of that packet
     must be abandoned and all the fragments that have been received
     for that packet must be discarded.  If the first fragment
     (i.e., the one with a Fragment Offset of zero) has been
     received, an ICMP Time Exceeded -- Fragment Reassembly Time
     Exceeded message should be sent to the source of that fragment.
-/
/-- RFC 1122 3.3.2 (ICMP Time Exceeded) and RFC 8200 4.5 ("ICMP Time Exceeded --
Fragment Reassembly Time Exceeded"): type 11 / type 3, code 1. -/
def timeExceeded (k : Key) (z : Zero) : Report :=
  match k with
  | .v4 .. => { ipv6 := false, kind := 11, code := 1, pointer := 0, invoking := z.invoking }
  | .v6 .. => { ipv6 := true, kind := 3, code := 1, pointer := 0, invoking := z.invoking }

/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary record (a datagram for an upper layer), no RFC rule).
-/
/-- A datagram for an upper layer. `header` holds the received IPv4 header with
its options (RFC 1122 3.2.1.8: options "MUST be passed to the transport layer";
3.2.1.6: received TOS SHOULD be passed up), or every IPv6 header before the
upper-layer header. -/
abbrev Delivery := StackBoundary.IpDelivery

namespace Delivery
export StackBoundary.IpDelivery (mk)
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev ipv6 (d : Delivery) := StackBoundary.IpDelivery.ipv6 d
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev source (d : Delivery) := StackBoundary.IpDelivery.source d
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev destination (d : Delivery) := StackBoundary.IpDelivery.destination d
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev protocol (d : Delivery) := StackBoundary.IpDelivery.protocol d
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev header (d : Delivery) := StackBoundary.IpDelivery.header d
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev specDest (d : Delivery) := StackBoundary.IpDelivery.specDest d
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev payload (d : Delivery) := StackBoundary.IpDelivery.payload d
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev invoking (d : Delivery) := StackBoundary.IpDelivery.invoking d
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev reportable (d : Delivery) := StackBoundary.IpDelivery.reportable d
end Delivery

/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary record (a send request), no RFC rule).
-/
/-- A datagram to send. RFC 1122 3.4: SEND(src, dst, prot, TOS, TTL, BufPTR,
len, Id, DF, opt), and the interface "MUST provide full access to all the
mechanisms of the IP layer, including options, Type-of-Service, and
Time-to-Live" (3.2.1.6, 3.2.1.7, 3.2.1.8). "Passing an Id parameter is
optional", so the IP layer picks the Identification (`FreshId`). `dfMode`
selects DF; IPv6 has no such flag and ignores it. IPv4 permits source fragmentation
when DF is clear; IPv6 source fragmentation is a separate permitted choice.
The source is required: a transport without one asks
GET_SRCADDR first (`Message.sourceFor`, RFC 1122 3.3.4.3). -/
abbrev Send := StackBoundary.IpSend

namespace Send
export StackBoundary.IpSend (mk)
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev ipv6 (r : Send) := StackBoundary.IpSend.ipv6 r
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev source (r : Send) := StackBoundary.IpSend.source r
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev destination (r : Send) := StackBoundary.IpSend.destination r
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev protocol (r : Send) := StackBoundary.IpSend.protocol r
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev tos (r : Send) := StackBoundary.IpSend.tos r
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev hopLimit (r : Send) := StackBoundary.IpSend.hopLimit r
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev dfMode (r : Send) := StackBoundary.IpSend.dfMode r
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev dontFragment (r : Send) := StackBoundary.IpSend.dontFragment r
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev options (r : Send) := StackBoundary.IpSend.options r
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev payload (r : Send) := StackBoundary.IpSend.payload r
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev receiverLimit (r : Send) := StackBoundary.IpSend.receiverLimit r
/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
abbrev initializing (r : Send) := StackBoundary.IpSend.initializing r
end Send

/- RFC text (verbatim):
  None: this definition states no RFC rule (sum of the ICMP and ICMPv6 message types, no RFC rule).
-/
inductive IcmpMessage where
  | v4 (message : Icmp4Message)
  | v6 (message : Icmp6Message)
  deriving DecidableEq

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  For most purposes, a datagram addressed to a broadcast or
  multicast destination is processed as if it had been
  addressed to one of the host's IP addresses; we use the term
  "specific-destination address" for the equivalent local IP
  address of the host.  The specific-destination address is
  defined to be the destination address in the IP header
  unless the header contains a broadcast or multicast address,
  in which case the specific-destination is an IP address
  assigned to the physical interface on which the datagram
  arrived.
-/
/- RFC text (verbatim):
RFC 3542 6.2:
  When the in6_pktinfo structure is returned as ancillary data by
  recvmsg(), the ipi6_addr member contains the destination IPv6 address
  from the received packet.

RFC 8200 8.1:
  o  If the IPv6 packet contains a Routing header, the Destination
     Address used in the pseudo-header is that of the final
     destination.  At the originating node, that address will be in
     the last element of the Routing header; at the recipient(s), that
     address will be in the Destination Address field of the IPv6
     header.
-/
/-- The specific-destination address of a received datagram. For IPv4 it is
RFC 1122 3.2.1.3's: "defined to be the destination address in the IP header
unless the header contains a broadcast or multicast address, in which case the
specific-destination is an IP address assigned to the physical interface on
which the datagram arrived." Any of the interface's addresses is allowed. A
host with no address yet (one still learning it) has none to give. RFC 1122
defines the term for IPv4 only, and no RFC defines it for IPv6. For IPv6 it is
the destination in the IPv6 header, multicast groups included: the address
RFC 3542 6.2 gives an application ("the destination IPv6 address from the
received packet"), and the one the recipient's upper-layer checksum covers
(RFC 8200 8.1). `rfc/udp`'s `SpecificDestinationValid` reads it
the same way. -/
def SpecDest (cfg : HostConfig) (ipv6 : Bool) (destination : List UInt8)
    (spec : Option (List UInt8)) : Prop :=
  if ipv6 then spec = some destination
  else if (broadcastTo4 cfg destination || multicast4 destination) = true then
    (∀ a, spec = some a → cfg.local4 a = true) ∧ (spec = none → ∀ a, cfg.local4 a = false)
  else spec = some destination

/- RFC text (verbatim):
RFC 791 3.1:
  A recorded route is composed of a series of internet addresses.
  Each internet address is 32 bits or 4 octets.  If the pointer is
  greater than the length, the recorded route data area is full.
  The originating host must compose this option with a large
  enough route data area to hold all the address expected.  The
  size of the option does not change due to adding addresses.  The
  intitial contents of the route data area must be zero.

RFC 791 3.1:
  The Timestamp is a right-justified, 32-bit timestamp in
  milliseconds since midnight UT.  If the time is not available in
  milliseconds or cannot be provided with respect to midnight UT
  then any time may be inserted as a timestamp provided the high
  order bit of the timestamp field is set to one to indicate the
  use of a non-standard value.

RFC 791 3.1:
  If there is some room but not enough room for a full timestamp
  to be inserted, or the overflow count itself overflows, the
  original datagram is considered to be in error and is discarded.
  In either case an ICMP parameter problem message may be sent to
  the source host [3].
-/
/-- RFC 791 3.1: update one Record Route or Timestamp option at the host.
The monotonic clock is not UTC, so the permitted nonstandard timestamp has
its high bit set. Pre-specified timestamp addresses are updated only on a
match; full timestamp areas increment the overflow field. -/
def reflectOption4 (now : Nat) (source o : List UInt8) : List UInt8 :=
  let ptr := byteAt o 2
  let len := byteAt o 1
  if byteAt o 0 = 7 then
    if ptr + 3 ≤ len then
      overwrite (overwrite o (ptr - 1) source) 2 [UInt8.ofNat (ptr + 4)]
    else o
  else if byteAt o 0 = 68 then
    let flag := byteAt o 3 % 16
    let overflow := byteAt o 3 / 16
    let stamp := natBytes 4 (2 ^ 31 + now % 2 ^ 31)
    if len < ptr then
      if overflow < 15 then overwrite o 3 [UInt8.ofNat ((overflow + 1) * 16 + flag)] else o
    else if flag = 0 ∧ ptr + 3 ≤ len then
      overwrite (overwrite o (ptr - 1) stamp) 2 [UInt8.ofNat (ptr + 4)]
    else if flag = 1 ∧ ptr + 7 ≤ len then
      overwrite (overwrite o (ptr - 1) (source ++ stamp)) 2 [UInt8.ofNat (ptr + 8)]
    else if flag = 3 ∧ ptr + 7 ≤ len ∧ slice o (ptr - 1) (ptr + 3 - (ptr - 1)) = source then
      overwrite (overwrite o (ptr + 3) stamp) 2 [UInt8.ofNat (ptr + 8)]
    else o
  else o

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  o    The originating host MUST record a timestamp in a
       Timestamp option whose Internet address fields are
       not pre-specified or whose first pre-specified
       address is the host's interface address.
  o    The destination host MUST (if possible) add the
       current timestamp to a Timestamp option before
       passing the option to the transport layer or to
       ICMP for processing.
-/
/-- An IPv4 options area with Timestamp options stamped by this host
(`reflectOption4`) at time `now`, every octet otherwise kept. `me` is the
host's address on the interface; with none, only flag 0 options, which record
no address, can be stamped. With `fresh`, only options in which nothing is
recorded yet (pointer 5) are stamped. No Operation is one octet, and End of
Option List ends the options. -/
def stampArea (now : Nat) (me : Option (List UInt8)) (fresh : Bool) :
    Nat → List UInt8 → List UInt8
  | _, [] => []
  | 0, l => l
  | fuel + 1, kind :: rest =>
      if kind.toNat = 0 then kind :: rest
      else if kind.toNat = 1 then kind :: stampArea now me fresh fuel rest
      else match rest with
        | [] => [kind]
        | length :: data =>
            let o := kind :: length :: data.take (length.toNat - 2)
            (if kind.toNat = 68 ∧ (me.isSome ∨ byteAt o 3 % 16 = 0) ∧
                (fresh = false ∨ byteAt o 2 = 5) then
               reflectOption4 now (me.getD []) o
             else o) ++
              stampArea now me fresh fuel (data.drop (length.toNat - 2))

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  o    The originating host MUST record a timestamp in a
       Timestamp option whose Internet address fields are
       not pre-specified or whose first pre-specified
       address is the host's interface address.
  o    The destination host MUST (if possible) add the
       current timestamp to a Timestamp option before
       passing the option to the transport layer or to
       ICMP for processing.
-/
/-- A received IPv4 header as the destination passes it on. RFC 1122
3.2.1.8(e): "The destination host MUST (if possible) add the current
timestamp to a Timestamp option before passing the option to the transport
layer or to ICMP for processing." Every Timestamp option is stamped at `now`
with the specific destination `me` as this host's address (`stampArea`). A
full area increments the overflow count; one whose count is already 15 never
gets here, since `optionFault` rejects it (RFC 791 3.1). The time is the permitted
nonstandard value with its high bit set (RFC 791 3.1;
`FictionetSpec.Ip.TimestampValue none`). -/
def stampHeader4 (now : Nat) (me : Option (List UInt8)) (h : List UInt8) : List UInt8 :=
  h.take 20 ++ stampArea now me false h.length (h.drop 20)

/- RFC text (verbatim):
RFC 791 3.2:
  Fragmentation and Reassembly.

  The internet identification field (ID) is used together with the
  source and destination address, and the protocol fields, to identify
  datagram fragments for reassembly.
-/
def key4 (p : List UInt8) : Key :=
  .v4 (source4 p) (destination4 p) (v4Protocol p) (v4Identification p)

/- RFC text (verbatim):
RFC 791 3.1:
  Fragment Offset:  13 bits

  This field indicates where in the datagram this fragment belongs.
-/
def piece4 (p : List UInt8) : Fragment :=
  { start := 8 * v4FragmentOffset p, bytes := payload4 p, more := v4MF p,
    ecn := byteAt p 1 % 4 }

/- RFC text (verbatim):
RFC 1122 3.3.2:
  The IP layer MUST implement reassembly of IP datagrams.
-/
def zero4of (cfg : HostConfig) (p : List UInt8) (link : LinkCast) : Zero :=
  { header := header4 p, nextHeaderField := 9, nextHeader := v4Protocol p,
    invoking := datagram4 p, reportable := mayReport4 cfg (datagram4 p) link,
    linkGroup := link != .unicast }

/- RFC text (verbatim):
RFC 1122 3.3.2:
  The IP layer MUST implement reassembly of IP datagrams.
-/
def zeroIf4 (cfg : HostConfig) (p : List UInt8) (link : LinkCast) (g : Fragment) : Option Zero :=
  if g.start = 0 then some (zero4of cfg p link) else none

/- RFC text (verbatim):
RFC 791 3.2:
  Procedure:

  (1)  BUFID <- source|destination|protocol|identification;
  (2)  IF FO = 0 AND MF = 0
  (3)     THEN IF buffer with BUFID is allocated
  (4)             THEN flush all reassembly for this BUFID;
  (5)          Submit datagram to next step; DONE.
  (6)     ELSE IF no buffer with BUFID is allocated
  (7)             THEN allocate reassembly resources
                       with BUFID;
                       TIMER <- TLB; TDL <- 0;
  (8)          put data from fragment into data buffer with
               BUFID from octet FO*8 to
                                   octet (TL-(IHL*4))+FO*8;
  (9)          set RCVBT bits from FO
                                  to FO+((TL-(IHL*4)+7)/8);
  (10)         IF MF = 0 THEN TDL <- TL-(IHL*4)+(FO*8)
  (11)         IF FO = 0 THEN put header in header buffer
  (12)         IF TDL # 0
  (13)          AND all RCVBT bits from 0
                                       to (TDL+7)/8 are set
  (14)            THEN TL <- TDL+(IHL*4)
  (15)                 Submit datagram to next step;
  (16)                 free all reassembly resources
                       for this BUFID; DONE.
  (17)         TIMER <- MAX(TIMER,TTL);
  (18)         give up until next fragment or timer expires;
  (19) timer expires: flush all reassembly with this BUFID; DONE.
-/
/- RFC text (verbatim):
RFC 1122 3.2.1.2:
  A host MUST verify the IP header checksum on every received
  datagram and silently discard every datagram that has a bad
  checksum.

RFC 791 3.1:
  Total Length is the length of the datagram, measured in octets,
  including internet header and data.  This field allows the length of
  a datagram to be up to 65,535 octets.
-/
/-- The header of a reassembled IPv4 datagram of `n` data octets, from the
offset-zero fragment's header `h`, with its IPv4 header checksum recomputed
over the updated header fields. RFC 791 3.2 reassembly: step (11) "put
header in header buffer", and on completion step (14) "TL <- TDL+(IHL*4)".
More Fragments and the Fragment Offset are cleared, so the header describes
the whole datagram (`FictionetSpec.Ip.Ipv4Reassembly`: "mf := false,
fragmentOffset := 0"); Don't Fragment and the reserved flag are kept. AH
covers Total Length (RFC 4302 3.3.3.1.1.1, immutable) and verifies the
reassembled datagram (3.4.1), so it sees this length. -/
def reassembled4 (h : List UInt8) (n : Nat) : List UInt8 :=
  let total := h.length + n
  let raw := (((h.set 2 (UInt8.ofNat (total / 256))).set 3 (UInt8.ofNat total)).set 6
    (UInt8.ofNat (byteAt h 6 / 64 * 64))).set 7 0
  FictionetSpec.Ip.withChecksum raw 10

/- RFC text (verbatim):
RFC 3168 5.3:
  ECN-capable packets MAY have the DF (Don't Fragment) bit set.
  Reassembly of a fragmented packet MUST NOT lose indications of
  congestion.  In other words, if any fragment of an IP packet to be
  reassembled has the CE codepoint set, then one of two actions MUST be
  taken:

RFC 3168 5.3:
  If both actions are applicable, either MAY be chosen.  Reassembly of
  a fragmented packet MUST NOT change the ECN codepoint when all of the
  fragments carry the same codepoint.
-/
/-- Preserve the offset-zero DSCP, use the combined ECN codepoint, and
recompute the IPv4 header checksum over the updated header. -/
def reassembledEcn4 (h : List UInt8) (n code : Nat) : List UInt8 :=
  FictionetSpec.Ip.withChecksum
    ((reassembled4 h n).set 1 (UInt8.ofNat (byteAt h 1 / 4 * 4 + code))) 10

/- RFC text (verbatim):
RFC 1122 3.3.2:
  We designate the largest datagram size that can be reassembled
  by EMTU_R ("Effective MTU to receive"); this is sometimes
  called the "reassembly buffer size".  EMTU_R MUST be greater
  than or equal to 576, SHOULD be either configurable or
  indefinite, and SHOULD be greater than or equal to the MTU of
  the connected network(s).

RFC 791 3.1:
  Total Length:  16 bits

  Total Length is the length of the datagram, measured in octets,
  including internet header and data.  This field allows the length of
  a datagram to be up to 65,535 octets.  Such long datagrams are
  impractical for most hosts and networks.  All hosts must be prepared
  to accept datagrams of up to 576 octets (whether they arrive whole
  or in fragments).  It is recommended that hosts only send datagrams
  larger than 576 octets if they have assurance that the destination
  is prepared to accept the larger datagrams.
-/
/-- Total Length is 16 bits (RFC 791 3.1), and EMTU_R bounds what is
reassembled (RFC 1122 3.3.2). -/
def limit4 (cfg : HostConfig) : Nat := min cfg.emtu4 65535

/- RFC text (verbatim):
RFC 8200 4.5:
  The following rules govern reassembly:

  An original packet is reassembled only from fragment packets that
  have the same Source Address, Destination Address, and Fragment
  Identification.
-/
def key6 (p : List UInt8) (position : Nat) : Key :=
  .v6 (source6 p) (destination6 p) (fragId p position)

/- RFC text (verbatim):
RFC 8200 4.5:
  The Fragmentable Part of the reassembled packet is constructed
  from the fragments following the Fragment headers in each of
  the fragment packets.  The length of each fragment is computed
  by subtracting from the packet's Payload Length the length of
  the headers between the IPv6 header and fragment itself; its
  relative position in Fragmentable Part is computed from its
  Fragment Offset value.
-/
/-- The data after a Fragment header: "The length of each fragment is computed by
subtracting from the packet's Payload Length the length of the headers between
the IPv6 header and fragment itself; its relative position in Fragmentable Part
is computed from its Fragment Offset value." -/
def piece6 (p : List UInt8) (limit position : Nat) : Fragment :=
  { start := 8 * fragOffset p position, bytes := slice p (position + 8) (limit - (position + 8)),
    more := fragMore p position, ecn := byteAt p 1 / 16 % 4,
    nextHeader := byteAt p position, headers := slice p 0 position }

/- RFC text (verbatim):
RFC 8200 4.5:
  (3)  Extension headers, if any, and the Upper-Layer header.  These
       headers must be in the first fragment.  Note: This restricts
       the size of the headers through the Upper-Layer header to the
       MTU of the path to the packet's destinations(s).

RFC 8200 4.5:
  o  If the first fragment does not include all headers through an
     Upper-Layer header, then that fragment should be discarded and
     an ICMP Parameter Problem, Code 3, message should be sent to
     the source of the fragment, with the Pointer field set to zero.
  o  If any of the fragments being reassembled overlap with any
     other fragments being reassembled for the same packet,
     reassembly of that packet must be abandoned and all the
     fragments that have been received for that packet must be
     discarded, and no ICMP error messages should be sent.

RFC 8200 4.5:
  The Extension headers are all other extension headers that are not
  included in the Per-Fragment headers part of the packet.  For this
  purpose, the Encapsulating Security Payload (ESP) is not
  considered an extension header.  The Upper-Layer header is the
  first upper-layer header that is not an IPv6 extension header.
  Examples of upper-layer headers include TCP, UDP, IPv4, IPv6,
  ICMPv6, and as noted ESP.
-/
/-- The structural first-fragment walk continues through plaintext AH, while
normal delivery stops for security processing. ESP counts as an eight-octet
upper header (RFC 7112 section 5). Known header lengths cannot be overridden
by `Config.upperHeader` (RFC 8200 section 4.5; RFC 4302 section 2.2;
RFC 4303 section 2; RFC 9293 section 3.1; RFC 768). -/
def firstHeaderEnd (cfg : HostConfig) (p : List UInt8) (limit : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, nh, position =>
    if position > limit then none
    else if nh = 59 then some position
    else if nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 44 ∨ nh = 51 then
      let size := if nh = 44 then 8 else if nh = 51 then 4 * (byteAt p (position + 1) + 2)
        else 8 * (byteAt p (position + 1) + 1)
      if position + 2 > limit ∨ position + size > limit then none
      else if nh = 51 ∧ (size < 12 ∨ size % 8 ≠ 0) then none
      else firstHeaderEnd cfg p limit fuel (byteAt p position) (position + size)
    else
      let size := FictionetSpec.Ip.upperHeaderSize (protocolConfig6 cfg) nh
        (slice p position (limit - position))
      if position + size ≤ limit then some (position + size) else none

/- RFC text (verbatim):
RFC 8200 4.5:
  The first fragment packet is composed of:

RFC 7112 5:
  When a host fragments an IPv6 datagram, it MUST include the entire
  IPv6 Header Chain in the First Fragment.
-/
def headersIncluded (cfg : HostConfig) (p : List UInt8) (limit position : Nat) : Bool :=
  (firstHeaderEnd cfg p limit (limit + 1) (fragNext p position) (position + 8)).isSome

/- RFC text (verbatim):
RFC 8200 4.5:
  The Per-Fragment headers must consist of the IPv6 header plus any
  extension headers that must be processed by nodes en route to the
  destination, that is, all headers up to and including the Routing
  header if present, else the Hop-by-Hop Options header if present,
  else no extension headers.
-/
def zero6of (cfg : HostConfig) (p : List UInt8) (limit position field : Nat) (linkMulticast : Bool) : Zero :=
  { header := (p.take position).set field (UInt8.ofNat (fragNext p position)),
    nextHeaderField := field, nextHeader := fragNext p position,
    invoking := p.take limit, reportable := mayReport6 cfg p limit linkMulticast false,
    linkGroup := linkMulticast }

/- RFC text (verbatim):
RFC 8200 4.5:
  The Per-Fragment headers must consist of the IPv6 header plus any
  extension headers that must be processed by nodes en route to the
  destination, that is, all headers up to and including the Routing
  header if present, else the Hop-by-Hop Options header if present,
  else no extension headers.
-/
def zeroIf6 (cfg : HostConfig) (p : List UInt8) (limit position field : Nat) (linkMulticast : Bool)
    (g : Fragment) : Option Zero :=
  if g.start = 0 then some (zero6of cfg p limit position field linkMulticast) else none

/- RFC text (verbatim):
RFC 8200 4.5:
  The Payload Length of the reassembled packet is computed from
  the length of the Per-Fragment headers and the length and
  offset of the last fragment.  For example, a formula for
  computing the Payload Length of the reassembled original packet
  is:
-/
/-- RFC 8200 4.5: the reassembled packet is the offset-zero fragment's headers
and the fragmentable part, with "The Payload Length of the reassembled packet ...
computed from the length of the Per-Fragment headers and the length and offset of
the last fragment". The Fragment header is gone. -/
def rebuild (z : Zero) (out : List UInt8) : List UInt8 :=
  let b := z.header ++ out
  let length := b.length - 40
  (b.set 4 (UInt8.ofNat (length / 256))).set 5 (UInt8.ofNat length)

/- RFC text (verbatim):
RFC 3168 5.3:
  ECN-capable packets MAY have the DF (Don't Fragment) bit set.
  Reassembly of a fragmented packet MUST NOT lose indications of
  congestion.  In other words, if any fragment of an IP packet to be
  reassembled has the CE codepoint set, then one of two actions MUST be
  taken:

RFC 3168 5.3:
  If both actions are applicable, either MAY be chosen.  Reassembly of
  a fragmented packet MUST NOT change the ECN codepoint when all of the
  fragments carry the same codepoint.
-/
/-- ECN occupies the middle two bits of the second IPv6 header octet. -/
def rebuildEcn6 (z : Zero) (out : List UInt8) (code : Nat) : List UInt8 :=
  (rebuild z out).set 1
    (UInt8.ofNat (byteAt z.header 1 / 64 * 64 + code * 16 + byteAt z.header 1 % 16))

/- RFC text (verbatim):
RFC 8200 4.5:
  o  If the length of a fragment, as derived from the fragment
     packet's Payload Length field, is not a multiple of 8 octets
     and the M flag of that fragment is 1, then that fragment must
     be discarded and an ICMP Parameter Problem, Code 0, message
     should be sent to the source of the fragment, pointing to the
     Payload Length field of the fragment packet.

RFC 8200 4.5:
  o  If the length and offset of a fragment are such that the
     Payload Length of the packet reassembled from that fragment
     would exceed 65,535 octets, then that fragment must be
     discarded and an ICMP Parameter Problem, Code 0, message should
     be sent to the source of the fragment, pointing to the Fragment
     Offset field of the fragment packet.

RFC 8200 4.5:
  o  If the first fragment does not include all headers through an
     Upper-Layer header, then that fragment should be discarded and
     an ICMP Parameter Problem, Code 3, message should be sent to
     the source of the fragment, with the Pointer field set to zero.
  o  If any of the fragments being reassembled overlap with any
     other fragments being reassembled for the same packet,
     reassembly of that packet must be abandoned and all the
     fragments that have been received for that packet must be
     discarded, and no ICMP error messages should be sent.

RFC 8200 4.5:
  If the fragment is a whole datagram (that is, both the Fragment
  Offset field and the M flag are zero), then it does not need
  any further reassembly and should be processed as a fully
  reassembled packet (i.e., updating Next Header, adjust Payload
  Length, removing the Fragment header, etc.).  Any other
  fragments that match this packet (i.e., the same IPv6 Source
  Address, IPv6 Destination Address, and Fragment Identification)
  should be processed independently.
-/
/-- The checks RFC 8200 4.5 makes on each fragment before queueing it, all
passed, and the fragment is not a whole packet. -/
def Queueable (cfg : HostConfig) (p : List UInt8) (limit position : Nat) : Prop :=
  Aligned (piece6 p limit position) ∧
  (if fragOffset p position = 0 then position - 40 else 0) +
    (piece6 p limit position).finish ≤ 65535 ∧
  (fragOffset p position = 0 → headersIncluded cfg p limit position = true) ∧
  ¬ (fragOffset p position = 0 ∧ fragMore p position = false)

/- RFC text (verbatim):
RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).

RFC 8200 4.5:
  o  If insufficient fragments are received to complete reassembly
     of a packet within 60 seconds of the reception of the first-
     arriving fragment of that packet, reassembly of that packet
     must be abandoned and all the fragments that have been received
     for that packet must be discarded.  If the first fragment
     (i.e., the one with a Fragment Offset of zero) has been
     received, an ICMP Time Exceeded -- Fragment Reassembly Time
     Exceeded message should be sent to the source of that fragment.

RFC 8200 4.5:
  o  If the first fragment does not include all headers through an
     Upper-Layer header, then that fragment should be discarded and
     an ICMP Parameter Problem, Code 3, message should be sent to
     the source of the fragment, with the Pointer field set to zero.
  o  If any of the fragments being reassembled overlap with any
     other fragments being reassembled for the same packet,
     reassembly of that packet must be abandoned and all the
     fragments that have been received for that packet must be
     discarded, and no ICMP error messages should be sent.
-/
/-- RFC 1122 3.3.2: "If this timeout expires, the partially-reassembled datagram
MUST be discarded and an ICMP Time Exceeded message sent to the source host (if
fragment zero has been received)." (RFC 1122 3.3.2) RFC 8200 4.5: "If the first fragment ... has
been received, an ICMP Time Exceeded -- Fragment Reassembly Time Exceeded message
should be sent to the source of that fragment." An abandoned IPv6 packet gets no
error: "no ICMP error messages should be sent". -/
def expiryReport (e : Key × Reassembly) : Option Report :=
  if e.2.abandoned then none
  else match e.2.zero with
    | some z => if z.reportable then some (timeExceeded e.1 z) else none
    | none => none

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  (a)  { 0, 0 }

  This host on this network.  MUST NOT be sent, except as
  a source address as part of an initialization procedure
  by which the host learns its own IP address.
-/
/-- RFC 1122 3.2.1.3 (a), (b): {0, 0} and {0, Host-number} "MUST NOT be sent,
except as a source address as part of an initialization procedure by which the
host learns its own IP address". -/
def thisNetwork4 (a : List UInt8) : Bool := byteAt a 0 == 0

/- RFC text (verbatim):
RFC 1122 3.3.1.1:
  (a)  The address mask (particular to a local IP address for
       a multihomed host) is a 32-bit mask that selects the
       network number and subnet number fields of the
       corresponding IP address.
-/
/-- RFC 1122 3.3.1.1 (a), (b): an address mask of the host's address `a`
selects "the network number and subnet number fields", and `b` is on that
network when its bits under the mask match. An address held with two masks
is on both networks. -/
def sameNet4 (cfg : HostConfig) (a b : List UInt8) : Bool :=
  (cfg.masks4 a).any fun m => Nat.land (be32 b 0) m.toNat == Nat.land (be32 a 0) m.toNat

/- RFC text (verbatim):
RFC 1122 3.3.1.1:
  (b)  If the IP destination address bits extracted by the
       address mask match the IP source address bits extracted
       by the same mask, then the destination is on the
       corresponding connected network, and the datagram is to
       be transmitted directly to the destination host.
-/
/-- RFC 1122 3.3.1.1 (b): "If the IP destination address bits extracted by the
address mask match the IP source address bits extracted by the same mask, then
the destination is on the corresponding connected network". The mask is the
one of the source, which must be one of the host's addresses. A broadcast
destination is on a connected network too: the limited broadcast "will not be
forwarded outside that network" (RFC 1122 3.2.1.3 (c)), and `broadcast4` holds the
broadcasts of the connected networks. -/
def connected4 (cfg : HostConfig) (source destination : List UInt8) : Bool :=
  (cfg.local4 source && sameNet4 cfg source destination) || broadcastTo4 cfg destination

/- RFC text (verbatim):
RFC 4861 4.2:
  Prefix Information
                 These options specify the prefixes that are on-link
                 and/or are used for stateless address
                 autoconfiguration.  A router SHOULD include all its
                 on-link prefixes (except the link-local prefix) so
                 that multihomed hosts have complete prefix
                 information about on-link destinations for the
                 links to which they attach.  If complete
                 information is lacking, a host with multiple
                 interfaces may not be able to choose the correct
                 outgoing interface when sending traffic to its
                 neighbors.
-/
/-- An IPv6 destination on the link: one Neighbor Discovery found on-link, a
link-local unicast address (the link-local prefix is on-link, RFC 4861 5.1, 5.2;
fe80::/10, RFC 4291 2.4), or a multicast address of interface-local or
link-local scope (RFC 4291 2.7: scope 1 and 2). -/
def onLinkTo6 (cfg : HostConfig) (a : List UInt8) : Bool :=
  cfg.onLink6 a || (byteAt a 0 == 254 && byteAt a 1 / 64 == 2) ||
    (multicast6 a && byteAt a 1 % 16 ≤ 2)

/- RFC text (verbatim):
RFC 8201 4:
  If a node receives a Packet Too Big message reporting a next-hop MTU
  that is less than the IPv6 minimum link MTU, it must discard it.  A
  node must not reduce its estimate of the Path MTU below the IPv6
  minimum link MTU on receipt of a Packet Too Big message.
-/
/-- RFC 1191 3: "A host MUST never reduce its estimate of the Path MTU below 68
octets", and no path MTU exceeds the first-hop MTU. RFC 8201 4: "A node must not
reduce its estimate of the Path MTU below the IPv6 minimum link MTU" (1280,
RFC 8200 5), and a Packet Too Big below it is discarded. -/
def PathMtuValid (cfg : HostConfig) (ipv6 : Bool) (mtu : Nat) : Prop :=
  if ipv6 then 1280 ≤ mtu ∧ mtu ≤ cfg.mtu6 else 68 ≤ mtu ∧ mtu ≤ cfg.mtu4

/- RFC text (verbatim):
RFC 3927 2.7:
  An IPv4 packet whose source and/or destination address is in the
  169.254/16 prefix MUST NOT be sent to any router for forwarding, and
  any network device receiving such a packet MUST NOT forward it,
  regardless of the TTL in the IPv4 header.
-/
/-- An IPv4 address in the 169.254/16 prefix (RFC 3927 2.7). -/
def linkLocal4 (a : List UInt8) : Bool := byteAt a 0 == 169 && byteAt a 1 == 254

/- RFC text (verbatim):
RFC 3927 2.6.2:
  Whichever interface is used, if the destination address is in the
  169.254/16 prefix (excluding the address 169.254.255.255, which is
  the broadcast address for the Link-Local prefix), then the sender
  MUST ARP for the destination address and then send its packet
  directly to the destination on the same physical link.  This MUST be
  done whether the interface is configured with a Link-Local or a
  routable IPv4 address.

RFC 3927 2.6.2:
  If for any reason the host chooses
  to send the packet with an IPv4 Link-Local source address (e.g., no
  routable address is available on the selected interface), then it
  MUST ARP for the destination address and then send its packet, with
  an IPv4 Link-Local source address and a routable destination IPv4
  address, directly to its destination on the same physical link.  The
  host MUST NOT send the packet to any router for forwarding.

RFC 3927 2.7:
  An IPv4 packet whose source and/or destination address is in the
  169.254/16 prefix MUST NOT be sent to any router for forwarding, and
  any network device receiving such a packet MUST NOT forward it,
  regardless of the TTL in the IPv4 header.

RFC 1122 3.3.1.1:
  *    For a limited broadcast or a multicast address, simply
       pass the datagram to the link layer for the appropriate
       interface.
-/
/-- An IPv4 destination sent straight to the link. A source or destination in
169.254/16 "MUST NOT be sent to any router for forwarding" (RFC 3927 2.7), so
the packet goes "directly to the destination on the same physical link"
(RFC 3927 2.6.2); 169.254.255.255, the broadcast address of the prefix, goes to the
link as a broadcast. RFC 1122 3.3.1.1 also sends connected networks
(`connected4`, including their directed broadcasts) directly, and "For a
limited broadcast or a multicast address, simply pass the datagram to the link
layer". An address the host holds is reached directly from any source: RFC 1122
3.3.1 has no word for a datagram to the host itself, and Linux finds the address
in its `local` table before any route through a gateway
(`ip_route_output_key_hash_rcu`). An IPv6 address of the host is on a network of
the host already. -/
def direct4 (cfg : HostConfig) (source destination : List UInt8) : Bool :=
  linkLocal4 source || linkLocal4 destination || cfg.local4 destination ||
    limited4 destination || multicast4 destination || connected4 cfg source destination

/- RFC text (verbatim):
RFC 791 3.1:
  This option is a strict source route because the gateway or host
  IP must send the datagram directly to the next address in the
  source route through only the directly connected network
  indicated in the next address to reach the next gateway or host
  specified in the route.

RFC 3927 2.7:
  An IPv4 packet whose source and/or destination address is in the
  169.254/16 prefix MUST NOT be sent to any router for forwarding, and
  any network device receiving such a packet MUST NOT forward it,
  regardless of the TTL in the IPv4 header.
-/
/-- RFC 791 3.1 requires each Strict Source Route hop to be directly
reachable. RFC 3927 2.7 keeps a packet with either endpoint in 169.254/16 on
the link, independently of the configured connected networks. -/
def reachable4 (cfg : HostConfig) (source destination : List UInt8) : Bool :=
  linkLocal4 source || linkLocal4 destination || connected4 cfg source destination

/- RFC text (verbatim):
RFC 4861 5.2:
  Next-hop determination for a given unicast destination operates as
  follows.  The sender performs a longest prefix match against the
  Prefix List to determine whether the packet's destination is on- or
  off-link.  If the destination is on-link, the next-hop address is the
  same as the packet's destination address.  Otherwise, the sender
  selects a router from the Default Router List (following the rules
  described in Section 6.3.6).
-/
/-- An IPv6 destination sent straight to the link. RFC 4861 5.2: "If the
destination is on-link, the next-hop address is the same as the packet's
destination address" (`onLinkTo6`). A multicast packet goes to the link as it
is, as RFC 1122 3.3.1.1 says for IPv4; RFC 2464 7 maps it to a link-layer
multicast address. -/
def direct6 (cfg : HostConfig) (destination : List UInt8) : Bool :=
  multicast6 destination || onLinkTo6 cfg destination

/- RFC text (verbatim):
RFC 1122 3.3.1.1:
  To decide if the destination is on a connected network, the
  following algorithm MUST be used [see IP:3]:
-/
def direct (cfg : HostConfig) (ipv6 : Bool) (source destination : List UInt8) : Bool :=
  if ipv6 then direct6 cfg destination else direct4 cfg source destination

/- RFC text (verbatim):
RFC 1122 3.3.4.2:
  (3)  In the absence of such a specification, the networking
       software MUST choose a source address.  Rules for this
       choice are described below.
-/
/-- RFC 1122 3.3.4.2 (3): when the application names no source, "the
networking software MUST choose a source address". It does so through
GET_SRCADDR(remote, TOS) (3.4, 3.3.4.3), whose rules 3.3.4.3 only suggests, so
any of the host's addresses that may be a source is allowed (3.2.1.3: one of
its own, not broadcast, multicast, loopback or {0, ...}). For IPv6, one of the
node's own unicast addresses (RFC 4291 2.5.2, 2.5.3, 2.7). -/
def Assignable (cfg : HostConfig) (ipv6 : Bool) (a : List UInt8) : Prop :=
  if ipv6 then
    a.length = 16 ∧ cfg.own6 a = true ∧ multicast6 a = false ∧ loopback6 a = false ∧
      unspecified6 a = false
  else a.length = 4 ∧ cfg.local4 a = true ∧ validSource4 cfg a = true ∧ thisNetwork4 a = false

/- RFC text (verbatim):
RFC 1122 3.3.4.3:
  (a)  If the remote Internet address lies on one of the
       (sub-) nets to which the host is directly
       connected, a corresponding source address may be
       chosen, unless the corresponding interface is
       known to be down.
-/
def SourceChoice (cfg : HostConfig) (ipv6 : Bool) : Option (List UInt8) → Prop
  | some a => Assignable cfg ipv6 a
  | none => ∀ a, ¬ Assignable cfg ipv6 a

/- RFC text (verbatim):
RFC 791 3.1:
  Padding:  variable

  The internet header padding is used to ensure that the internet
  header ends on a 32 bit boundary.  The padding is zero.
-/
/-- The requested options zero padded to the 32-bit boundary IHL counts
(RFC 791 3.1: "The internet header padding is used to ensure that the internet
header ends on a 32 bit boundary. The padding is zero."). -/
@[simp] def paddedOptions4 (req : Send) : List UInt8 :=
  req.options ++ List.replicate (4 * ((req.options.length + 3) / 4) - req.options.length) 0

/- RFC text (verbatim):
RFC 2675 2:
  The Jumbo Payload option is carried in an IPv6 Hop-by-Hop Options
  header, immediately following the IPv6 header.  This option has an
  alignment requirement of 4n + 2.  (See [IPv6, Section 4.2] for
  discussion of option alignment.)  The option has the following
  format:

RFC 2675 2:
  Opt Data Len          8-bit value 4.

  Jumbo Payload Length  32-bit unsigned integer.  Length of the IPv6
                        packet in octets, excluding the IPv6 header
                        but including the Hop-by-Hop Options header
                        and any other extension headers present.
                        Must be greater than 65,535.
-/
/-- RFC 2675 sections 2-3: insert the minimum Hop-by-Hop Jumbo header for a
large upper-layer send unless the request already supplies Hop-by-Hop. -/
def sendPayloadLength6 (req : Send) : Nat :=
  req.payload.length + (if req.payload.length > 65535 ∧ req.protocol ≠ 0 then 8 else 0)

/- RFC text (verbatim):
RFC 2675 2:
  The Jumbo Payload option is carried in an IPv6 Hop-by-Hop Options
  header, immediately following the IPv6 header.  This option has an
  alignment requirement of 4n + 2.  (See [IPv6, Section 4.2] for
  discussion of option alignment.)  The option has the following
  format:

RFC 2675 2:
  Opt Data Len          8-bit value 4.

  Jumbo Payload Length  32-bit unsigned integer.  Length of the IPv6
                        packet in octets, excluding the IPv6 header
                        but including the Hop-by-Hop Options header
                        and any other extension headers present.
                        Must be greater than 65,535.
-/
/-- The options of the Hop-by-Hop header a request brings, from `position`
to `finish`: `some` whether a Jumbo option is among them, when every option
lies within `finish` and a Jumbo option is one a sender may write (RFC 2675
2: Opt Data Len 4, alignment 4n+2, naming the payload length, which passes
65,535; at most one, as `Ipv6Encodes` asks); `none` otherwise. -/
def suppliedOptions6 (p : List UInt8) : Nat → Nat → Nat → Bool → Option Bool
  | 0, position, finish, seen => if finish ≤ position then some seen else none
  | fuel + 1, position, finish, seen =>
    if finish ≤ position then some seen
    else if byteAt p position = 0 then suppliedOptions6 p fuel (position + 1) finish seen
    else if finish < position + 2 + byteAt p (position + 1) then none
    else if byteAt p position = 194 then
      if seen = true ∨ byteAt p (position + 1) ≠ 4 ∨ position % 4 ≠ 2 ∨ p.length ≤ 65535 ∨
          be32 p (position + 2) ≠ p.length then none
      else suppliedOptions6 p fuel (position + 6) finish true
    else suppliedOptions6 p fuel (position + 2 + byteAt p (position + 1)) finish seen

/- RFC text (verbatim):
RFC 2675 3:
  error: IPv6 Payload Length != 0 and
         Jumbo Payload option present

RFC 2675 3:
  error: Jumbo Payload option present and
         Fragment header present
-/
/-- RFC 2675 2-3 at the send boundary, for a request that brings its own
Hop-by-Hop header (protocol 0). With a payload past 65,535 octets the header
lies whole in the payload, every option inside it, with one Jumbo option a
sender may write (`suppliedOptions6`). With a shorter payload the packet's
Payload Length is not zero, so the header has no Jumbo option a receiver
finds ("IPv6 Payload Length != 0 and Jumbo Payload option present" is an
error). A payload past 65,535 octets, whoever brings its Jumbo option, has no
Fragment header in its extension chain ("Fragment header present" is an
error). -/
def jumboOk6 (req : Send) : Bool :=
  (!(65535 < req.payload.length) || !FictionetSpec.Ip.chainHasFragment req.protocol req.payload) &&
  (req.protocol != 0 ||
    (if 65535 < req.payload.length then
      8 + 8 * byteAt req.payload 1 ≤ req.payload.length &&
        suppliedOptions6 req.payload req.payload.length 2 (8 + 8 * byteAt req.payload 1) false ==
          some true
     else (jumboFieldFrom req.payload req.payload.length 2 (8 + 8 * byteAt req.payload 1)).isNone))

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  If host receives a datagram containing a completed
  source route (i.e., the pointer points beyond the last
  field), the datagram has reached its final destination;
  the option as received (the recorded route) MUST be
  passed up to the transport layer (or to ICMP message
  processing).  This recorded route will be reversed and
  used to form a return source route for reply datagrams
  (see discussion of IP Options in Section 4).  When a
  return source route is built, it MUST be correctly
  formed even if the recorded route included the source
  host (see case (B) in the discussion below).
-/
def routeAddresses (o : List UInt8) : List (List UInt8) :=
  (List.range ((o.length - 3) / 4)).map (fun i => slice o (3 + 4 * i) 4)

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  If host receives a datagram containing a completed
  source route (i.e., the pointer points beyond the last
  field), the datagram has reached its final destination;
  the option as received (the recorded route) MUST be
  passed up to the transport layer (or to ICMP message
  processing).  This recorded route will be reversed and
  used to form a return source route for reply datagrams
  (see discussion of IP Options in Section 4).  When a
  return source route is built, it MUST be correctly
  formed even if the recorded route included the source
  host (see case (B) in the discussion below).
-/
/-- Serialize a return source route after applying the protocol's
initial-source removal and reversal. The IP destination holds the first
return gateway; the option holds the remaining gateways and original source. -/
def returnRouteBytes4 (source : List UInt8) (kind : UInt8)
    (recorded : List (BitVec 32)) : List UInt8 × List (List UInt8) :=
  let sourceAddress := BitVec.ofNat 32 (be32 source 0)
  let gateways := if recorded.head? = some sourceAddress then recorded.drop 1 else recorded
  match gateways.reverse with
  | [] => (source, [])
  | first :: rest =>
      let data := (rest ++ [sourceAddress]).flatMap (fun a => natBytes 4 a.toNat)
      (natBytes 4 first.toNat, [[kind, UInt8.ofNat (3 + data.length), 4] ++ data])

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  If host receives a datagram containing a completed
  source route (i.e., the pointer points beyond the last
  field), the datagram has reached its final destination;
  the option as received (the recorded route) MUST be
  passed up to the transport layer (or to ICMP message
  processing).  This recorded route will be reversed and
  used to form a return source route for reply datagrams
  (see discussion of IP Options in Section 4).  When a
  return source route is built, it MUST be correctly
  formed even if the recorded route included the source
  host (see case (B) in the discussion below).

RFC 1122 3.2.1.8:
  An IP header containing more than one Source Route
  option MUST NOT be sent; the effect on routing of
  multiple Source Route options is implementation-
  specific.
-/
/-- RFC 1122 3.2.1.8(c): derive the return route with the protocol's option
decoder, rather than interpreting recorded addresses a second time. -/
def returnRoute4 (c : Control) : List UInt8 × List (List UInt8) :=
  match (options4 c.header).find? sourceRoute with
  | none => (c.source, [])
  | some option =>
    match FictionetSpec.Ip.decodeIpv4Option
        (.tlv (byteAt option 0) (byteAt option 1) (option.drop 2)) with
    | .looseSourceRoute _ route => returnRouteBytes4 c.source 131 route
    | .strictSourceRoute _ route => returnRouteBytes4 c.source 137 route
    | _ => (c.source, [])

/- RFC text (verbatim):
RFC 1122 3.2.2:
  Every ICMP error message includes the Internet header and at
  least the first 8 data octets of the datagram that triggered
  the error; more than 8 octets MAY be sent; this header and data
  MUST be unchanged from the received datagram.
-/
def errorQuote (c : Control) : List UInt8 := c.bytes.drop 8

/- RFC text (verbatim):
RFC 1122 3.2.2.1:
  A Destination Unreachable message that is received MUST be
  reported to the transport layer.  The transport layer SHOULD
  use the information appropriately; for example, see Sections
  4.1.3.3, 4.2.3.9, and 4.2.4 below.  A transport protocol
  that has its own mechanism for notifying the sender that a
  port is unreachable (e.g., TCP, which sends RST segments)
  MUST nevertheless accept an ICMP Port Unreachable for the
  same purpose.
-/
def quotedProtocol4 (q : List UInt8) : Option (Nat × Nat) :=
  if 20 ≤ q.length ∧ byteAt q 0 / 16 = 4 ∧ 5 ≤ v4Ihl q ∧ v4Ihl q * 4 ≤ q.length then
    some (v4Protocol q, v4Ihl q * 4)
  else none

/- RFC text (verbatim):
RFC 4443 2.4:
  (d) In cases where the internet-layer protocol is required to pass an
      ICMPv6 error message to the upper-layer process, the upper-layer
      protocol type is extracted from the original packet (contained in
      the body of the ICMPv6 error message) and used to select the
      appropriate upper-layer process to handle the error.
-/
def quotedProtocol6 (q : List UInt8) : Option (Nat × Nat) :=
  if 40 ≤ q.length ∧ byteAt q 0 / 16 = 6 then quotedUpper q.length q (byteAt q 6) 40 else none

/- RFC text (verbatim):
RFC 4443 4.2:
  The source address of an Echo Reply sent in response to a unicast
  Echo Request message MUST be the same as the destination address of
  that Echo Request message.
-/
def EchoSource6 (cfg : HostConfig) (c : Control) (source : List UInt8) : Prop :=
  if multicast6 c.destination || cfg.anycast6 c.destination then
    source.length = 16 ∧ cfg.own6 source = true ∧ multicast6 source = false ∧
      cfg.anycast6 source = false ∧ unspecified6 source = false ∧ loopback6 source = false
  else source = c.destination

/- RFC text (verbatim):
RFC 4443 2.2:
  A node that originates an ICMPv6 message has to determine both the
  Source and Destination IPv6 Addresses in the IPv6 header before
  calculating the checksum.  If the node has more than one unicast
  address, it MUST choose the Source Address of the message as follows:
-/
def ErrorSource (cfg : HostConfig) (r : Report) (source : List UInt8) : Prop :=
  if r.ipv6 then
    source.length = 16 ∧ cfg.own6 source = true ∧ multicast6 source = false ∧
      cfg.anycast6 source = false ∧ unspecified6 source = false ∧ loopback6 source = false ∧
      (cfg.own6 (destination6 r.invoking) = true ∧
        cfg.anycast6 (destination6 r.invoking) = false → source = destination6 r.invoking)
  else source.length = 4 ∧ cfg.local4 source = true ∧ singleHost4 cfg source = true

/- RFC text (verbatim):
RFC 792 Message Formats:
  ICMP messages are sent using the basic IP header.  The first octet of
  the data portion of the datagram is a ICMP type field; the value of
  this field determines the format of the remaining data.  Any field
  labeled "unused" is reserved for later extensions and must be zero
  when sent, but receivers should not use these fields (except to
  include them in the checksum).  Unless otherwise noted under the
  individual format descriptions, the values of the internet header
  fields are as follows:

RFC 4443 2.1:
  ICMPv6 messages are grouped into two classes: error messages and
  informational messages.  Error messages are identified as such by a
  zero in the high-order bit of their message Type field values.  Thus,
  error messages have message types from 0 to 127; informational
  messages have message types from 128 to 255.
-/
/-- The only error reports admitted here are produced by an IP cause or by
the transport Port Unreachable command below. IPv4 quotes the complete header
and at least the first eight available data octets; every choice of additional
available octets is permitted. IPv6 uses every octet fitting the minimum MTU.
Unused fields are not semantic fields and are zeroed by the protocol encoder. -/
def errorMessage (r : Report) (quote : List UInt8) : IcmpMessage :=
  if r.ipv6 then
    .v6 (match r.kind with
      | 1 => .destinationUnreachable (BitVec.ofNat 8 r.code) quote
      | 2 => .packetTooBig (BitVec.ofNat 32 r.pointer) quote
      | 3 => .timeExceeded (BitVec.ofNat 8 r.code) quote
      | _ => .parameterProblem (BitVec.ofNat 8 r.code) (BitVec.ofNat 32 r.pointer) quote)
  else
    .v4 (match r.kind with
      | 3 => .destinationUnreachable (BitVec.ofNat 8 r.code)
          (if r.code = 4 then some (BitVec.ofNat 16 r.pointer) else none) quote
      | 11 => .timeExceeded (BitVec.ofNat 8 r.code) quote
      | _ => .parameterProblem (BitVec.ofNat 8 r.code) (BitVec.ofNat 8 r.pointer) quote)

/- RFC text (verbatim):
RFC 8200 4.5:
  The Per-Fragment headers must consist of the IPv6 header plus any
  extension headers that must be processed by nodes en route to the
  destination, that is, all headers up to and including the Routing
  header if present, else the Hop-by-Hop Options header if present,
  else no extension headers.
-/
/-- RFC 8200 4.5 at the source: the Per-Fragment headers a request brings at
the front of its payload, "all headers up to and including the Routing
header if present, else the Hop-by-Hop Options header if present, else no
extension headers". The walk from Next Header `nh` at payload offset `pos`
passes Hop-by-Hop (at offset 0 only), Destination Options and Routing headers, each
8 + 8 * Hdr Ext Len octets (4.3, 4.4, 4.6); `finish` is the offset after the
last Routing or Hop-by-Hop header met and `field` the offset of that header,
whose Next Header the fragments change to 44. `none` when a header runs past
the payload or a Hop-by-Hop header is not first (4.1). -/
def perFragment6 (p : List UInt8) : Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, nh, pos, finish, field =>
    if nh = 0 ∧ pos ≠ 0 then none
    else if ¬ (nh = 0 ∨ nh = 43 ∨ nh = 60) then some (finish, field)
    else if p.length < pos + 2 then none
    else if p.length < pos + (8 + 8 * byteAt p (pos + 1)) then none
    else perFragment6 p fuel (byteAt p pos) (pos + (8 + 8 * byteAt p (pos + 1)))
      (if nh = 60 then finish else pos + (8 + 8 * byteAt p (pos + 1)))
      (if nh = 60 then field else pos)

/- RFC text (verbatim):
RFC 8200 4.5:
  The Per-Fragment headers must consist of the IPv6 header plus any
  extension headers that must be processed by nodes en route to the
  destination, that is, all headers up to and including the Routing
  header if present, else the Hop-by-Hop Options header if present,
  else no extension headers.
-/
/-- The Per-Fragment headers of a request: their length and the offset of
the last of them, both 0 when there are none. -/
def split6 (req : Send) : Option (Nat × Nat) :=
  perFragment6 req.payload (req.payload.length + 1) req.protocol 0 0 0

/- RFC text (verbatim):
RFC 6980 5:
  Nodes MUST NOT employ IPv6 fragmentation for sending any of the
  following Neighbor Discovery and SEcure Neighbor Discovery messages:
-/
/-- RFC 6980 5: "Nodes MUST NOT employ IPv6 fragmentation for sending" a
Neighbor Solicitation, Neighbor Advertisement, Router Solicitation, Router
Advertisement, Redirect (types 133 to 137) or Certification Path
Solicitation (148), behind whatever extension headers the request brings. -/
def neighborMessage6 (req : Send) : Bool :=
  match quotedUpper (req.payload.length + 1) req.payload req.protocol 0 with
  | some (nh, pos) =>
    nh == 58 && ((133 ≤ byteAt req.payload pos && byteAt req.payload pos ≤ 137) ||
      byteAt req.payload pos == 148)
  | none => false

/- RFC text (verbatim):
  None: this definition states no RFC rule (conversion of sixteen octets to a 128-bit address, no RFC rule).
-/
/-- The 128-bit value of a 16-octet IPv6 address, as the protocol codec takes it. -/
def addr6 (a : List UInt8) : BitVec 128 := BitVec.ofNat 128 (FictionetSpec.Ip.beNat a 0 16)

/- RFC text (verbatim):
  None: this definition states no RFC rule (the host's addresses passed to the protocol spec, no RFC rule).
-/
/-- The host's IPv4 addressing as the protocol spec's host contracts read it. -/
def hostAddresses (cfg : HostConfig) : FictionetSpec.Ip.Ipv4HostConfig where
  ownAddress a := cfg.local4 (natBytes 4 a.toNat) = true
  directedBroadcast a := cfg.broadcast4 (natBytes 4 a.toNat) = true
  memberOf a := cfg.groups4 (natBytes 4 a.toNat) = true
  rejectOwnSource := cfg.rejectOwnSource4

/- RFC text (verbatim):
  None: this definition states no RFC rule (the node's addresses passed to the protocol spec, no RFC rule).
-/
/-- The node's IPv6 addresses as the protocol spec's host contracts read them. -/
def nodeAddresses (cfg : HostConfig) : FictionetSpec.Ip.Ipv6NodeAddresses where
  ownUnicast a := cfg.own6 (natBytes 16 a.toNat) = true
  ownUnicastOnIface a := cfg.own6 (natBytes 16 a.toNat) = true
  ownAnycast a := cfg.anycast6 (natBytes 16 a.toNat) = true
  memberOf a := cfg.groups6 (natBytes 16 a.toNat) = true
  loopback := cfg.loopback = true

/-! ## Path MTU Discovery at a host (RFC 1191 3; RFC 8201 1, 3, 4)

RFC 1191 3: "When a host receives a Datagram Too Big message, it MUST reduce
its estimate of the PMTU for the relevant path, based on the value of the
Next-Hop MTU field in the message (see section 4). We do not specify the
precise behavior of a host in this circumstance, since different applications
may have different requirements, and since different implementation
architectures may favor different strategies."

"Hosts MUST be able to deal with Datagram Too Big messages that do not include
the next-hop MTU, since it is not feasible to upgrade all the routers in the
Internet in any finite time. A Datagram Too Big message from an unmodified
router can be recognized by the presence of a zero in the (newly-defined)
Next-Hop MTU field."

"A host MUST never reduce its estimate of the Path MTU below 68 octets."

"A host MUST not increase its estimate of the Path MTU in response to the
contents of a Datagram Too Big message."

"the host MUST force the PMTU Discovery process to converge."

RFC 8201 4: "If a node receives a Packet Too Big message reporting a next-hop
MTU that is less than the IPv6 minimum link MTU, it must discard it. A node
must not reduce its estimate of the Path MTU below the IPv6 minimum link MTU on
receipt of a Packet Too Big message."

"When a node receives a Packet Too Big message, it must reduce its estimate of
the PMTU for the relevant path, based on the value of the MTU field in the
message."

"A node must not increase its estimate of the Path MTU in response to the
contents of a Packet Too Big message."

RFC 1191 3 has no exception for a Datagram Too Big about a datagram the host
no longer remembers; RFC 8201 4's "Nodes should appropriately validate the
payload of ICMPv6 PTB messages to ensure these are received in response to
transmitted traffic" is IPv6 only (`tooBigRefused` in the protocol spec).
-/

/- RFC text (verbatim):
RFC 1191 3:
  When a host receives a Datagram Too Big message, it MUST reduce its
  estimate of the PMTU for the relevant path, based on the value of the
  Next-Hop MTU field in the message (see section 4).  We do not specify
  the precise behavior of a host in this circumstance, since different
  applications may have different requirements, and since different
  implementation architectures may favor different strategies.

RFC 1191 3:
  We do require that after receiving a Datagram Too Big message, a host
  MUST attempt to avoid eliciting more such messages in the near
  future.  The host may either reduce the size of the datagrams it is
  sending along the path, or cease setting the Don't Fragment bit in
  the headers of those datagrams.  Clearly, the former strategy may
  continue to elicit Datagram Too Big messages for a while, but since
  each of these messages (and the dropped datagrams they respond to)
  consume Internet resources, the host MUST force the PMTU Discovery
  process to converge.

RFC 1191 3:
  Hosts MUST be able to deal with Datagram Too Big messages that do not
  include the next-hop MTU, since it is not feasible to upgrade all the
  routers in the Internet in any finite time.  A Datagram Too Big
  message from an unmodified router can be recognized by the presence
  of a zero in the (newly-defined) Next-Hop MTU field.  (This is
  required by the ICMP specification [7], which says that "unused"
  fields must be zero.)  In section 5, we discuss possible strategies
  for a host to follow in response to an old-style Datagram Too Big
  message (one sent by an unmodified router).

RFC 1191 3:
  A host MUST never reduce its estimate of the Path MTU below 68
  octets.

RFC 1191 3:
  A host MUST not increase its estimate of the Path MTU in response to
  the contents of a Datagram Too Big message.  A message purporting to
  announce an increase in the Path MTU might be a stale datagram that
  has been floating around in the Internet, a false packet injected as
  part of a denial-of-service attack, or the result of having multiple
  paths to the destination.
-/
/-- The effective report is the Next-Hop MTU or, for a zero field, the
host's old-router search result. A value below 552 holds this path at 552
or its current estimate if smaller. Discovery then clears DF. An equal
report cannot release a held path. As in RFC 1191 section 3, an error
never raises the estimate or takes it below 68. -/
def Ipv4PmtuAfterTooBig (before reported after : Nat) (heldBefore heldAfter : Bool) : Prop :=
  after ≤ before ∧ (68 ≤ before → 68 ≤ after) ∧
  (reported < 552 → after = min before 552) ∧
  (552 ≤ reported → after ≤ reported) ∧
  heldAfter = (heldBefore || decide (reported < 552))

/- RFC text (verbatim):
RFC 1191 3:
  We do require that after receiving a Datagram Too Big message, a host
  MUST attempt to avoid eliciting more such messages in the near
  future.  The host may either reduce the size of the datagrams it is
  sending along the path, or cease setting the Don't Fragment bit in
  the headers of those datagrams.  Clearly, the former strategy may
  continue to elicit Datagram Too Big messages for a while, but since
  each of these messages (and the dropped datagrams they respond to)
  consume Internet resources, the host MUST force the PMTU Discovery
  process to converge.

RFC 791 3.2:
  Every internet module must be able to forward a datagram of 68
  octets without further fragmentation.  This is because an internet
  header may be up to 60 octets, and the minimum fragment is 8 octets.
-/
/-- RFC 1191 3: "We do require that after receiving a Datagram Too Big
message, a host MUST attempt to avoid eliciting more such messages in the near
future. The host may either reduce the size of the datagrams it is sending
along the path, or cease setting the Don't Fragment bit in the headers of those
datagrams. Clearly, the former strategy may continue to elicit Datagram Too Big
messages for a while, but since each of these messages (and the dropped
datagrams they respond to) consume Internet resources, the host MUST force the
PMTU Discovery process to converge."

`answer n` is what the host does after the `n`-th Datagram Too Big message in
an unbroken run of them for one path, each about a datagram it sent with Don't
Fragment set: the size it then sends at most, and whether it still sets Don't
Fragment. The run ends, as the RFC requires, whatever the path's MTU `pmtu`
is: after finitely many messages the host sends datagrams that elicit no more,
because it no longer sets Don't Fragment or its datagrams fit the path (no
datagram need be smaller than 68 octets, RFC 791 3.2). Which of the two
strategies, and how fast, is the host's choice. -/
def Ipv4PmtuConverges (answer : Nat → Nat × Bool) : Prop :=
  ∀ pmtu, 68 ≤ pmtu → ∃ n, (answer n).2 = false ∨ (answer n).1 ≤ pmtu

/- RFC text (verbatim):
RFC 8201 4:
  If a node receives a Packet Too Big message reporting a next-hop MTU
  that is less than the IPv6 minimum link MTU, it must discard it.  A
  node must not reduce its estimate of the Path MTU below the IPv6
  minimum link MTU on receipt of a Packet Too Big message.

RFC 8201 4:
  When a node receives a Packet Too Big message, it must reduce its
  estimate of the PMTU for the relevant path, based on the value of the
  MTU field in the message.  The precise behavior of a node in this
  circumstance is not specified, since different applications may have
  different requirements, and since different implementation
  architectures may favor different strategies.

RFC 8201 4:
  A node must not increase its estimate of the Path MTU in response to
  the contents of a Packet Too Big message.  A message purporting to
  announce an increase in the Path MTU might be a stale packet that has
  been floating around in the network, a false packet injected as part
  of a denial-of-service (DoS) attack, or the result of having multiple
  paths to the destination, each with a different PMTU.
-/
/-- RFC 8201 4: the estimate `after` a node with PMTU Discovery holds for the
path a validated Packet Too Big names, from `before` and the reported MTU. A
report below 1280 is discarded and changes nothing; otherwise the estimate is
not raised, is at most the reported MTU and is never below 1280. -/
def Ipv6PmtuAfterTooBig (before reported after : Nat) : Prop :=
  if reported < 1280 then after = before
  else after ≤ before ∧ after ≤ reported ∧ (1280 ≤ before → 1280 ≤ after)

/- RFC text (verbatim):
RFC 1191 3:
  Hosts using PMTU Discovery MUST detect decreases in Path MTU as fast
  as possible.  Hosts MAY detect increases in Path MTU, but because
  doing so requires sending datagrams larger than the current estimated
  PMTU, and because the likelihood is that the PMTU will not have
  increased, this MUST be done at infrequent intervals.  An attempt to
  detect an increase (by sending a datagram larger than the current
  estimate) MUST NOT be done less than 5 minutes after a Datagram Too
  Big message has been received for the given destination, or less than
  1 minute after a previous, successful attempted increase.  We
  recommend setting these timers at twice their minimum values (10
  minutes and 2 minutes, respectively).
-/
/-- RFC 1191 3: "Hosts MAY detect increases in Path MTU, but because doing so
requires sending datagrams larger than the current estimated PMTU, and because
the likelihood is that the PMTU will not have increased, this MUST be done at
infrequent intervals. An attempt to detect an increase (by sending a datagram
larger than the current estimate) MUST NOT be done less than 5 minutes after a
Datagram Too Big message has been received for the given destination, or less
than 1 minute after a previous, successful attempted increase." Times in
milliseconds; `lastTooBig` and `lastIncrease` are for the destination. -/
def Ipv4PmtuIncreaseAllowed (now : Nat) (lastTooBig lastIncrease : Option Nat) : Prop :=
  (∀ t, lastTooBig = some t → t + 300000 ≤ now) ∧
  (∀ t, lastIncrease = some t → t + 60000 ≤ now)

/- RFC text (verbatim):
RFC 8201 4:
  Nodes may detect increases in PMTU, but because doing so requires
  sending packets larger than the current estimated PMTU, and because
  the likelihood is that the PMTU will not have increased, this must be
  done at infrequent intervals.  An attempt to detect an increase (by
  sending a packet larger than the current estimate) must not be done
  less than 5 minutes after a Packet Too Big message has been received
  for the given path.  The recommended setting for this timer is twice
  its minimum value (10 minutes).
-/
/-- RFC 8201 4: "An attempt to detect an increase (by sending a packet larger
than the current estimate) must not be done less than 5 minutes after a Packet
Too Big message has been received for the given path." -/
def Ipv6PmtuIncreaseAllowed (now : Nat) (lastTooBig : Option Nat) : Prop :=
  ∀ t, lastTooBig = some t → t + 300000 ≤ now

/- RFC text (verbatim):
RFC 8201 1:
  Nodes not implementing Path MTU Discovery must use the IPv6 minimum
  link MTU defined in [RFC8200] as the maximum packet size.  In most
  cases, this will result in the use of smaller packets than necessary,
  because most paths have a PMTU greater than the IPv6 minimum link
  MTU.  A node sending packets much smaller than the Path MTU allows is
  wasting network resources and probably getting suboptimal throughput.
-/
/-- RFC 8201 1: "Nodes not implementing Path MTU Discovery must use the IPv6
minimum link MTU defined in [RFC8200] as the maximum packet size." -/
def Ipv6SendFitsWithoutDiscovery (packetSize : Nat) : Prop := packetSize ≤ 1280

/- RFC text (verbatim):
RFC 8201 3:
  This memo describes a technique to dynamically discover the PMTU of a
  path.  The basic idea is that a source node initially assumes that
  the PMTU of a path is the (known) MTU of the first hop in the path.
  If any of the packets sent on that path are too large to be forwarded
  by some node along the path, that node will discard them and return
  ICMPv6 Packet Too Big messages.  Upon receipt of such a message, the
  source node reduces its assumed PMTU for the path based on the MTU of
  the constricting hop as reported in the Packet Too Big message.  The
  decreased PMTU causes the source to send smaller packets or change
  EMTU_S to cause the upper layer to reduce the size of IP packets it
  sends.

RFC 8201 3:
  Note that Path MTU Discovery must be performed even in cases where a
  node "thinks" a destination is attached to the same link as itself,
  as it might have a PMTU lower than the link MTU.  In a situation such
  as when a neighboring router acts as proxy [ND] for some destination,
  the destination can appear to be directly connected, but it is in
  fact more than one hop away.
-/
/-- RFC 8201 3: "a source node initially assumes that the PMTU of a path is the
(known) MTU of the first hop in the path", and "Path MTU Discovery must be
performed even in cases where a node "thinks" a destination is attached to the
same link as itself, as it might have a PMTU lower than the link MTU." So a
node with discovery starts every path, on-link or not, at the first-hop MTU,
and a node without it uses 1280 for every destination. -/
def Ipv6InitialPmtu (discovery : Bool) (firstHopMtu estimate : Nat) : Prop :=
  if discovery then estimate = firstHopMtu else estimate = 1280

/-! ## The link's parameters (RFC 4861 6.3.2, 6.3.4)

For IPv6 the Prefix List, the Default Router List and next-hop choice stay in
the link with Neighbor Discovery. The link MTU and CurHopLimit cross up as
`StackBoundary.LinkParameters`, and IP uses the last values handed up.

RFC 4861 6.3.2, verbatim:

        LinkMTU        The MTU of the link.

        CurHopLimit    The default hop limit to be used when sending IP
                       packets.

RFC 4861 6.3.4, verbatim:

   If the received Cur Hop Limit value is non-zero, the host SHOULD set
   its CurHopLimit variable to the received value.
-/

/- RFC text (verbatim):
RFC 4861 6.3.4:
  If the received Cur Hop Limit value is non-zero, the host SHOULD set
  its CurHopLimit variable to the received value.

RFC 4861 4.2:
  A value of zero means unspecified (by this router).

RFC 8200 5:
  IPv6 requires that every link in the Internet have an MTU of 1280
  octets or greater.
-/
/-- The configuration after the link hands up its parameters `l`: the IPv6
link MTU is updated only when `l.linkMtu ≥ 1280` (RFC 8200 5 minimum link MTU)
and the hop limit of a send that names none is updated only when
`l.curHopLimit ≠ 0` (RFC 4861 4.2, 6.3.4: zero means unspecified). Nothing else
changes. -/
def HostConfig.withLinkParameters (cfg : HostConfig) (l : StackBoundary.LinkParameters) :
    HostConfig :=
  { cfg with
    mtu6 := if l.linkMtu ≥ 1280 then l.linkMtu else cfg.mtu6,
    defaultHopLimit := if l.curHopLimit ≠ 0 then l.curHopLimit else cfg.defaultHopLimit }

/-- IP takes the link's parameters `l` as its current values: from `cfg` to
`cfg'`. -/
def LinkParametersReceived (cfg : HostConfig) (l : StackBoundary.LinkParameters)
    (cfg' : HostConfig) : Prop :=
  cfg' = cfg.withLinkParameters l

/- RFC text (verbatim):
RFC 4861 6.3.4:
   If the MTU option is present, hosts SHOULD copy the option's value
   into LinkMTU so long as the value is greater than or equal to the
   minimum link MTU [IPv6] and does not exceed the maximum LinkMTU value
   specified in the link-type-specific document (e.g., [IPv6-ETHER]).

RFC 8200 5:
  IPv6 requires that every link in the Internet have an MTU of 1280
  octets or greater.
-/
/-- The IPv6 link MTU IP uses after the link hands up its parameters `l`,
capped at the configured interface maximum. A handed-up `LinkMTU` below
1280 octets (RFC 8200 5) leaves `current` in effect. When `current` is
`none`, the host uses the configured maximum. -/
def linkMtuAfter (configured : Nat) (current : Option Nat)
    (l : StackBoundary.LinkParameters) : Option Nat :=
  if 1280 ≤ l.linkMtu then some (min l.linkMtu configured) else current

/-- The configuration with the IPv6 link MTU `m` IP uses now (`none`: the
configured one). -/
def HostConfig.withLinkMtu6 (cfg : HostConfig) (m : Option Nat) : HostConfig :=
  { cfg with mtu6 := m.getD cfg.mtu6 }

end FictionetSpec.Ip.Host

end

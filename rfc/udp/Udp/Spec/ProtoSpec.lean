import Ip.Spec.WireSpec
import Udp.Spec.TunnelExt
import WirePrelude

import Udp.Spec.ProtoSpec.RfcText

section

namespace Udp

/-! ## Octets and big-endian integers -/

/-- An octet string on the wire (RFC 768, Format). -/
abbrev Bytes := List UInt8

/-- The same octets as the shared prelude's `Wire.Bytes`. -/
def toWire (b : Bytes) : Wire.Bytes := b.map (fun x => ⟨x.toBitVec⟩)

/-- A 16-bit field read in network byte order (most significant octet
first), the order of the RFC 768 header diagram. -/
def be16 (hi lo : UInt8) : Nat := Wire.beNat (toWire [hi, lo])

/-- The `w` octets of `n` in network byte order: 2 for the header fields
(RFC 768, Format), 4 for the IPv6 pseudo-header's 32-bit Upper-Layer
Packet Length (RFC 8200 8.1). -/
def beBytes (w n : Nat) : Bytes := (Wire.beBytes w n).map (fun x => ⟨x.bv⟩)

/-! ## IP context -/

/-- UDP's protocol number in IPv4 and its Next Header value in IPv6
("This is protocol 17", RFC 768, "Protocol Number"; "17 for UDP", RFC 8200
8.1). -/
def protocolNumber : UInt8 := 17

/-- Source and Destination Address fields of the IP header (RFC 768,
"IP Interface"). At an IPv6 sender, `routingAddrs` selects the final
destination for the checksum; at a recipient the header destination
already is the final destination (RFC 8200 8.1). -/
inductive IpAddrs where
  /-- IPv4: 32-bit source and destination addresses (RFC 768). -/
  | v4 (src dst : Bytes) (hs : src.length = 4) (hd : dst.length = 4)
  /-- IPv6: 128-bit source and destination addresses (RFC 8200 8.1). -/
  | v6 (src dst : Bytes) (hs : src.length = 16) (hd : dst.length = 16)

/-- Select the IPv6 checksum rules (RFC 8200 8.1). -/
def IpAddrs.isV6 : IpAddrs → Bool
  | .v4 .. => false
  | .v6 .. => true

/-- The IP header destination address (RFC 768, IP Interface). -/
def IpAddrs.dst : IpAddrs → Bytes
  | .v4 _ d _ _ => d
  | .v6 _ d _ _ => d

/-- The IP header source address (RFC 768, IP Interface). -/
def IpAddrs.src : IpAddrs → Bytes
  | .v4 s _ _ _ => s
  | .v6 s _ _ _ => s

/-- A Routing header address has 128 bits (RFC 8200 8.1). -/
abbrev Ipv6Address := { b : Bytes // b.length = 16 }

/-- At the sender, use the last address of an active Routing header
(`segmentsLeft > 0`), when present; when `segmentsLeft = 0` or no Routing
header is present, the IPv6 header Destination Address is already the final
destination. At a receiver the IPv6 header already contains the final
destination. IPv4 has no IPv6 Routing header.

RFC 8200 4.4 (Routing Header):
"Segments Left       8-bit unsigned integer.  Number of route
                     segments remaining, i.e., number of explicitly
                     listed intermediate nodes still to be visited
                     before reaching the final destination."
"If, while processing a received packet, a node encounters a Routing
header with an unrecognized Routing Type value, the required behavior
of the node depends on the value of the Segments Left field, as
follows:
   If Segments Left is zero, the node must ignore the Routing header
   and proceed to process the next header in the packet, whose type
   is identified by the Next Header field in the Routing header."

RFC 8200 8.1 (Upper-Layer Checksums):
"If the IPv6 packet contains a Routing header, the Destination Address
used in the pseudo-header is that of the final destination.  At the
originating node, that address will be in the last element of the
Routing header; at the recipient(s), that address will be in the
Destination Address field of the IPv6 header." -/
def routingAddrs (addrs : IpAddrs) (route : List Ipv6Address)
    (segmentsLeft : Nat := route.length) : IpAddrs :=
  if 0 < segmentsLeft then
    match addrs, route.getLast? with
    | .v6 s _ hs _, some d => .v6 s d.val hs d.property
    | _, _ => addrs
  else
    addrs

/-- The pseudo-header conceptually prefixed to the datagram for the
checksum. `len` is the UDP Length field.

* IPv4 (RFC 768): source address, destination address, a zero octet,
  the protocol, and the 16-bit UDP length.
* IPv6 (RFC 8200 8.1): source address, final destination address, the
  32-bit Upper-Layer Packet Length, three zero octets, and the Next
  Header value 17. For UDP the length used is the Length field of the
  UDP header ("for such protocols, that is the length used in the
  pseudo-header"). -/
def pseudoHeader : IpAddrs → Nat → Bytes
  | .v4 s d _ _, len => s ++ d ++ [0, protocolNumber] ++ beBytes 2 len
  | .v6 s d _ _, len => s ++ d ++ beBytes 4 len ++ [0, 0, 0, protocolNumber]

/-! ## The checksum (RFC 768 "Fields", RFC 9293 3.1) -/

/-- Replace the checksum field (octets 6 and 7) with zeros, as done
while computing the checksum (RFC 9293 3.1, which RFC 768 adopts:
"This checksum procedure is the same as is used in TCP"). -/
def zeroChecksumField (dg : Bytes) : Bytes := dg.take 6 ++ [0, 0] ++ dg.drop 8

/-- The checksum of a datagram `dg` (header and data, exactly Length
octets): "the 16-bit one's complement of the one's complement sum of a
pseudo header of information from the IP header, the UDP header, and
the data, padded with zero octets at the end (if necessary)" (RFC 768),
with the checksum field taken as zero (RFC 9293 3.1). That is the
Internet checksum, `Wire.internetChecksum` (RFC 1071). The pseudo-header
length is `dg.length`, which equals the Length field of a valid
datagram. -/
def computedChecksum (addrs : IpAddrs) (dg : Bytes) : Nat :=
  Wire.internetChecksum (toWire (pseudoHeader addrs dg.length ++ zeroChecksumField dg))

/-- The value placed in the Checksum field for a computed checksum `c`:
"If the computed checksum is zero, it is transmitted as all ones"
(RFC 768); "if that computation yields a result of zero, it must be
changed to hex FFFF" (RFC 8200 8.1); "it must transmit the checksum as
all 1's (65535)" (RFC 1122 4.1.3.4). -/
def transmittedChecksum (c : Nat) : Nat := if c = 0 then 65535 else c

/-- A Checksum field value of zero means "the transmitter generated no
checksum" (RFC 768). -/
def noChecksum : Nat := 0

/-! ## Header fields (RFC 768 "Format", "Fields") -/

/-- The four 16-bit fields of the 8-octet header (RFC 768, Format). -/
structure Header where
  srcPort : Nat
  dstPort : Nat
  length : Nat
  checksum : Nat
  deriving DecidableEq, Repr

/-- The header size in octets (RFC 768: "the minimum value of the
length is eight"). -/
def headerLen : Nat := 8

/-- The largest Length value: Length is a 16-bit field (RFC 768). -/
def maxLength : Nat := 65535

/-- Read the header from the first eight octets (RFC 768, Format).
`none` exactly when fewer than eight octets are present. -/
def parseHeader : Bytes → Option Header
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
    some { srcPort := be16 b0 b1, dstPort := be16 b2 b3,
           length := be16 b4 b5, checksum := be16 b6 b7 }
  | _ => none

/-- The datagram proper: "Length is the length in octets of this user
datagram including this header and the data" (RFC 768). Octets of the
IP payload past Length are not part of the datagram. -/
def datagramBytes (b : Bytes) (h : Header) : Bytes := b.take h.length

/-- The data octets after the header (RFC 768, Format and Fields). -/
def datagramData (b : Bytes) (h : Header) : Bytes := (datagramBytes b h).drop headerLen

/-! ## Meaning of a datagram -/

/-- The meaning of the Source Port field: "an optional field, when
meaningful, it indicates the port of the sending process, and may be
assumed to be the port to which a reply should be addressed in the
absence of any other information. If not used, a value of zero is
inserted" (RFC 768). -/
def replyPort (srcPort : Nat) : Option Nat := if srcPort = 0 then none else some srcPort

/-- A tunnel mode carries the mandatory application contract, rather
than a global bypass of checksum validation (RFC 8200 8.1; RFC 6936
section 5). Port enablement is represented separately in each direction.
`addressesValid` is the tunnel application's own check of a received
packet's addresses: "A UDP application MUST check that the source and
destination IPv6 addresses are valid for any packets with a UDP
zero-checksum and MUST discard any packet for which this check fails"
(RFC 8085 3.4.1). -/
structure TunnelMode where
  assessment : TunnelAssessment
  requirements : TunnelRequirements assessment
  addressesValid : IpAddrs → Bool

/-- One enablement of zero-checksum mode: a transported protocol and the
port or port range it is enabled for.

"Transported protocols that enable the use of zero UDP checksum MUST enable
this only for a specific port or port range." (RFC 6936 section 5, item 1).
"Therefore, a zero UDP checksum needs to be enabled only for individual ports
using an explicit request by the application.  In this case, applications
using other ports would maintain the current IPv6 behavior, discarding
incoming datagrams with a zero UDP checksum." (RFC 6936 section 3.5).
RFC 8085 5.1: "A UDP receiver SHOULD NOT bind to port zero."

A single port is the range with `low = high`. `specific`: the range leaves some
usable nonzero port (`1..65535`) out, so no single enablement covers every
usable port. -/
structure TunnelEnable where
  mode : TunnelMode
  low : Nat
  high : Nat
  ordered : low ≤ high
  inRange : high < 65536
  specific : ¬ (low ≤ 1 ∧ high = 65535)

/-- A node's tunnel configuration in one direction: the set of ports enabled
to send, or to receive, datagrams with a zero UDP checksum.

RFC 6936 section 3.5: "Therefore, a zero UDP checksum needs to be enabled only
for individual ports using an explicit request by the application.  In this
case, applications using other ports would maintain the current IPv6 behavior,
discarding incoming datagrams with a zero UDP checksum."

RFC 6936 section 4, item 3: "IPv6 nodes MUST provide a way for the
application/protocol to indicate the set of ports that will be enabled to send
datagrams with a zero UDP checksum."

RFC 6936 section 4, item 6: "IPv6 nodes MUST provide a way for the
application/protocol to indicate the set of ports that will be enabled to
receive datagrams with a zero UDP checksum."

RFC 6936 section 5, item 1: "Transported protocols that enable the use of zero
UDP checksum MUST enable this only for a specific port or port range."

RFC 8085 5.1: "A UDP receiver SHOULD NOT bind to port zero."

`notGlobal`: some usable nonzero 16-bit port (`1 ≤ port < 65536`) is not
covered by any entry, so combining several ranges can never enable zero
checksum globally across all usable ports `1..65535`. The empty configuration
(`noTunnelPorts`) is ordinary UDP on every port. -/
structure TunnelPorts where
  entries : List TunnelEnable
  notGlobal : ∃ port, 1 ≤ port ∧ port < 65536 ∧
    entries.find? (fun e => decide (e.low ≤ port ∧ port ≤ e.high)) = none

/-- No port is enabled by default (RFC 6936 section 4, items 2 and 5:
"2. IPv6 nodes SHOULD, by default, NOT allow the zero UDP checksum method for
transmission."
"5. The default IPv6 node receiver behavior MUST be to discard all IPv6 packets
carrying datagrams with a zero UDP checksum."). -/
def noTunnelPorts : TunnelPorts := ⟨[], ⟨1, by decide, by decide, rfl⟩⟩

/-- The tunnel mode a port is enabled for: that of the first enablement
whose range holds the port. -/
def TunnelPorts.modeAt (ports : TunnelPorts) (port : Nat) : Option TunnelMode :=
  (ports.entries.find? (fun e => decide (e.low ≤ port ∧ port ≤ e.high))).map (·.mode)

/-- A port is explicitly enabled for a tunnel satisfying its
application contract (RFC 8200 8.1; RFC 6936 section 4, items 3 and 6). -/
def TunnelEnabled (ports : TunnelPorts) (port : Nat) : Prop :=
  (ports.modeAt port).isSome = true

/-- What a receiver delivers for an accepted datagram: the data octets,
the source port (as its meaning, `replyPort`: no port when the field is
zero) and source address (RFC 768, "User Interface": "receive
operations ... that return the data octets and an indication of source
port and source address"), the destination port (RFC 768, "Destination
Port has a meaning within the context of a particular internet
destination address"), and the specific destination address (RFC 1122
4.1.3.5: "its specific-destination address MUST be passed up"). -/
structure Delivered where
  /-- The port to reply to, or `none` when the Source Port field is zero
  ("If not used, a value of zero is inserted", RFC 768). -/
  srcPort : Option Nat
  dstPort : Nat
  data : Bytes
  addrs : IpAddrs
  /-- False when the datagram carried a zero Checksum field and so was
  not checked (RFC 768). -/
  checksummed : Bool
  /-- The IP layer's specific destination, distinct from the wire
  multicast/broadcast destination (RFC 1122 3.2.1.3 and 4.1.3.5); none
  when the arrival interface has no address (`SpecificDestinationValid`). -/
  specificDestination : Option Bytes := some addrs.dst

/-! ## Receiving -/

/-- IP-interface and application facts (RFC 768, IP Interface;
RFC 1122 4.1.3.4 and 4.1.3.5; RFC 6936 section 4). -/
structure RecvCtx where
  /-- Addresses from the IP header (RFC 768 "IP Interface"). -/
  addrs : IpAddrs
  /-- The IP source address is invalid for UDP, e.g. broadcast or
  multicast (RFC 1122 4.1.3.6). Decided by the IP address rules. -/
  sourceInvalid : Bool
  /-- The application asked that datagrams without a checksum be
  discarded: "An application MAY optionally be able to control whether
  UDP datagrams without checksums should be discarded or passed to the
  application" (RFC 1122 4.1.3.4). RFC 768 makes a zero checksum a
  legal datagram ("An all zero transmitted checksum value means that
  the transmitter generated no checksum"), so the default is `false`:
  such a datagram is passed up. -/
  refuseNoChecksum : Bool := false
  /-- Independently enabled receiving ports (RFC 6936 section 4,
  items 5 and 6). A send setting never enables reception. -/
  tunnelPorts : TunnelPorts := noTunnelPorts
  /-- Specific-destination address returned by IP: for unicast the
  header destination; for IPv4 multicast/broadcast an address assigned
  to the incoming physical interface, or none when no address is assigned
  to it (RFC 1122 3.2.1.3, 4.1.3.5; `SpecificDestinationValid`).
  This is an IP-interface fact, not an address used in the checksum. -/
  specificDestination : Option Bytes := some addrs.dst
  /-- Addresses assigned to the incoming physical interface, supplied
  by IP for IPv4 group delivery (RFC 1122 3.2.1.3). -/
  interfaceAddresses : List Bytes := []
  /-- IP's subnet-dependent broadcast classification (RFC 1122
  3.2.1.3). Limited broadcast and multicast are recognized below without
  relying on this fact. -/
  destinationIsBroadcast : Bool := false

/-- Specific-destination delivery must agree with the IP interface:
IPv4 group destinations select an assigned incoming-interface address;
unicast uses the header destination (RFC 1122 3.2.1.3 and 4.1.3.5).
IPv6 specific-destination conventions are outside RFC 1122; preserve
the received IPv6 destination (RFC 768, IP Interface; RFC 8200 8.1).

RFC 1122 3.2.1.3: "The specific-destination address is defined to be the
destination address in the IP header unless the header contains a broadcast
or multicast address, in which case the specific-destination is an IP
address assigned to the physical interface on which the datagram arrived."

A host that has no address yet still receives broadcasts: it is destined for
the host when its destination is "an IP broadcast address valid for the
connected network" (RFC 1122 3.2.1.3), and a host learning its address
receives its answers that way. RFC 2131 2: "In the case of a client using
DHCP for initial configuration (before the client's TCP/IP software has been
completely configured), DHCP requires creative use of the client's TCP/IP
software and liberal interpretation of RFC 1122. The TCP/IP software SHOULD
accept and forward to the IP layer any IP packets delivered to the client's
hardware address before the IP address is configured". When no address is
assigned to the physical interface, the definition above names no address, so
there is no specific destination to pass (`none`). A group destination has
none exactly then. -/
def SpecificDestinationValid (ctx : RecvCtx) : Prop :=
  match ctx.addrs with
  | .v4 _ dst _ _ =>
      if ctx.destinationIsBroadcast = true ∨ dst = [255, 255, 255, 255] ∨
          (224 ≤ (dst.headD 0).toNat ∧ (dst.headD 0).toNat < 240) then
        (∃ sd, ctx.specificDestination = some sd ∧ sd.length = 4 ∧ sd ∈ ctx.interfaceAddresses) ∨
          (ctx.specificDestination = none ∧ ∀ a ∈ ctx.interfaceAddresses, a.length ≠ 4)
      else ctx.specificDestination = some dst
  | .v6 _ dst _ _ => ctx.specificDestination = some dst

/-- RFC 1122 4.1.3.4 permits an IPv4 application to refuse absent
checksums. IPv6 reception is selected per port instead: an enabled
tunnel port accepts zero checksums (RFC 6936 section 4, items 5 to 8). -/
def RefusesNoChecksum (ctx : RecvCtx) : Bool :=
  !ctx.addrs.isV6 && ctx.refuseNoChecksum

/-- Local rejection reasons, not UDP wire error codes (RFC 768).
Bad nonzero checksums require silent discard (RFC 1122 4.1.3.4).
ICMP behavior is outside this datagram relation; the RFCs do not assign
a universal diagnostic ordering to these reasons. -/
inductive RecvError where
  /-- Fewer than eight octets: no complete header (RFC 768 format). -/
  | truncatedHeader
  /-- Length below eight: "the minimum value of the length is eight"
  (RFC 768). -/
  | lengthBelowMinimum
  /-- Length larger than the octets IP delivered: the datagram is
  incomplete (RFC 768, Length is the length of the datagram). -/
  | lengthExceedsPayload
  /-- Checksum non-zero and wrong: "UDP MUST silently discard the
  datagram" (RFC 1122 4.1.3.4). -/
  | checksumMismatch
  /-- Zero checksum on an IPv6 port without tunnel enablement
  (RFC 8200 8.1; RFC 6936 section 4, items 5 and 6). -/
  | zeroChecksumIPv6
  /-- Zero checksum on an enabled IPv6 tunnel port, from or to an address
  the tunnel application's check refuses: the application "MUST discard
  any packet for which this check fails" (RFC 8085 3.4.1). -/
  | zeroChecksumAddresses
  /-- Zero checksum where it is permitted, discarded because the
  application asked for it (`RecvCtx.refuseNoChecksum`): "An
  application MAY optionally be able to control whether UDP datagrams
  without checksums should be discarded or passed to the application"
  (RFC 1122 4.1.3.4). -/
  | noChecksumRefused
  /-- Invalid IP source address: the datagram "must be discarded by UDP
  or by the IP layer" (RFC 1122 4.1.3.6). -/
  | invalidSource
  deriving DecidableEq, Repr

/-- A rejection has two log observations.
* `logged`: the discard was added to the standard log, under its selected
  reason `e`.
* `zeroChecksumLogged`: the IPv6 zero-checksum error was logged (RFC 8200
  8.1: "should log the error"), identified apart from the standard log:
  "IPv6 nodes MAY separately identify received UDP datagrams that are
  discarded with a zero UDP checksum. They SHOULD NOT add these to the
  standard log" (RFC 6936 section 4, item 9).
Multiple defects can coexist. RFC 6936 section 4 item 8 forbids
zero-checksum logging on an enabled tunnel port, while permitting logging
of independent defects. -/
inductive Outcome where
  | accept (d : Delivered)
  | reject (e : RecvError) (logged : Bool) (zeroChecksumLogged : Bool)

/-- Length is consistent with the octets present: at least the header
size and at most the octets IP delivered (RFC 768). -/
def LengthOk (b : Bytes) (h : Header) : Prop :=
  headerLen ≤ h.length ∧ h.length ≤ b.length

/-- IPv4 permits an absent checksum (RFC 768). IPv6 permits it only on
an explicitly enabled tunnel receive port (RFC 8200 8.1; RFC 6936
section 4, items 5 and 6). -/
def ZeroChecksumPermitted (ctx : RecvCtx) (dstPort : Nat) : Prop :=
  ctx.addrs.isV6 = false ∨ TunnelEnabled ctx.tunnelPorts dstPort

/-- Over IPv6, the tunnel application of the enabled port finds the
packet's source and destination addresses valid: "A UDP application MUST
check that the source and destination IPv6 addresses are valid for any
packets with a UDP zero-checksum and MUST discard any packet for which
this check fails" (RFC 8085 3.4.1). IPv4 has no such check: "These
additional design requirements for using a zero IPv6 UDP checksum are not
present for IPv4". -/
def ZeroChecksumAddressesValid (ctx : RecvCtx) (dstPort : Nat) : Prop :=
  ctx.addrs.isV6 = false ∨
    ((ctx.tunnelPorts.modeAt dstPort).any (fun m => m.addressesValid ctx.addrs)) = true

/-- A non-zero Checksum field is correct: it is the value a sender
would place for this datagram and these addresses. Equivalently (RFC
1122 4.1.3.4, "zero and 65535 are equivalent in 1's complement
arithmetic"), the one's complement sum over pseudo-header and datagram
with the received field in place is all ones. -/
def ChecksumMatches (ctx : RecvCtx) (b : Bytes) (h : Header) : Prop :=
  h.checksum = transmittedChecksum (computedChecksum ctx.addrs (datagramBytes b h))

instance (ctx : RecvCtx) (b : Bytes) (h : Header) : Decidable (ChecksumMatches ctx b h) :=
  inferInstanceAs (Decidable (_ = _))

/-- The rule named by `e` applies to input `b`, so discarding it with
reason `e` is allowed. When several rules apply, the RFCs fix no order,
so any of them may be reported. -/
def RejectAllowed (ctx : RecvCtx) (b : Bytes) : RecvError → Prop
  | .truncatedHeader => parseHeader b = none
  | .lengthBelowMinimum => ∃ h, parseHeader b = some h ∧ h.length < headerLen
  | .lengthExceedsPayload => ∃ h, parseHeader b = some h ∧ b.length < h.length
  | .checksumMismatch =>
      ∃ h, parseHeader b = some h ∧ LengthOk b h ∧ h.checksum ≠ noChecksum ∧
        ¬ ChecksumMatches ctx b h
  | .zeroChecksumIPv6 =>
      ∃ h, parseHeader b = some h ∧ h.checksum = noChecksum ∧
        ¬ ZeroChecksumPermitted ctx h.dstPort
  | .zeroChecksumAddresses =>
      ∃ h, parseHeader b = some h ∧ h.checksum = noChecksum ∧
        ZeroChecksumPermitted ctx h.dstPort ∧ ¬ ZeroChecksumAddressesValid ctx h.dstPort
  | .noChecksumRefused =>
      ∃ h, parseHeader b = some h ∧ h.checksum = noChecksum ∧ ZeroChecksumPermitted ctx h.dstPort ∧
        RefusesNoChecksum ctx = true
  | .invalidSource => ctx.sourceInvalid = true

/-- Accepting `b` as `d` is allowed exactly when the header is present,
Length is consistent, the source is valid, the checksum is either
present and correct or absent where absence is permitted, the tunnel
application's address check passes (RFC 8085 3.4.1) and the
application has not asked to discard such datagrams, and `d` is the
datagram's meaning. Octets IP delivered past Length are not part of the
datagram ("Length is the length in octets of this user datagram
including this header and the data", RFC 768): they are ignored, and no
rule allows discarding a datagram because of them. -/
def AcceptAllowed (ctx : RecvCtx) (b : Bytes) (d : Delivered) : Prop :=
  ∃ h, parseHeader b = some h ∧ LengthOk b h ∧ ctx.sourceInvalid = false ∧
    ((h.checksum ≠ noChecksum ∧ ChecksumMatches ctx b h ∧ d.checksummed = true) ∨
     (h.checksum = noChecksum ∧ ZeroChecksumPermitted ctx h.dstPort ∧
       ZeroChecksumAddressesValid ctx h.dstPort ∧ RefusesNoChecksum ctx = false ∧
       d.checksummed = false)) ∧
    d.srcPort = replyPort h.srcPort ∧ d.dstPort = h.dstPort ∧ d.data = datagramData b h ∧
    d.addrs = ctx.addrs ∧ d.specificDestination = ctx.specificDestination ∧
    SpecificDestinationValid ctx

/-- A prohibited IPv6 zero checksum is an error independently of the
selected discard reason (RFC 8200 8.1; RFC 6936 section 4, item 8). -/
def ZeroChecksumError (ctx : RecvCtx) (b : Bytes) : Prop :=
  ∃ h, parseHeader b = some h ∧ h.checksum = noChecksum ∧
    ctx.addrs.isV6 = true ∧ ¬ TunnelEnabled ctx.tunnelPorts h.dstPort

/-- UDP reception, including independent zero-checksum logging. That
error can be logged only on an unconfigured IPv6 port: "A port for which
the zero UDP checksum has been enabled MUST NOT log the datagram solely
because the checksum value is zero" (RFC 6936 section 4, item 8). -/
def Receive (ctx : RecvCtx) (b : Bytes) : Outcome → Prop
  | .accept d => AcceptAllowed ctx b d
  | .reject e _ zeroLogged => RejectAllowed ctx b e ∧
      (zeroLogged = false ∨ ZeroChecksumError ctx b)

/-- The receive rule with its SHOULDs added: an allowed outcome, and
* a discard for a zero checksum over IPv6 is logged: "IPv6 receivers must
  discard UDP packets containing a zero checksum and should log the
  error" (RFC 8200 8.1; RFC 6936 section 4, item 8: "This remains the case
  for any datagram received on a port that does not explicitly enable
  processing of a zero UDP checksum");
* that log is apart from the standard log, which does not get a discard
  whose reason is the zero checksum: "They SHOULD NOT add these to the
  standard log" (RFC 6936 section 4, item 9).
The first condition depends on the packet, not the selected rejection
reason. Enabled tunnel ports are excepted (RFC 6936 section 4, item 8);
other defects may still be logged. -/
def ReceiveRecommended (ctx : RecvCtx) (b : Bytes) (o : Outcome) : Prop :=
  Receive ctx b o ∧
  (ZeroChecksumError ctx b → ∀ e logged zeroLogged, o = .reject e logged zeroLogged →
    zeroLogged = true ∧ (e = .zeroChecksumIPv6 → logged = false))

/-! ## ICMPv6 messages about zero-checksum datagrams (RFC 6936 section 4, item 10) -/

/-- What an ICMPv6 message quotes of the packet it reports: the addresses
of its IPv6 header and the ports of its UDP header.

RFC 4443 2.4 (c): "Every ICMPv6 error message (type < 128) MUST include as much
of the IPv6 offending (invoking) packet (the packet that caused the error) as
possible without making the error message packet exceed the minimum IPv6 MTU
[IPv6]." -/
structure IcmpQuote where
  addrs : IpAddrs
  srcPort : Nat
  dstPort : Nat

/-- The check that the reported packet came from this node: its source
address is one of the node's and its source port is one the node sends
from ("e.g., validating the address and port numbers in the ICMPv6 message
body", RFC 6936 section 4, item 10). -/
def IcmpQuote.Originated (q : IcmpQuote) (localAddresses : List Bytes) (sends : Nat → Prop) :
    Prop :=
  q.addrs.src ∈ localAddresses ∧ sends q.srcPort

/-- "IPv6 nodes that receive ICMPv6 messages that refer to packets with a
zero UDP checksum MUST provide appropriate checks concerning the
consistency of the reported packet to verify that the reported packet
actually originated from the node, before acting upon the information"
(RFC 6936 section 4, item 10). `zeroChecksum`: the reported packet had a
zero UDP checksum. `acted`: the node acted on the message. -/
def IcmpActAllowed (q : IcmpQuote) (zeroChecksum : Bool) (localAddresses : List Bytes)
    (sends : Nat → Prop) (acted : Bool) : Prop :=
  q.addrs.isV6 = true → zeroChecksum = true → acted = true → q.Originated localAddresses sends

/-! ## Sending -/

/-- A datagram an application asks to send (RFC 768, "User Interface":
"specifying the data, source and destination ports and addresses"). -/
structure Datagram where
  /-- Zero when not used (RFC 768). -/
  srcPort : Nat
  dstPort : Nat
  data : Bytes

open FictionetSpec.Ip (Ipv4Option decodeIpv4Option frameIpv4Options natBytes) in
/-- The addresses that the checksum of a datagram sent with the IPv4 options `options` covers. While a source
route is not used up, the IP header names the next hop, and the final destination is the last address of the route
("the next address in the source route replaces the address in the destination address field", RFC 791 3.1). -/
def sourceRouted (addrs : IpAddrs) (options : Bytes) : IpAddrs :=
  match addrs, (frameIpv4Options 20 options).items.findSome? (routeEnd <| decodeIpv4Option ·.2) with
  | .v4 s _ hs _, some final => .v4 s (natBytes 4 final.toNat) hs (by simp [natBytes])
  | _, _ => addrs
where
  /-- The last address of a source route that is not used up. -/
  routeEnd (option : Ipv4Option) : Option (BitVec 32) :=
    match option with
    | .looseSourceRoute _ route | .strictSourceRoute _ route =>
      if option.incompleteRoute then route.getLast? else none
    | _ => none

/-- IP-interface and application facts (RFC 768, IP Interface;
RFC 1122 4.1.3.4; RFC 6936 section 4). -/
structure SendCtx where
  /-- Actual Source and Destination Address fields of the sending IP
  header, before Routing header destination selection (RFC 8200 8.1). -/
  addrs : IpAddrs
  /-- The application turned checksums off. "An application MAY
  optionally be able to control whether a UDP checksum will be
  generated, but it MUST default to checksumming on" (RFC 1122
  4.1.3.4), so the default is `false`. Over IPv6 it has no effect:
  omission uses the separate per-port tunnel setting (RFC 8200 8.1;
  RFC 6936 section 4, item 3). -/
  checksumOff : Bool := false
  /-- Actual Routing header addresses in wire order (RFC 8200 4.4, 8.1).
  The empty list represents absence of a Routing header address list. -/
  route : List Ipv6Address := []
  /-- The Routing header's `Segments Left` field (RFC 8200 4.4): when zero,
  the Routing header has no remaining segments and the IPv6 header Destination
  Address is already the final destination. Defaults to `route.length`. -/
  routeSegmentsLeft : Nat := route.length
  /-- Independently enabled sending ports (RFC 6936 section 4, item 3). -/
  tunnelPorts : TunnelPorts := noTunnelPorts
  /-- The ports the receiving endpoint of the flow has enabled, a fact of
  the tunnel's deployment: zero-checksum use "needs to be enabled at the
  sending and receiving endpoints for a UDP flow" (RFC 6936 section 5,
  item 1). -/
  receiverTunnelPorts : TunnelPorts := noTunnelPorts
  /-- The application can require a calculated checksum on this
  individual datagram, even in tunnel mode (RFC 6936 section 4, item 4). -/
  requireChecksum : Bool := false
  /-- The IP options that go with it (RFC 1122 4.1.3.2). -/
  options : Bytes := []

/-- Derive the pseudo-header addresses from the sending IPv6 header
and its Routing header (RFC 8200 4.4, 8.1, first bullet), or from the
IPv4 header and its source route (`sourceRouted`). -/
def SendCtx.checksumAddrs (ctx : SendCtx) : IpAddrs :=
  sourceRouted (routingAddrs ctx.addrs ctx.route ctx.routeSegmentsLeft) ctx.options

/-- Omission is permitted for IPv4 when requested (RFC 768; RFC 1122 4.1.3.4),
or for IPv6 when enabled for a specific tunnel protocol at both the sending
endpoint (by socket source port or by pre-assigned static destination port)
and the receiving endpoint's destination port, with both endpoints agreeing on
the transported protocol. A per-datagram checksum request overrides either
choice.

RFC 6936 section 4, item 3: "IPv6 nodes MUST provide a way for the
application/protocol to indicate the set of ports that will be enabled to send
datagrams with a zero UDP checksum.  This may be implemented by enabling a
transport mode using a socket API call when the socket is established, or by a
similar mechanism.  It may also be implemented by enabling the method for a
pre-assigned static port used by a specific tunnel protocol."

RFC 6936 section 4, item 4: "IPv6 nodes MUST provide a method to allow an
application/ protocol to indicate that a particular UDP datagram is required to
be sent with a UDP checksum.  This needs to be allowed by the operating system
at any time (e.g., to send keepalive datagrams), not just when a socket is
established in zero checksum mode."

RFC 6936 section 5, item 1: "Transported protocols that enable the use of zero
UDP checksum MUST enable this only for a specific port or port range.  This
needs to be enabled at the sending and receiving endpoints for a UDP flow." -/
def MayOmitChecksum (ctx : SendCtx) (srcPort dstPort : Nat) : Prop :=
  ctx.requireChecksum = false ∧
  ((ctx.addrs.isV6 = false ∧ ctx.checksumOff = true) ∨
   (ctx.addrs.isV6 = true ∧
     ∃ mSend mRecv,
       (ctx.tunnelPorts.modeAt srcPort = some mSend ∨
         ctx.tunnelPorts.modeAt dstPort = some mSend) ∧
       ctx.receiverTunnelPorts.modeAt dstPort = some mRecv ∧
       mSend.assessment.protocol = mRecv.assessment.protocol))

/-- The header and data with a given Checksum field (RFC 768, Format). -/
def layout (d : Datagram) (checksum : Nat) : Bytes :=
  beBytes 2 d.srcPort ++ beBytes 2 d.dstPort ++ beBytes 2 (headerLen + d.data.length) ++
    beBytes 2 checksum ++ d.data

/-- `out` is an allowed encoding of `d`:
* both ports fit their 16-bit fields (RFC 768 format),
* header plus data fit the 16-bit Length field (RFC 768),
* Length is exactly header plus data, and `out` is exactly the header
  followed by the data, nothing after (RFC 768 "Length"),
* the Checksum field is the transmitted form of the computed checksum
  (RFC 768, RFC 8200 8.1), or zero where omission is allowed. -/
def Encodes (ctx : SendCtx) (d : Datagram) (out : Bytes) : Prop :=
  d.srcPort < 65536 ∧ d.dstPort < 65536 ∧ headerLen + d.data.length ≤ maxLength ∧
  ∃ x, out = layout d x ∧
    (x = transmittedChecksum (computedChecksum ctx.checksumAddrs (layout d 0)) ∨
     (x = noChecksum ∧ MayOmitChecksum ctx d.srcPort d.dstPort))

/-- An encoding with the SHOULD NOT of RFC 8085 5.1 added: "A UDP sender
SHOULD NOT use a source port value of zero." (RFC 8085 5.1). RFC 768 allows
the zero ("If not used, a value of zero is inserted"), so `Encodes` alone
permits it; this is the recommended behavior. -/
def EncodesRecommended (ctx : SendCtx) (d : Datagram) (out : Bytes) : Prop :=
  Encodes ctx d out ∧ d.srcPort ≠ 0

/-! ## The header octets, and what IP supplies

RFC 768, IP Interface: from IP, UDP takes the payload of a protocol-17
packet, with the source and destination addresses and the protocol field
(`RecvCtx`); to IP, it gives a datagram's octets with the addresses
(`SendCtx`). This section reads and writes the eight header octets of
RFC 768 Format (`decodeHeader`, `headerBytes`) and relates them to the
receive rule (`Receive`) and the sending rule (`Encodes`) above. These
definitions combine the rules above and add no requirement. -/

/-- What IP must supply with a received payload: a specific destination that
agrees with the interface the datagram came in on (RFC 1122 3.2.1.3 and
4.1.3.5). Every other `RecvCtx` field is taken as IP or the application
gives it. -/
def IpDelivery (ctx : RecvCtx) : Prop := SpecificDestinationValid ctx

/-- Reading the header: the header of the first eight octets, or the
rejection the RFCs give when there is none (RFC 768 Format: fewer than eight
octets) or its Length is below eight (RFC 768 Fields). -/
def decodeHeader (b : Bytes) : Except RecvError Header :=
  match parseHeader b with
  | none => .error .truncatedHeader
  | some h => if h.length < headerLen then .error .lengthBelowMinimum else .ok h

/-- The header's eight octets: four 16-bit fields, most significant octet
first (RFC 768 Format). -/
def headerBytes (h : Header) : Bytes :=
  beBytes 2 h.srcPort ++ beBytes 2 h.dstPort ++ beBytes 2 h.length ++ beBytes 2 h.checksum

/-- A header that can be written: each field fits its 16 bits and Length is
at least eight (RFC 768 Format and Fields). -/
def Header.Writable (h : Header) : Prop :=
  h.srcPort < 65536 ∧ h.dstPort < 65536 ∧ headerLen ≤ h.length ∧ h.length < 65536 ∧
    h.checksum < 65536

/-- A datagram fits the header: both ports fit 16 bits and header plus data
fit the 16-bit Length field (RFC 768 Format and Fields). -/
def Datagram.Fits (d : Datagram) : Prop :=
  d.srcPort < 65536 ∧ d.dstPort < 65536 ∧ headerLen + d.data.length ≤ maxLength

@[simp] theorem length_beBytes (w n : Nat) : (beBytes w n).length = w := by
  simp [beBytes]

@[simp] theorem length_headerBytes (h : Header) : (headerBytes h).length = headerLen := by
  simp [headerBytes, headerLen]

end Udp

end

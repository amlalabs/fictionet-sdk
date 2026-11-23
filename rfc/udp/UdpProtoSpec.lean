import WirePrelude

/-
UDP wire specification, written from the RFC text alone.

MUST and MUST NOT index. Every mandatory requirement on one UDP datagram
in scope, including the lowercase "must" of RFC 8200 8.1 and RFC 1122
4.1.3.4 and 4.1.3.6 and the mandatory statements of RFC 768, which
predates the keywords. Names are in `Udp`. Requirements on the port
table, ICMP and the application interface (RFC 1122 4.1.3.1 to 4.1.3.3,
4.1.4; RFC 6633 5) are host behavior, stated and indexed in
`UdpHostSpec` (`Udp.Host`). The exclusions listed under "Left out" below
still apply.

| RFC section | Mandatory requirement | Definition stating it |
| --- | --- | --- |
| 768 Format, Fields | Header of four 16-bit fields, most significant octet first: source port, destination port, Length, checksum | `Header`, `parseHeader`, `be16`, `beBytes`, `layout` |
| 768 Fields | Length counts header and data and is at least eight; octets past Length are not part of the datagram | `headerLen`, `maxLength`, `LengthOk`, `datagramBytes`, `datagramData`, `RejectAllowed`, `Encodes` |
| 768 Fields; 9293 3.1 | Checksum: one's complement of the one's complement sum over pseudo-header, header and data padded to 16 bits, with the checksum field taken as zero | `zeroChecksumField`, `computedChecksum`, `Wire.internetChecksum` |
| 768 Fields, Protocol Number; 8200 8.1 | IPv4 pseudo-header: source, destination, zero, protocol 17, UDP Length | `pseudoHeader`, `protocolNumber`, `beBytes` |
| 768 Fields; 1122 4.1.3.4; 8200 8.1 | A computed zero checksum is transmitted as all ones | `transmittedChecksum`, `Encodes` |
| 768 Fields | A zero checksum field means none was generated | `noChecksum`, `AcceptAllowed`, `Delivered.checksummed` |
| 768 Fields | A zero source port means no reply port | `replyPort`, `Delivered.srcPort` |
| 768 User Interface | Receive gives data, source port and source address | `Delivered`, `AcceptAllowed` |
| 1122 4.1.3.4 | Generate and validate checksums | `Encodes`, `ChecksumMatches`, `AcceptAllowed` |
| 1122 4.1.3.4 | Checksumming defaults to on | `SendCtx.checksumOff` (default `false`), `MayOmitChecksum` |
| 1122 4.1.3.4 | Silently discard a datagram whose checksum is nonzero and invalid | `RejectAllowed`, `RecvError.checksumMismatch`, `AcceptAllowed` |
| 1122 4.1.3.5 | Pass the specific-destination address up | `Delivered.specificDestination`, `RecvCtx.specificDestination`, `SpecificDestinationValid`, `AcceptAllowed` |
| 1122 4.1.3.6 | Discard a datagram from an invalid source, by UDP or by IP | `RecvCtx.sourceInvalid`, `RecvError.invalidSource`, `RejectAllowed`, `AcceptAllowed` |
| 8200 8.1 | IPv6 pseudo-header: 128-bit addresses, final destination (last Routing header address at the sender, the header destination at the receiver), 32-bit UDP Length, next header 17 | `pseudoHeader`, `beBytes`, `routingAddrs`, `SendCtx.checksumAddrs` |
| 8200 8.1 | An IPv6 sender computes the checksum (except an enabled tunnel port) | `Encodes`, `MayOmitChecksum` |
| 8200 8.1 | An IPv6 receiver discards a zero checksum (except an enabled tunnel port) | `ZeroChecksumPermitted`, `RecvError.zeroChecksumIPv6`, `RejectAllowed`, `AcceptAllowed` |
| 8200 8.1 | Zero-checksum mode follows RFC 6936 | `TunnelMode`, `TunnelEnabled`, `TunnelPorts` |
| 6936 4 item 3 | A way to enable sending zero checksums on given ports | `SendCtx.tunnelPorts`, `MayOmitChecksum` |
| 6936 4 item 4 | A way to require a checksum on one datagram, at any time | `SendCtx.requireChecksum`, `MayOmitChecksum` |
| 6936 4 item 5 | By default, discard IPv6 zero checksums | `noTunnelPorts`, `RecvCtx.tunnelPorts`, `ZeroChecksumPermitted` |
| 6936 4 item 6 | A way to enable receiving zero checksums on given ports | `RecvCtx.tunnelPorts`, `TunnelEnabled`, `ZeroChecksumPermitted` |
| 6936 4 item 7 | An enabled port also accepts calculated checksums, verified as usual when nonzero | `AcceptAllowed`, `ChecksumMatches`, `RecvError.checksumMismatch` |
| 6936 4 item 8 | An enabled port does not log a datagram only for its zero checksum | `ZeroChecksumError`, `Receive` |
| 6936 4 item 10 | Act on an ICMPv6 message about a zero-checksum packet only after checking that the packet came from this node | `IcmpQuote`, `IcmpQuote.Originated`, `IcmpActAllowed` |
| 6936 5 item 1 | Enable zero checksums only for a specific port or port range, at the sending and the receiving endpoint of a flow | `TunnelEnable` (`specific`), `TunnelPorts`, `SendCtx.tunnelPorts`, `SendCtx.receiverTunnelPorts`, `RecvCtx.tunnelPorts`, `MayOmitChecksum` |
| 6936 5 items 3, 4, 5 | The tunnel protocol adds integrity checks where corruption can rise, carries a CRC for non-IP payloads, and accumulates no incorrect state from corrupt headers | `TunnelAssessment`, `TunnelRequirements`, `TunnelMode.requirements` |
| 8085 3.4.1 | The tunnel application checks the source and destination IPv6 addresses of a zero-checksum packet and discards on failure; one deployed in the general Internet can fall back to checksums | `TunnelMode.addressesValid`, `ZeroChecksumAddressesValid`, `RecvError.zeroChecksumAddresses`, `AcceptAllowed`, `TunnelRequirements` |

SHOULD and RECOMMENDED index. Each is stated beside the mandatory rule
it refines.

| RFC section | Recommendation | Definition stating it |
| --- | --- | --- |
| 8200 8.1; 6936 4 item 8 | Log the discard of an IPv6 zero checksum on a port not enabled for it | `ReceiveRecommended`, `Outcome.reject` (`zeroChecksumLogged`) |
| 6936 4 item 9 | Identify zero-checksum discards apart from the standard log | `ReceiveRecommended`, `Outcome.reject` (`logged`) |
| 6936 4 item 2 | By default, no port sends zero checksums | `noTunnelPorts`, `SendCtx.tunnelPorts` |
| 6936 5 items 2, 6, 7 | The transported protocol has an integrity mechanism and sends keepalives with a zero checksum, and with a calculated one where it can fall back | `TunnelRecommendations` |
| 8085 5.1 | Do not send from source port zero | `EncodesRecommended` |

Sources:
* RFC 768, User Datagram Protocol: header format, fields, Length,
  checksum, the IPv4 pseudo-header, the zero checksum, protocol 17.
* RFC 8200, section 8.1, Upper-Layer Checksums: the IPv6 pseudo-header,
  the Routing header destination, the length used, the mandatory IPv6
  UDP checksum and the port-specific tunnel exception.
* RFC 6936, sections 4 and 5, for the exception referenced by RFC 8200:
  port settings, per-datagram checksum requests, nonzero checksum
  validation, logging, and the tunnel application contract.
* RFC 1122, section 4.1.3, the host requirements for UDP: the checksum
  default, the silent discard of bad checksums, the optional discard of
  datagrams without a checksum, the delivery of the destination address,
  and the discard of datagrams from invalid source addresses.
* RFC 9293, section 3.1, for the one rule RFC 768 takes from TCP by
  reference ("This checksum procedure is the same as is used in TCP"):
  while computing the checksum, the checksum field itself is replaced
  with zeros.

Scope: one UDP datagram as carried in the payload of an IPv4 packet or
an IPv6 packet (after its extension headers), together with the IP
facts the UDP module needs from the IP layer (RFC 768, "IP Interface"):
the address family, the source address and the destination address.
The spec states:
* which byte strings are valid datagrams and what each one means
  (`parseHeader`, `datagramData`, `Delivered`),
* which inputs a receiver must reject and with which reason, and where
  the RFCs leave a choice, every allowed outcome (`Receive`), plus the
  SHOULD to log a discarded zero IPv6 checksum apart from the standard log
  (`ReceiveRecommended`),
* exactly which byte strings a sender may produce (`Encodes`), plus the
  SHOULD NOT on source port zero (`EncodesRecommended`).

Left out, with the reason for each:
* IPv6 jumbograms (RFC 2675: UDP Length zero with a Jumbo Payload
  option). RFC 2675 is not one of the RFCs this spec covers; under
  RFC 768 a Length below eight is invalid, and that is what is stated.
* ICMP Port Unreachable on a datagram to a closed port (RFC 1122
  4.1.3.1, a SHOULD) and the passing of ICMP errors and IP options to
  the application (RFC 1122 4.1.3.2, 4.1.3.3). These are behavior of
  the port table and the ICMP module, not the UDP wire format; they are
  stated in `UdpHostSpec`.
* The classification of source addresses as invalid (broadcast,
  multicast; RFC 1122 4.1.3.6 by way of 3.2.1.3) and the rule that a
  sender's source address is one of its own (RFC 1122 4.1.3.6). Here the
  classification is an input (`RecvCtx.sourceInvalid`) and the UDP rule is
  stated: such a datagram is not delivered. `UdpHostSpec` states the
  classification (`Udp.Host.InvalidSource`, which `Udp.Host.Arrival.ctx`
  puts in this input) and the source rule (`Udp.Host.SourceOk`).
* Middlebox forwarding and state (RFC 6936 section 5 items 8 through 10).
  These bind a middlebox on the path, not the UDP of a sending or receiving
  node: "A middlebox implementation MUST allow forwarding", "A middlebox MAY
  configure", "the middlebox MUST NOT maintain separate state".

IPv6 tunnel mode is included (RFC 8200 8.1; RFC 6936 sections 4 and 5;
RFC 8085 3.4.1). Its UDP rules are conditional on the identified tunnel's
application contract, `TunnelRequirements`. RFC 6936 section 5 addresses
that contract to the transported protocol ("requirements and
recommendations for protocols and tunnel encapsulations"), so its truth is
the transported protocol's to establish: UDP cannot itself establish the
integrity properties of an arbitrary encapsulated protocol or assess its
corruption rate. The receiving endpoint's enablement
(`SendCtx.receiverTunnelPorts`, section 5 item 1) is a fact of the tunnel's
deployment in the same way. Likewise `sourceInvalid`
is the result of IP-layer validation, not an existentially chosen verdict.
All receive rules are conditional on the supplied IP facts being true.

The sending IP addresses describe the actual IPv6 header; `SendCtx.route`
contains its Routing header's address sequence. Checksum destination
selection is derived from those facts. At reception `IpAddrs.dst` is the
received IP header destination. Specific-destination delivery is a separate
IP-interface fact and never replaces the wire address in the checksum.

RFC 768's Introduction promises neither delivery nor duplicate protection
nor ordering. The receive relation is stateless: independently delivered
copies and permutations are processed by the same rules. IP reassembly,
IP envelope size limits, and dispatch of protocol 17 precede this boundary.
-/

/-! ## RFC text

The text of the RFCs this spec states, copied from the RFC files. RFC 1122,
RFC 6633 and RFC 4443 text is quoted beside each rule in `UdpHostSpec`; RFC 6936
and RFC 8085 sentences are quoted beside each rule below.

### RFC 768, User Datagram Protocol (Introduction to Protocol Number)

```
Introduction
------------

This User Datagram  Protocol  (UDP)  is  defined  to  make  available  a
datagram   mode  of  packet-switched   computer   communication  in  the
environment  of  an  interconnected  set  of  computer  networks.   This
protocol  assumes  that the Internet  Protocol  (IP)  [1] is used as the
underlying protocol.

This protocol  provides  a procedure  for application  programs  to send
messages  to other programs  with a minimum  of protocol mechanism.  The
protocol  is transaction oriented, and delivery and duplicate protection
are not guaranteed.  Applications requiring ordered reliable delivery of
streams of data should use the Transmission Control Protocol (TCP) [2].

Format
------

                  0      7 8     15 16    23 24    31
                 +--------+--------+--------+--------+
                 |     Source      |   Destination   |
                 |      Port       |      Port       |
                 +--------+--------+--------+--------+
                 |                 |                 |
                 |     Length      |    Checksum     |
                 +--------+--------+--------+--------+
                 |
                 |          data octets ...
                 +---------------- ...

                      User Datagram Header Format

Fields
------

Source Port is an optional field, when meaningful, it indicates the port
of the sending  process,  and may be assumed  to be the port  to which a
reply should  be addressed  in the absence of any other information.  If
not used, a value of zero is inserted.

Destination  Port has a meaning  within  the  context  of  a  particular
internet destination address.

Length  is the length  in octets  of this user datagram  including  this
header  and the data.   (This  means  the minimum value of the length is
eight.)

Checksum is the 16-bit one's complement of the one's complement sum of a
pseudo header of information from the IP header, the UDP header, and the
data,  padded  with zero octets  at the end (if  necessary)  to  make  a
multiple of two octets.

The pseudo  header  conceptually prefixed to the UDP header contains the
source  address,  the destination  address,  the protocol,  and the  UDP
length.   This information gives protection against misrouted datagrams.
This checksum procedure is the same as is used in TCP.

                  0      7 8     15 16    23 24    31
                 +--------+--------+--------+--------+
                 |          source address           |
                 +--------+--------+--------+--------+
                 |        destination address        |
                 +--------+--------+--------+--------+
                 |  zero  |protocol|   UDP length    |
                 +--------+--------+--------+--------+

If the computed  checksum  is zero,  it is transmitted  as all ones (the
equivalent  in one's complement  arithmetic).   An all zero  transmitted
checksum  value means that the transmitter  generated  no checksum  (for
debugging or for higher level protocols that don't care).

User Interface
--------------

A user interface should allow

  the creation of new receive ports,

  receive  operations  on the receive  ports that return the data octets
  and an indication of source port and source address,

  and an operation  that allows  a datagram  to be sent,  specifying the
  data, source and destination ports and addresses to be sent.

IP Interface
-------------

The UDP module  must be able to determine  the  source  and  destination
internet addresses and the protocol field from the internet header.  One
possible  UDP/IP  interface  would return  the whole  internet  datagram
including all of the internet header in response to a receive operation.
Such an interface  would  also allow  the UDP to pass  a  full  internet
datagram  complete  with header  to the IP to send.  The IP would verify
certain fields for consistency and compute the internet header checksum.

Protocol Application
--------------------

The major uses of this protocol is the Internet Name Server [3], and the
Trivial File Transfer [4].

Protocol Number
---------------

This is protocol  17 (21 octal)  when used  in  the  Internet  Protocol.
Other protocol numbers are listed in [5].
```

### RFC 8200, section 8.1

```
8.1.  Upper-Layer Checksums

   Any transport or other upper-layer protocol that includes the
   addresses from the IP header in its checksum computation must be
   modified for use over IPv6, to include the 128-bit IPv6 addresses
   instead of 32-bit IPv4 addresses.  In particular, the following
   illustration shows the TCP and UDP "pseudo-header" for IPv6:

   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
   |                                                               |
   +                                                               +
   |                                                               |
   +                         Source Address                        +
   |                                                               |
   +                                                               +
   |                                                               |
   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
   |                                                               |
   +                                                               +
   |                                                               |
   +                      Destination Address                      +
   |                                                               |
   +                                                               +
   |                                                               |
   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
   |                   Upper-Layer Packet Length                   |
   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
   |                      zero                     |  Next Header  |
   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+

      o  If the IPv6 packet contains a Routing header, the Destination
         Address used in the pseudo-header is that of the final
         destination.  At the originating node, that address will be in
         the last element of the Routing header; at the recipient(s),
         that address will be in the Destination Address field of the
         IPv6 header.

      o  The Next Header value in the pseudo-header identifies the
         upper-layer protocol (e.g., 6 for TCP or 17 for UDP).  It will
         differ from the Next Header value in the IPv6 header if there
         are extension headers between the IPv6 header and the upper-
         layer header.

      o  The Upper-Layer Packet Length in the pseudo-header is the
         length of the upper-layer header and data (e.g., TCP header
         plus TCP data).  Some upper-layer protocols carry their own
         length information (e.g., the Length field in the UDP header);
         for such protocols, that is the length used in the pseudo-
         header.  Other protocols (such as TCP) do not carry their own
         length information, in which case the length used in the
         pseudo-header is the Payload Length from the IPv6 header, minus
         the length of any extension headers present between the IPv6
         header and the upper-layer header.

      o  Unlike IPv4, the default behavior when UDP packets are
         originated by an IPv6 node is that the UDP checksum is not
         optional.  That is, whenever originating a UDP packet, an IPv6
         node must compute a UDP checksum over the packet and the
         pseudo-header, and, if that computation yields a result of
         zero, it must be changed to hex FFFF for placement in the UDP
         header.  IPv6 receivers must discard UDP packets containing a
         zero checksum and should log the error.

      o  As an exception to the default behavior, protocols that use UDP
         as a tunnel encapsulation may enable zero-checksum mode for a
         specific port (or set of ports) for sending and/or receiving.
         Any node implementing zero-checksum mode must follow the
         requirements specified in "Applicability Statement for the Use
         of IPv6 UDP Datagrams with Zero Checksums" [RFC6936].

   The IPv6 version of ICMP [RFC4443] includes the above pseudo-header
   in its checksum computation; this is a change from the IPv4 version
   of ICMP, which does not include a pseudo-header in its checksum.  The
   reason for the change is to protect ICMP from misdelivery or
   corruption of those fields of the IPv6 header on which it depends,
   which, unlike IPv4, are not covered by an internet-layer checksum.
   The Next Header field in the pseudo-header for ICMP contains the
   value 58, which identifies the IPv6 version of ICMP.
```
-/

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

/-! ## Tunnel application contract (RFC 6936 section 5)

These are facts about a particular tunnel protocol and its deployment,
supplied by that protocol's specification, not decisions made by UDP.
In particular, the RFC does not define a numerical meaning of a
significant increase in corruption. A proof about UDP is conditional on
this assessment, just as it is conditional on the IP-layer addresses.
No statement here establishes these facts about an implementation.
-/

/-- The two payload kinds for a tunnel; non-tunnel applications cannot
enable the exception in RFC 8200 8.1. RFC 6936 section 5 distinguishes
IP packets (item 3) from non-IP packets (item 5). -/
inductive TunnelPayload where
  | ip
  | nonIp
  deriving DecidableEq

/-- Application/deployment facts required by RFC 6936 section 5,
items 3 through 5. Each fact must be justified by the identified
tunnel's own specification and deployment assessment. They must not be
chosen after observing a UDP outcome to justify it. -/
structure TunnelAssessment where
  protocol : String
  payload : TunnelPayload
  significantCorruptionIncreaseCanOccur : Bool
  /-- For IP, additional protection beyond reliance on the inner packet;
  for non-IP, a CRC or other integrity mechanism, including one already
  present in the payload (RFC 6936 section 5, items 3 and 5). -/
  additionalIntegrityVerification : Bool
  nonIpDesignedForUnprotectedDelivery : Bool
  headerCorruptionAccumulatesIncorrectState : Bool
  /-- The protocol has control feedback (RFC 6936 section 5, items 6
  and 7). -/
  controlFeedback : Bool
  /-- The protocol can fall back to UDP with a calculated checksum
  (RFC 6936 section 5, item 7; RFC 8085 3.4.1). -/
  canFallBackToChecksum : Bool
  /-- Its keepalive messages include datagrams with a zero checksum
  (RFC 6936 section 5, items 6 and 7). -/
  keepalivesWithZeroChecksum : Bool
  /-- Its keepalive messages include datagrams with a calculated checksum
  (RFC 6936 section 5, item 7). -/
  keepalivesWithChecksum : Bool
  /-- The application may be deployed in the general Internet (RFC 8085
  3.4.1). -/
  deployedInGeneralInternet : Bool

/-- The mandatory application conditions for tunnel zero-checksum use.
* RFC 6936 section 5, item 4: "MUST be designed so that corruption of any
  header information does not result in accumulation of incorrect state".
* Item 3: an IP tunnel "MAY rely on the inner packet integrity checks,
  provided that the tunnel protocol will not significantly increase the
  rate of corruption"; if it can, it "MUST provide an additional integrity
  verification mechanism".
* Item 5: a non-IP payload "MUST have a CRC or other mechanism for
  checking packet integrity, unless the non-IP packet is specifically
  designed for transmission over a lower layer that does not provide a
  packet integrity guarantee" (RFC 6936 section 5, item 5).
* RFC 8085 3.4.1: "applications that may be deployed in the general
  Internet MUST provide a mechanism to safely fall back to using a
  checksum".
The truth of the assessment remains an explicit higher-layer obligation. -/
def TunnelRequirements (t : TunnelAssessment) : Prop :=
  t.headerCorruptionAccumulatesIncorrectState = false ∧
  (t.deployedInGeneralInternet = true → t.canFallBackToChecksum = true) ∧
  match t.payload with
  | .ip => t.significantCorruptionIncreaseCanOccur = true →
      t.additionalIntegrityVerification = true
  | .nonIp => t.additionalIntegrityVerification = true ∨
      t.nonIpDesignedForUnprotectedDelivery = true

/-- The recommendations for tunnel zero-checksum use.
* RFC 6936 section 5, item 2: "An integrity mechanism is always
  RECOMMENDED at the transported protocol layer".
* Item 6: with control feedback, "transported protocols SHOULD send
  keepalive messages with a zero UDP checksum".
* Item 7: where the protocol can fall back to a calculated checksum,
  "keepalive messages SHOULD include both UDP datagrams with a checksum
  and datagrams with a zero UDP checksum". -/
def TunnelRecommendations (t : TunnelAssessment) : Prop :=
  t.additionalIntegrityVerification = true ∧
  (t.controlFeedback = true → t.keepalivesWithZeroChecksum = true) ∧
  (t.controlFeedback = true → t.canFallBackToChecksum = true →
    t.keepalivesWithZeroChecksum = true ∧ t.keepalivesWithChecksum = true)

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

/-- Derive the pseudo-header addresses from the sending IPv6 header
and its Routing header (RFC 8200 4.4, 8.1, first bullet). -/
def SendCtx.checksumAddrs (ctx : SendCtx) : IpAddrs :=
  routingAddrs ctx.addrs ctx.route ctx.routeSegmentsLeft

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

/-! ## Facts about the spec itself -/

/-- Logging is a recommendation, not a requirement for discard
(RFC 8200 8.1). This helper does not assert recommended reception. -/
theorem rejectWithoutLogs {ctx : RecvCtx} {b : Bytes} {e : RecvError}
    (h : RejectAllowed ctx b e) : Receive ctx b (.reject e false false) :=
  ⟨h, Or.inl rfl⟩

/-- An allowed discard, with the zero-checksum error logged apart from the
standard log exactly when the packet has it (RFC 8200 8.1; RFC 6936
section 4, items 8 and 9), is recommended reception. -/
theorem rejectRecommended {ctx : RecvCtx} {b : Bytes} {e : RecvError}
    (h : RejectAllowed ctx b e) : ∃ zeroLogged, ReceiveRecommended ctx b (.reject e false zeroLogged) := by
  classical
  by_cases hz : ZeroChecksumError ctx b
  · refine ⟨true, ⟨h, Or.inr hz⟩, fun _ e' l z ho => ?_⟩
    cases ho
    exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨false, ⟨h, Or.inl rfl⟩, fun hz' => absurd hz' hz⟩

/-- An accepted datagram has no zero-checksum error to log. -/
theorem acceptRecommended {ctx : RecvCtx} {b : Bytes} {d : Delivered}
    (h : AcceptAllowed ctx b d) : ReceiveRecommended ctx b (.accept d) :=
  ⟨h, fun _ _ _ _ ho => by cases ho⟩

/-- Every byte input has a recommended outcome for a coherent IP delivery
context (RFC 768; RFC 1122 3.2.1.3 and 4.1.3.5). -/
theorem receiveRecommended_total (ctx : RecvCtx) (b : Bytes) (hi : SpecificDestinationValid ctx) :
    ∃ o, ReceiveRecommended ctx b o := by
  classical
  have rej : ∀ e, RejectAllowed ctx b e → ∃ o, ReceiveRecommended ctx b o := fun e h =>
    (rejectRecommended h).elim fun z hz => ⟨_, hz⟩
  cases hs : ctx.sourceInvalid
  · cases hp : parseHeader b with
    | none => exact rej .truncatedHeader hp
    | some h =>
      by_cases hmin : h.length < headerLen
      · exact rej .lengthBelowMinimum ⟨h, hp, hmin⟩
      by_cases hmax : b.length < h.length
      · exact rej .lengthExceedsPayload ⟨h, hp, hmax⟩
      have hl : LengthOk b h := ⟨by omega, by omega⟩
      by_cases hz : h.checksum = noChecksum
      · by_cases hperm : ZeroChecksumPermitted ctx h.dstPort
        · by_cases hav : ZeroChecksumAddressesValid ctx h.dstPort
          · cases hr : RefusesNoChecksum ctx
            · exact ⟨.accept (Delivered.mk (replyPort h.srcPort) h.dstPort (datagramData b h)
                  ctx.addrs false ctx.specificDestination),
                acceptRecommended ⟨h, hp, hl, hs, Or.inr ⟨hz, hperm, hav, hr, rfl⟩, rfl, rfl, rfl,
                  rfl, rfl, hi⟩⟩
            · exact rej .noChecksumRefused ⟨h, hp, hz, hperm, hr⟩
          · exact rej .zeroChecksumAddresses ⟨h, hp, hz, hperm, hav⟩
        · exact rej .zeroChecksumIPv6 ⟨h, hp, hz, hperm⟩
      · by_cases hm : ChecksumMatches ctx b h
        · exact ⟨.accept (Delivered.mk (replyPort h.srcPort) h.dstPort (datagramData b h) ctx.addrs
              true ctx.specificDestination),
            acceptRecommended ⟨h, hp, hl, hs, Or.inl ⟨hz, hm, rfl⟩, rfl, rfl, rfl, rfl, rfl, hi⟩⟩
        · exact rej .checksumMismatch ⟨h, hp, hl, hz, hm⟩
  · exact rej .invalidSource hs

/-- Every byte input has an allowed outcome for a coherent IP delivery
context (RFC 768; RFC 1122 3.2.1.3 and 4.1.3.5). -/
theorem receive_total (ctx : RecvCtx) (b : Bytes) (hi : SpecificDestinationValid ctx) :
    ∃ o, Receive ctx b o :=
  (receiveRecommended_total ctx b hi).elim fun o h => ⟨o, h.1⟩

/-! ## Worked example

An IPv4 datagram from 192.0.2.1 port 1234 to 198.51.100.2 port 53 with
the three data octets "abc". The checksum is computed by hand here,
following RFC 768 word by word:

pseudo-header words: C000 0201 C633 6402 0011 000B
header words (checksum zero): 04D2 0035 000B 0000
data words (padded): 6162 6300

Sum: C000+0201 = C201; +C633 = 18834 -> 8835; +6402 = EC37;
+0011 = EC48; +000B = EC53; +04D2 = F125; +0035 = F15A; +000B = F165;
+6162 = 152C7 -> 52C8; +6300 = B5C8. Complement: 4A37 = 18999. -/

private def exSrc : Bytes := [192, 0, 2, 1]
private def exDst : Bytes := [198, 51, 100, 2]
private def exAddrs : IpAddrs := .v4 exSrc exDst rfl rfl
/-- The receiver's context for the example: valid source and the given
`refuseNoChecksum` setting. -/
private def exRecvCtx (refuse : Bool) : RecvCtx :=
  { addrs := exAddrs, sourceInvalid := false, refuseNoChecksum := refuse }
private def exDatagram : Datagram := { srcPort := 1234, dstPort := 53, data := [97, 98, 99] }

example : computedChecksum exAddrs (layout exDatagram 0) = 0x4A37 := by decide +kernel

example : Encodes { addrs := exAddrs, checksumOff := false }
    exDatagram (layout exDatagram 0x4A37) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, 0x4A37, rfl, Or.inl (by decide +kernel)⟩

/-- The receiver accepts the example datagram with its data, and the
same octets with one data octet changed are a checksum mismatch. -/
example : Receive (exRecvCtx false)
    (layout exDatagram 0x4A37)
    (.accept (Delivered.mk (some 1234) 53 [97, 98, 99] exAddrs true exDst)) :=
  ⟨⟨1234, 53, 11, 0x4A37⟩, by decide, ⟨by decide, by decide⟩, rfl,
    Or.inl ⟨by decide +kernel, by decide +kernel, rfl⟩, rfl, rfl, by decide +kernel, rfl, rfl, rfl⟩

example : Receive (exRecvCtx false)
    (layout { exDatagram with data := [97, 98, 100] } 0x4A37) (.reject .checksumMismatch false false) :=
  rejectWithoutLogs
    ⟨⟨1234, 53, 11, 0x4A37⟩, by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- Over IPv4 with the default setting, the same datagram sent without a
checksum is accepted, unchecked, and discarding it for its missing
checksum is not allowed; with `refuseNoChecksum` set it may be. -/
example : Receive (exRecvCtx false)
    (layout exDatagram 0)
    (.accept (Delivered.mk (some 1234) 53 [97, 98, 99] exAddrs false exDst)) :=
  ⟨⟨1234, 53, 11, 0⟩, by decide, ⟨by decide, by decide⟩, rfl,
    Or.inr ⟨rfl, Or.inl rfl, Or.inl rfl, rfl, rfl⟩, rfl, rfl, by decide, rfl, rfl, rfl⟩

example : ¬ Receive (exRecvCtx false)
    (layout exDatagram 0) (.reject .noChecksumRefused false false) := by
  rintro ⟨⟨_, _, _, _, h⟩, _⟩
  exact Bool.false_ne_true h

example : Receive (exRecvCtx true)
    (layout exDatagram 0) (.reject .noChecksumRefused false false) :=
  rejectWithoutLogs ⟨⟨1234, 53, 11, 0⟩, by decide, rfl, Or.inl rfl, rfl⟩

/-- A zero Source Port is delivered as no reply port, never as port 0. -/
example : Receive (exRecvCtx false)
    (layout { exDatagram with srcPort := 0 } 0)
    (.accept (Delivered.mk none 53 [97, 98, 99] exAddrs false exDst)) :=
  ⟨⟨0, 53, 11, 0⟩, by decide, ⟨by decide, by decide⟩, rfl,
    Or.inr ⟨rfl, Or.inl rfl, Or.inl rfl, rfl, rfl⟩, by decide, rfl, by decide, rfl, rfl, rfl⟩

example : ¬ Receive (exRecvCtx false)
    (layout { exDatagram with srcPort := 0 } 0)
    (.accept (Delivered.mk (some 0) 53 [97, 98, 99] exAddrs false exDst)) := by
  rintro ⟨h, hp, _, _, _, hs, _⟩
  have e : parseHeader (layout { exDatagram with srcPort := 0 } 0) = some ⟨0, 53, 11, 0⟩ := by
    decide
  rw [e] at hp
  cases hp
  simp [replyPort] at hs

/-- Octets after Length are ignored: the example datagram followed by
two extra octets is accepted with the same data, and no rejection
reason applies to it. -/
example : Receive (exRecvCtx false)
    (layout exDatagram 0x4A37 ++ [1, 2])
    (.accept (Delivered.mk (some 1234) 53 [97, 98, 99] exAddrs true exDst)) :=
  ⟨⟨1234, 53, 11, 0x4A37⟩, by decide, ⟨by decide, by decide⟩, rfl,
    Or.inl ⟨by decide +kernel, by decide +kernel, rfl⟩, rfl, rfl, by decide +kernel, rfl, rfl, rfl⟩

example (e : RecvError) : ¬ RejectAllowed (exRecvCtx false) (layout exDatagram 0x4A37 ++ [1, 2]) e := by
  have hp : parseHeader (layout exDatagram 0x4A37 ++ [1, 2]) = some ⟨1234, 53, 11, 0x4A37⟩ := by
    decide
  cases e
  · simp [RejectAllowed, hp]
  · simp [RejectAllowed, hp, headerLen]
  · simp [RejectAllowed, hp]; decide
  · rintro ⟨h, hh, _, _, hm⟩
    rw [hp] at hh; cases hh; exact hm (by decide +kernel)
  · rintro ⟨_, _, _, h6⟩; exact h6 (Or.inl rfl)
  · rintro ⟨_, _, _, _, hv⟩; exact hv (Or.inl rfl)
  · rintro ⟨_, _, _, _, hr⟩; cases hr
  · intro h; cases h

private def exAddrs6 : IpAddrs :=
  .v6 (List.replicate 15 0 ++ [1]) (List.replicate 15 0 ++ [2]) rfl rfl

/-- With the default IPv6 port configuration a zero checksum is never
accepted or sent, whatever the ordinary checksum option says
(RFC 8200 8.1; RFC 6936 section 4, items 2 and 5). -/
example (d : Delivered) (refuse : Bool) :
    ¬ Receive ({ addrs := exAddrs6, sourceInvalid := false, refuseNoChecksum := refuse }) (layout exDatagram 0) (.accept d) := by
  rintro ⟨h, hp, _, _, (⟨hz, _⟩ | ⟨_, h6, _⟩), _⟩
  · have e : parseHeader (layout exDatagram 0) = some ⟨1234, 53, 11, 0⟩ := by decide
    rw [e] at hp; cases hp; exact hz rfl
  · rcases h6 with h6 | ht
    · cases h6
    · exact Bool.false_ne_true ht

example (off : Bool) (port peer : Nat) :
    ¬ MayOmitChecksum { addrs := exAddrs6, checksumOff := off } port peer := by
  rintro ⟨_, (⟨h6, _⟩ | ⟨_, _, _, (h | h), _⟩)⟩
  · cases h6
  · cases h
  · cases h

/-! ## Boundary examples from the RFC rules -/

/-- An actual zero result is transmitted as all ones, and that received
field verifies (RFC 768, Fields; RFC 8200 8.1). -/
example : computedChecksum exAddrs
    (layout { exDatagram with data := [14, 156] } 0) = 0 := by decide +kernel

example : ChecksumMatches (exRecvCtx false)
    (layout { exDatagram with data := [14, 156] } 65535)
    ⟨1234, 53, 10, 65535⟩ := by decide +kernel

/-- A two-address route with nonzero Segments Left uses its last address, not
its first hop or the IPv6 header destination (RFC 8200 4.4, 8.1); with
Segments Left zero, the IPv6 header destination is already final. -/
example : routingAddrs exAddrs6
    [⟨List.replicate 15 0 ++ [3], rfl⟩, ⟨List.replicate 15 0 ++ [4], rfl⟩] =
    .v6 (List.replicate 15 0 ++ [1]) (List.replicate 15 0 ++ [4]) rfl rfl := rfl

example : routingAddrs exAddrs6
    [⟨List.replicate 15 0 ++ [3], rfl⟩, ⟨List.replicate 15 0 ++ [4], rfl⟩] 0 =
    exAddrs6 := rfl

/-- One port enabled for a tunnel mode: the single-port range of RFC 6936
section 5, item 1. -/
private def exEnable (mode : TunnelMode) (port : Nat) (h : port < 65535 := by decide) :
    TunnelEnable :=
  ⟨mode, port, port, Nat.le_refl _, by omega, by omega⟩

/-- A `TunnelPorts` configuration enabling a single port `port` (leaving 65535
unconfigured). -/
private def exSingleTunnel (mode : TunnelMode) (port : Nat) (h : port < 65535 := by decide) :
    TunnelPorts :=
  ⟨[exEnable mode port h], ⟨65535, by decide, by decide, by
    have hf : decide ((exEnable mode port h).low ≤ 65535 ∧ 65535 ≤ (exEnable mode port h).high) =
        false := decide_eq_false (by show ¬ (port ≤ 65535 ∧ 65535 ≤ port); omega)
    simp only [List.find?, hf]⟩⟩

/-- The tunnel application contract is a fixed assumption for these
examples, not an assertion of safety for a deployed tunnel. Only local
port 53 is enabled (RFC 6936 section 4, item 6). -/
private def exTunnelCtx (mode : TunnelMode) : RecvCtx :=
  { addrs := exAddrs6, sourceInvalid := false, refuseNoChecksum := true,
    tunnelPorts := exSingleTunnel mode 53 }

/-- An enabled IPv6 port accepts zero checksums from addresses its tunnel
application finds valid, irrespective of the IPv4 refusal option (RFC 6936
section 4, items 5 through 8; RFC 8085 3.4.1). -/
example (mode : TunnelMode) (valid : mode.addressesValid exAddrs6 = true) :
    Receive (exTunnelCtx mode) (layout exDatagram 0)
      (.accept (Delivered.mk (some 1234) 53 [97, 98, 99] exAddrs6 false exAddrs6.dst)) :=
  ⟨⟨1234, 53, 11, 0⟩, by decide, ⟨by decide, by decide⟩, rfl,
    Or.inr ⟨rfl, Or.inr rfl, Or.inr valid, rfl, rfl⟩,
    rfl, rfl, by decide, rfl, rfl, rfl⟩

/-- The same datagram from or to an address the tunnel application's check
refuses is discarded and never accepted (RFC 8085 3.4.1: "MUST discard any
packet for which this check fails"). -/
example (mode : TunnelMode) (invalid : mode.addressesValid exAddrs6 = false) :
    Receive (exTunnelCtx mode) (layout exDatagram 0)
      (.reject .zeroChecksumAddresses false false) := by
  apply rejectWithoutLogs
  refine ⟨⟨1234, 53, 11, 0⟩, by decide, rfl, Or.inr rfl, ?_⟩
  rintro (h | h)
  · cases h
  · exact Bool.false_ne_true (invalid ▸ h)

example (mode : TunnelMode) (invalid : mode.addressesValid exAddrs6 = false) (d : Delivered) :
    ¬ Receive (exTunnelCtx mode) (layout exDatagram 0) (.accept d) := by
  rintro ⟨h, hp, _, _, (⟨hz, _⟩ | ⟨_, _, hv, _⟩), _⟩
  · have e : parseHeader (layout exDatagram 0) = some ⟨1234, 53, 11, 0⟩ := by decide
    rw [e] at hp; cases hp; exact hz rfl
  · have e : parseHeader (layout exDatagram 0) = some ⟨1234, 53, 11, 0⟩ := by decide
    rw [e] at hp; cases hp
    rcases hv with h6 | hv
    · cases h6
    · exact Bool.false_ne_true (invalid ▸ hv)

/-- An adjacent, unconfigured port still rejects zero checksums
(RFC 8200 8.1; RFC 6936 section 4, item 6). -/
example (mode : TunnelMode) : Receive (exTunnelCtx mode)
    (layout { exDatagram with dstPort := 54 } 0) (.reject .zeroChecksumIPv6 false false) := by
  apply rejectWithoutLogs
  refine ⟨⟨1234, 54, 11, 0⟩, by decide, rfl, ?_⟩
  rintro (h | h)
  · cases h
  · exact Bool.false_ne_true h

/-- Tunnel mode never bypasses verification of a nonzero checksum
(RFC 6936 section 4, item 7). -/
example (mode : TunnelMode) : Receive (exTunnelCtx mode)
    (layout exDatagram 1) (.reject .checksumMismatch false false) :=
  rejectWithoutLogs ⟨⟨1234, 53, 11, 1⟩, by decide, ⟨by decide, by decide⟩, by decide,
    by unfold ChecksumMatches exTunnelCtx; dsimp; decide +kernel⟩

example (mode : TunnelMode) : Receive (exTunnelCtx mode)
    (layout exDatagram (transmittedChecksum (computedChecksum exAddrs6 (layout exDatagram 0))))
    (.accept (Delivered.mk (some 1234) 53 [97, 98, 99] exAddrs6 true exAddrs6.dst)) :=
  ⟨⟨1234, 53, 11, transmittedChecksum (computedChecksum exAddrs6 (layout exDatagram 0))⟩,
    by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, rfl,
    Or.inl ⟨by decide +kernel, by unfold ChecksumMatches exTunnelCtx; dsimp; decide +kernel, rfl⟩,
    rfl, rfl, by decide, rfl, rfl, rfl⟩

/-- A sending tunnel port permits omission toward a port the receiving
endpoint has enabled for the same tunnel protocol, but a per-datagram request
always prevents it (RFC 6936 section 4, items 3 and 4; section 5, item 1). -/
example (mode : TunnelMode) : MayOmitChecksum
    { addrs := exAddrs6, tunnelPorts := exSingleTunnel mode 1234,
      receiverTunnelPorts := exSingleTunnel mode 53 } 1234 53 :=
  ⟨rfl, Or.inr ⟨rfl, mode, mode, Or.inl rfl, rfl, rfl⟩⟩

/-- Enabled at the sending endpoint only, the flow keeps its checksums
(RFC 6936 section 5, item 1: "at the sending and receiving endpoints"). -/
example (mode : TunnelMode) : ¬ MayOmitChecksum
    { addrs := exAddrs6, tunnelPorts := exSingleTunnel mode 1234 } 1234 53 := by
  rintro ⟨_, (⟨h, _⟩ | ⟨_, _, _, _, h, _⟩)⟩
  · cases h
  · cases h

/-- Enabled for different tunnel protocols at sender and receiver, the flow
keeps its checksums (RFC 6936 section 5, item 1). -/
example (m1 m2 : TunnelMode) (hne : m1.assessment.protocol ≠ m2.assessment.protocol) :
    ¬ MayOmitChecksum
      { addrs := exAddrs6, tunnelPorts := exSingleTunnel m1 1234,
        receiverTunnelPorts := exSingleTunnel m2 53 } 1234 53 := by
  rintro ⟨_, (⟨h, _⟩ | ⟨_, ms, mr, (hs | hs), hr, hp⟩)⟩
  · cases h
  · simp [exSingleTunnel, exEnable, TunnelPorts.modeAt] at hs hr
    subst hs; subst hr; exact hne hp
  · simp [exSingleTunnel, exEnable, TunnelPorts.modeAt] at hs

example (ctx : SendCtx) (port peer : Nat) (h : ctx.requireChecksum = true) :
    ¬ MayOmitChecksum ctx port peer := by
  rintro ⟨hfalse, _⟩
  rw [h] at hfalse
  cases hfalse

/-- Default construction enables checksumming over IPv4 as well
(RFC 1122 4.1.3.4). -/
example (port peer : Nat) : ¬ MayOmitChecksum { addrs := exAddrs } port peer := by
  rintro ⟨_, (⟨_, h⟩ | ⟨h, _⟩)⟩ <;> cases h

/-- No tunnel configuration covers every usable nonzero 16-bit port (RFC 6936
section 3.5; "only for a specific port or port range", RFC 6936 section 5,
item 1; RFC 8085 5.1: "A UDP receiver SHOULD NOT bind to port zero."). -/
example (ports : TunnelPorts) : ∃ port, 1 ≤ port ∧ port < 65536 ∧ ¬ TunnelEnabled ports port := by
  obtain ⟨port, hge, hlt, hnone⟩ := ports.notGlobal
  exact ⟨port, hge, hlt, fun h => by rw [TunnelEnabled, TunnelPorts.modeAt, hnone] at h; cases h⟩

/-- RFC 8085 5.1: the worked datagram has a source port, so its encoding is
the recommended one; the same datagram from port zero is an encoding RFC 768
allows and RFC 8085 recommends against. -/
example : EncodesRecommended { addrs := exAddrs } exDatagram (layout exDatagram 0x4A37) :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, 0x4A37, rfl,
    Or.inl (by decide +kernel)⟩, by decide⟩

example (out : Bytes) :
    ¬ EncodesRecommended { addrs := exAddrs } { exDatagram with srcPort := 0 } out :=
  fun h => h.2 rfl

/-- A second defect does not erase the zero-checksum logging
recommendation (RFC 8200 8.1). -/
example : Receive { addrs := exAddrs6, sourceInvalid := false }
    [0, 0, 0, 53, 0, 7, 0, 0] (.reject .lengthBelowMinimum false false) :=
  rejectWithoutLogs ⟨⟨0, 53, 7, 0⟩, rfl, by decide⟩

private theorem exZeroError (length : UInt8) :
    ZeroChecksumError { addrs := exAddrs6, sourceInvalid := false }
      [0, 0, 0, 53, 0, length, 0, 0] :=
  ⟨⟨0, 53, be16 0 length, 0⟩, rfl, rfl, rfl, fun ht => Bool.false_ne_true ht⟩

example (logged : Bool) : ¬ ReceiveRecommended { addrs := exAddrs6, sourceInvalid := false }
    [0, 0, 0, 53, 0, 7, 0, 0] (.reject .lengthBelowMinimum logged false) := by
  intro h
  exact Bool.false_ne_true (h.2 (exZeroError 7) .lengthBelowMinimum logged false rfl).1

example : ReceiveRecommended { addrs := exAddrs6, sourceInvalid := false }
    [0, 0, 0, 53, 0, 7, 0, 0] (.reject .lengthBelowMinimum true true) := by
  refine ⟨⟨⟨⟨0, 53, 7, 0⟩, rfl, by decide⟩, Or.inr (exZeroError 7)⟩, ?_⟩
  intro _ e logged zeroLogged h
  cases h
  exact ⟨rfl, fun h => by cases h⟩

/-- A discard whose reason is the zero checksum is logged apart from the
standard log, not in it (RFC 6936 section 4, item 9). -/
example : ReceiveRecommended { addrs := exAddrs6, sourceInvalid := false }
    [0, 0, 0, 53, 0, 8, 0, 0] (.reject .zeroChecksumIPv6 false true) := by
  refine ⟨⟨⟨⟨0, 53, 8, 0⟩, rfl, rfl, ?_⟩, Or.inr (exZeroError 8)⟩, ?_⟩
  · rintro (h | h)
    · cases h
    · exact Bool.false_ne_true h
  · intro _ e logged zeroLogged h
    cases h
    exact ⟨rfl, fun _ => rfl⟩

example (zeroLogged : Bool) :
    ¬ ReceiveRecommended { addrs := exAddrs6, sourceInvalid := false }
      [0, 0, 0, 53, 0, 8, 0, 0] (.reject .zeroChecksumIPv6 true zeroLogged) := by
  intro h
  exact Bool.false_ne_true ((h.2 (exZeroError 8) .zeroChecksumIPv6 true zeroLogged rfl).2 rfl).symm

/-- An enabled tunnel port cannot log a checksum-zero error, whatever
other rejection reason it selects (RFC 6936 section 4, item 8). -/
example (mode : TunnelMode) (e : RecvError) (logged : Bool) :
    ¬ Receive (exTunnelCtx mode) (layout exDatagram 0) (.reject e logged true) := by
  rintro ⟨_, (h | ⟨header, hp, _, _, hn⟩)⟩
  · cases h
  · have hp' : parseHeader (layout exDatagram 0) = some ⟨1234, 53, 11, 0⟩ := by decide
    rw [hp'] at hp
    cases hp
    exact hn rfl

/-- Multicast uses the group in the checksum, but a local interface
address for specific-destination delivery (RFC 1122 3.2.1.3, 4.1.3.5). -/
private def exMulticastAddrs : IpAddrs := .v4 exSrc [224, 0, 0, 1] rfl rfl

private def exMulticastCtx : RecvCtx :=
  { addrs := exMulticastAddrs, sourceInvalid := false,
    specificDestination := some exSrc, interfaceAddresses := [exSrc] }

example : Receive exMulticastCtx (layout exDatagram 0)
    (.accept (Delivered.mk (some 1234) 53 [97, 98, 99] exMulticastAddrs false (some exSrc))) :=
  ⟨⟨1234, 53, 11, 0⟩, by decide, ⟨by decide, by decide⟩, rfl,
    Or.inr ⟨rfl, Or.inl rfl, Or.inl rfl, rfl, rfl⟩, rfl, rfl, by decide, rfl, rfl,
    Or.inl ⟨exSrc, rfl, rfl, by simp [exMulticastCtx]⟩⟩

example : ¬ SpecificDestinationValid
    { exMulticastCtx with specificDestination := some [224, 0, 0, 1] } := by
  rintro (⟨sd, hsd, _, hm⟩ | ⟨h, _⟩)
  · cases hsd
    simp [exMulticastCtx, exSrc] at hm
  · cases h

/-- A broadcast to a host whose arrival interface has no address yet has no
specific destination, and it is still acceptable (RFC 1122 3.2.1.3; RFC 2131
2). -/
example : Receive
    { addrs := .v4 exSrc [255, 255, 255, 255] rfl rfl, sourceInvalid := false,
      specificDestination := none }
    (layout exDatagram 0)
    (.accept (Delivered.mk (some 1234) 53 [97, 98, 99]
      (.v4 exSrc [255, 255, 255, 255] rfl rfl) false none)) :=
  ⟨⟨1234, 53, 11, 0⟩, by decide, ⟨by decide, by decide⟩, rfl,
    Or.inr ⟨rfl, Or.inl rfl, Or.inl rfl, rfl, rfl⟩, rfl, rfl, by decide, rfl, rfl,
    Or.inr ⟨rfl, fun _ h => by cases h⟩⟩

/-- The same on a dual-stack interface that already has an IPv6 link-local
address assigned while IPv4 is still unconfigured (RFC 1122 3.2.1.3; RFC 2131 2). -/
example : SpecificDestinationValid
    { addrs := .v4 exSrc [255, 255, 255, 255] rfl rfl, sourceInvalid := false,
      specificDestination := none,
      interfaceAddresses := [0xFE :: 0x80 :: List.replicate 13 0 ++ [1]] } :=
  Or.inr ⟨rfl, fun _ h => by simp at h; subst h; decide⟩

/-! ## RFC 8200 8.1 figure, RFC 768 Length, RFC 1122 4.1.3.6 -/

/-- The IPv6 pseudo-header of the figure in RFC 8200 8.1: Source Address,
Destination Address, the 32-bit Upper-Layer Packet Length (the UDP Length,
11), three zero octets and Next Header 17. -/
example : pseudoHeader exAddrs6 11 =
    (List.replicate 15 0 ++ [1]) ++ (List.replicate 15 0 ++ [2]) ++ [0, 0, 0, 11] ++
      [0, 0, 0, 17] := by decide

/-- The IPv4 pseudo-header of RFC 768: source, destination, zero, protocol
17, UDP Length. -/
example : pseudoHeader exAddrs 11 = exSrc ++ exDst ++ [0, 17, 0, 11] := by decide

/-- RFC 768 Fields: a Length past the octets IP delivered is rejected, and
no acceptance is allowed. -/
example : Receive (exRecvCtx false) ((layout exDatagram 0x4A37).take 10)
    (.reject .lengthExceedsPayload false false) :=
  rejectWithoutLogs ⟨⟨1234, 53, 11, 0x4A37⟩, by decide, by decide⟩

example (d : Delivered) :
    ¬ Receive (exRecvCtx false) ((layout exDatagram 0x4A37).take 10) (.accept d) := by
  rintro ⟨h, hp, hl, _⟩
  have e : parseHeader ((layout exDatagram 0x4A37).take 10) = some ⟨1234, 53, 11, 0x4A37⟩ := by
    decide
  rw [e] at hp
  cases hp
  exact absurd hl.2 (by decide)

/-- RFC 1122 4.1.3.6: the example datagram from an invalid source (as IP
classifies it) is never accepted, whatever its checksum. -/
example (d : Delivered) :
    ¬ Receive { addrs := exAddrs, sourceInvalid := true } (layout exDatagram 0x4A37) (.accept d) := by
  rintro ⟨_, _, _, hs, _⟩
  cases hs

example : Receive { addrs := exAddrs, sourceInvalid := true } (layout exDatagram 0x4A37)
    (.reject .invalidSource false false) :=
  rejectWithoutLogs rfl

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

theorem toWire_beBytes (w n : Nat) : toWire (beBytes w n) = Wire.beBytes w n := by
  simp only [toWire, beBytes, List.map_map]
  exact List.map_id' _

/-- The two octets of a 16-bit value read back as that value. -/
theorem be16_beBytes {n : Nat} (hn : n < 65536) {hi lo : UInt8} (h : beBytes 2 n = [hi, lo]) :
    be16 hi lo = n := by
  show Wire.beNat (toWire [hi, lo]) = n
  rw [← h, toWire_beBytes, Wire.beNat_beBytes]
  exact Nat.mod_eq_of_lt hn

theorem beBytes_two (n : Nat) : ∃ hi lo, beBytes 2 n = [hi, lo] := ⟨_, _, rfl⟩

@[simp] theorem length_beBytes (w n : Nat) : (beBytes w n).length = w := by
  simp [beBytes]

@[simp] theorem length_headerBytes (h : Header) : (headerBytes h).length = headerLen := by
  simp [headerBytes, headerLen]

/-- A datagram's octets are its header's octets followed by its data. -/
theorem layout_eq (d : Datagram) (x : Nat) :
    layout d x = headerBytes ⟨d.srcPort, d.dstPort, headerLen + d.data.length, x⟩ ++ d.data :=
  rfl

/-- A written header reads back, whatever follows it (RFC 768 Format). -/
theorem parseHeader_headerBytes (h : Header) (hw : h.Writable) (rest : Bytes) :
    parseHeader (headerBytes h ++ rest) = some h := by
  obtain ⟨hs, hd, -, hl, hc⟩ := hw
  obtain ⟨a, b, hab⟩ := beBytes_two h.srcPort
  obtain ⟨c, e, hce⟩ := beBytes_two h.dstPort
  obtain ⟨f, g, hfg⟩ := beBytes_two h.length
  obtain ⟨x, y, hxy⟩ := beBytes_two h.checksum
  simp only [headerBytes, hab, hce, hfg, hxy, List.cons_append, List.nil_append, parseHeader,
    be16_beBytes hs hab, be16_beBytes hd hce, be16_beBytes hl hfg, be16_beBytes hc hxy]

theorem decodeHeader_headerBytes (h : Header) (hw : h.Writable) (rest : Bytes) :
    decodeHeader (headerBytes h ++ rest) = .ok h := by
  simp only [decodeHeader, parseHeader_headerBytes h hw rest]
  simp only [Nat.not_lt.mpr hw.2.2.1, ↓reduceIte]

/-- Reading the header finds exactly the headers the receive rules accept. -/
theorem decodeHeader_ok (b : Bytes) (h : Header) :
    decodeHeader b = .ok h ↔ parseHeader b = some h ∧ headerLen ≤ h.length := by
  unfold decodeHeader
  split
  · rename_i hp; simp [hp]
  · rename_i h' hp
    rw [hp]
    by_cases hl : h'.length < headerLen
    · simp only [hl, ↓reduceIte]
      constructor
      · intro e; cases e
      · rintro ⟨e, hle⟩; cases e; omega
    · simp only [hl, ↓reduceIte]
      constructor
      · intro e; cases e; exact ⟨rfl, by omega⟩
      · rintro ⟨e, -⟩; cases e; rfl

/-- Each refusal of the header read is a rejection the receive rules allow,
whatever the context. -/
theorem decodeHeader_rejects (b : Bytes) (e : RecvError) (he : decodeHeader b = .error e)
    (ctx : RecvCtx) : RejectAllowed ctx b e := by
  unfold decodeHeader at he
  split at he
  · rename_i hp; cases he; exact hp
  · rename_i h hp
    split at he
    · rename_i hl; cases he; exact ⟨h, hp, hl⟩
    · cases he

/-- A datagram can be encoded exactly when it fits the header (RFC 768): the
transmitted computed checksum is always an allowed Checksum field. -/
theorem encodes_iff_fits (ctx : SendCtx) (d : Datagram) :
    (∃ out, Encodes ctx d out) ↔ d.Fits := by
  constructor
  · rintro ⟨_, hs, hd, hl, _⟩
    exact ⟨hs, hd, hl⟩
  · rintro ⟨hs, hd, hl⟩
    exact ⟨_, hs, hd, hl, _, rfl, Or.inl rfl⟩

/-- What is sent reads back (RFC 768): an encoding is the datagram's header,
with Length header plus data, followed by the data and nothing else; the
header decodes, and the receiver's data is the sent data. -/
theorem encodes_decodes (ctx : SendCtx) (d : Datagram) (out : Bytes) (he : Encodes ctx d out) :
    ∃ x, out = layout d x ∧
      decodeHeader out = .ok ⟨d.srcPort, d.dstPort, headerLen + d.data.length, x⟩ ∧
      datagramBytes out ⟨d.srcPort, d.dstPort, headerLen + d.data.length, x⟩ = out ∧
      datagramData out ⟨d.srcPort, d.dstPort, headerLen + d.data.length, x⟩ = d.data := by
  obtain ⟨hs, hd, hl, x, rfl, hx⟩ := he
  have hx16 : x < 65536 := by
    rcases hx with rfl | ⟨rfl, -⟩
    · unfold transmittedChecksum computedChecksum
      split
      · decide
      · have := Nat.sub_le 65535 (Wire.onesSum (toWire (pseudoHeader ctx.checksumAddrs
          (layout d 0).length ++ zeroChecksumField (layout d 0))))
        unfold Wire.internetChecksum
        omega
    · decide
  have hw : Header.Writable ⟨d.srcPort, d.dstPort, headerLen + d.data.length, x⟩ :=
    ⟨hs, hd, by simp [headerLen], by unfold maxLength at hl; dsimp only; omega, hx16⟩
  have hlen : (layout d x).length = headerLen + d.data.length := by
    rw [layout_eq, List.length_append, length_headerBytes]
  refine ⟨x, rfl, by rw [layout_eq]; exact decodeHeader_headerBytes _ hw _, ?_, ?_⟩
  · simp only [datagramBytes]
    rw [← hlen, List.take_length]
  · simp only [datagramData, datagramBytes]
    rw [← hlen, List.take_length, layout_eq, List.drop_left' (length_headerBytes _)]

-- Reading the fields takes more unfolding than the default depth allows.
set_option maxRecDepth 4096 in
/-- The worked datagram's header reads back, and a
Length of seven is refused as RFC 768 Fields requires. -/
example : decodeHeader (layout exDatagram 0x4A37) = .ok ⟨1234, 53, 11, 0x4A37⟩ := by rfl

set_option maxRecDepth 4096 in
example : decodeHeader [0x04, 0xD2, 0x00, 0x35, 0x00, 0x07, 0, 0] = .error .lengthBelowMinimum := by
  rfl

set_option maxRecDepth 4096 in
example : decodeHeader [0x04, 0xD2, 0x00, 0x35, 0x00, 0x0B, 0x4A] = .error .truncatedHeader := by
  rfl

end Udp

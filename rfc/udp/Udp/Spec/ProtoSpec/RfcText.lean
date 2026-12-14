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
| 6936 5 items 3, 4, 5 | The tunnel protocol adds integrity checks where corruption can rise, carries a CRC for non-IP payloads, and accumulates no incorrect state from corrupt headers | `TunnelAssessment`, `TunnelRequirements` (optional: `UdpTunnelExtSpec`, a rule on the tunnel protocol), `TunnelMode.requirements` |
| 8085 3.4.1 | The tunnel application checks the source and destination IPv6 addresses of a zero-checksum packet and discards on failure; one deployed in the general Internet can fall back to checksums | `TunnelMode.addressesValid`, `ZeroChecksumAddressesValid`, `RecvError.zeroChecksumAddresses`, `AcceptAllowed`, `TunnelRequirements` |

SHOULD and RECOMMENDED index. Each is stated beside the mandatory rule
it refines.

| RFC section | Recommendation | Definition stating it |
| --- | --- | --- |
| 8200 8.1; 6936 4 item 8 | Log the discard of an IPv6 zero checksum on a port not enabled for it | `ReceiveRecommended`, `Outcome.reject` (`zeroChecksumLogged`) |
| 6936 4 item 9 | Identify zero-checksum discards apart from the standard log | `ReceiveRecommended`, `Outcome.reject` (`logged`) |
| 6936 4 item 2 | By default, no port sends zero checksums | `noTunnelPorts`, `SendCtx.tunnelPorts` |
| 6936 5 items 2, 6, 7 | The transported protocol has an integrity mechanism and sends keepalives with a zero checksum, and with a calculated one where it can fall back | `TunnelRecommendations` (optional: `UdpTunnelExtSpec`, a rule on the tunnel protocol) |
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

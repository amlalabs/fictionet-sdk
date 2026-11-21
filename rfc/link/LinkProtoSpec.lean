import WirePrelude

/-
# Link layer: specification from the standards

Written from the standards' text alone, with no reference to any
implementation.

## Mandatory requirements

Names below are relative to `Link`. Each row names the existing rule,
including mandatory field and format rules in standards predating RFC 2119.
Send and receive obligations are separate where their treatment differs.
The rules over a station's tables and lifetimes are in `LinkHostRules`; router timers, router
configuration management, proxy membership and future option design are
outside this wire specification, as described under Scope below.

| Standard section | MUST or MUST NOT obligation | Definition |
| --- | --- | --- |
| IEEE 802.3 3.2.3, 3.2.6 | Address order; big-endian Length/Type; distinguish length from type | `Eth.macAt`, `Eth.header`, `Eth.decodeFor` |
| IEEE 802.3 3.2.3 | Transmit an individual source MAC address | `Eth.isGroup`, `Eth.Encodes` |
| IEEE 802.3 3.2.7, 3.2.8, 4.2.4.2.2 | Enforce minimum size and length consistency; allow only the specified padding | `Eth.decodeFor`, `Eth.padAllowed`, `Eth.padLengthOk`, `Eth.Encodes` |
| IEEE 802.3 3.2.7, 4.2.7.1 | A sent frame fits the sender's frame capacity: basic, Q-tagged or envelope | `Eth.FrameLimit.withoutFcs`, `Eth.EncodesFor`, `Eth.Encodes` |
| IEEE 802.3 3.2.9, 4.2.4 | Generate and check the frame check sequence | `Eth.fcsOctets`, `Eth.decodeWithFcsFor`, `Eth.EncodesWithFcs` |
| IEEE 802.1Q 9.2 to 9.6 | C-tag TPID, PCP, DEI, VID and octet order | `Eth.tciOf`, `Eth.tciBytes`, `Eth.header` |
| IEEE 802.1Q 6.9.1, 9.3, table 9-2 | Reject and never transmit VID 4095; admit priority VID zero | `Eth.decodeFor`, `Eth.Encodes` |
| IEEE 802.1Q 6.9.3 | Send DEI zero and ignore received DEI when disabled; use drop eligibility when enabled | `Eth.EncodesAtPort`, `Eth.Tci.dropEligible` |
| IEEE 802.1Q G.2.1 | Admit both tagged end-station padding conventions | `Eth.padAllowed`, `Eth.padLengthOk` |
| RFC 894, Frame Format | IPv4 EtherType 0x0800; pad with octets of zero to the minimum frame size; an IP datagram of at most 1500 octets | `Eth.etherTypeIPv4`, `Eth.ZeroPadded`, `Eth.Ipv4Encodes` |
| RFC 1122 2.3.3; RFC 1042, Header Format | Receive RFC 1042 packets intermixed with RFC 894 packets: a length frame whose LLC data starts with DSAP 170, SSAP 170, Control 3, Organization Code 0 and an EtherType | `Eth.snapHeader`, `Eth.snapClient`, `Eth.Frame.client`, `Arp.ofFrame` |
| RFC 826, Packet format, Generalization | ARP EtherType; fields and addresses in order, with high octets first and no inter-address padding | `Arp.bytes`, `Arp.decode`, `Arp.WellFormed`, `Arp.EthFrameFor` |
| RFC 2464 2 | Ignore MTU values above Ethernet's maximum or a smaller configured MTU | `Nd.mustIgnore`, `Nd.Receives` |
| RFC 2464 2 | An IPv6 packet sent on Ethernet is no longer than the link MTU, 1500 octets unless reduced | `Nd.maxEthernetMtu`, `Nd.Ipv6Encodes` |
| RFC 2464 4, 5 | The interface identifier is the EUI-64 of the built-in address with the U/L bit complemented; the link-local address appends it to FE80::/64 | `Nd.interfaceIdentifier`, `Nd.linkLocalOf` |
| RFC 4861 6.3.4; RFC 4862 5.5.3 b) | A host ignores a Prefix Information option for the link-local prefix, for on-link determination and for address autoconfiguration | `Nd.mustIgnore`, `Nd.Receives` |
| RFC 2464 3 | IPv6 uses EtherType 0x86DD, allowing Ethernet padding | `Nd.EthFrameOk`, `Nd.EncodesInEthernet`, `Nd.ReceivesInEthernet` |
| RFC 2464 6 | Link address options have length one and carry the current six-octet Ethernet address | `Nd.optionSenderOk`, `Nd.linkAddrOk`, `Nd.ethLinkAddr` |
| RFC 2464 7 | Map multicast to 33-33 followed by the final four IPv6 octets | `Nd.multicastMac`, `Nd.EthFrameOk` |
| RFC 4861 4.1 to 4.5 | Send reserved fields zero; receive without interpreting them | `Nd.fixedReservedZero`, `Nd.bodyOf`, `Nd.commonBroken` |
| RFC 4861 4.1 to 4.5 | Unknown options never prevent continued processing | `Nd.interpret`, `Nd.usedOptions`, `Nd.Receives` |
| RFC 4861 4.1 | Unspecified-source RS omits the source link address option | `Nd.Encodes`, `Nd.commonBroken` |
| RFC 4861 4.1, 6.3.7 | A host sends Router Solicitations to the all-routers multicast address | `Nd.Encodes` |
| RFC 4861 4.2 | RA source is the assigned link-local address | `Nd.Encodes`, `Nd.commonBroken` |
| RFC 4861 4.3 | NS target is not multicast; unspecified source omits SLLA; multicast resolution includes SLLA | `Nd.Encodes`, `Nd.commonBroken` |
| RFC 4861 4.4 | NA target is not multicast; multicast or unsolicited NA clears Solicited | `Nd.Encodes`, `Nd.commonBroken` |
| RFC 4861 4.4 | Responses to multicast NS include the target link address | `Nd.Encodes` |
| RFC 4861 4.5 | Redirect source is assigned link-local; target is the destination or a better router's link-local address | `Nd.Encodes`, `Nd.commonBroken` |
| RFC 4861 4.6 | Discard the whole ND message for a zero-length option | `Nd.scanOptions`, `Nd.commonBroken`, `Nd.Rejects` |
| RFC 4861 4.6.1 | Ignore source and target link address options in message kinds that do not use them | `Nd.Kind.uses`, `Nd.usedOptions` |
| RFC 4861 4.6.2 | Send both reserved fields zero and ignore them on receipt | `Nd.optionSenderOk`, `Nd.interpret` |
| RFC 4861 4.6.2 | Preferred lifetime never exceeds valid lifetime on send | `Nd.optionSenderOk` |
| RFC 4861 4.6.2 | Send zero prefix bits after the prefix length; receive without interpreting those bits | `Nd.optionSenderOk`, `Nd.maskPrefix`, `Nd.interpret` |
| RFC 4861 4.6.2 | Ignore PIO outside RA | `Nd.Kind.uses`, `Nd.usedOptions` |
| RFC 4861 4.6.3 | Send Redirected Header reserved fields zero; ignore them on receipt and ignore this option outside Redirect | `Nd.optionSenderOk`, `Nd.interpret`, `Nd.Kind.uses` |
| RFC 4861 4.6.4 | Send MTU reserved fields zero; ignore them on receipt and ignore this option outside RA | `Nd.optionSenderOk`, `Nd.interpret`, `Nd.Kind.uses` |
| RFC 4861 6.1.1 | Hosts discard RS; routers discard RS failing hop limit, checksum, code, minimum length, nonzero option lengths or unspecified-source SLLA exclusion | `Nd.broken`, `Nd.commonBroken`, `Nd.Rejects`, `Nd.Receives` |
| RFC 4861 6.1.2 | Discard RA failing link-local source, hop limit, checksum, code, minimum length or nonzero option lengths | `Nd.commonBroken`, `Nd.Rejects`, `Nd.Receives` |
| RFC 4861 6.1.1, 6.1.2 | Ignore reserved, unknown and unused defined options while processing the message | `Nd.bodyOf`, `Nd.interpret`, `Nd.usedOptions`, `Nd.Receives` |
| RFC 4861 6.2.1 | Advertisements default disabled; MaxRtrAdvInterval ranges from 4 to 65535 seconds (RFC 8319 4); MinRtrAdvInterval is at least 3 seconds and at most .75 * MaxRtrAdvInterval | `Nd.Sender.advertisements`, `Nd.Sender.minRtrAdvInterval`, `Nd.Encodes` |
| RFC 4861 6.2.1 | RA ReachableTime is at most 3600000 milliseconds; RouterLifetime is zero or MaxRtrAdvInterval through 65535 seconds (RFC 8319 4) | `Nd.Encodes` |
| RFC 4861 6.2.1 | Advertised preferred prefix lifetime does not exceed valid lifetime | `Nd.optionSenderOk` |
| RFC 4861 6.2.2, 6.2.4, 6.2.5 | Only advertising interfaces send RA; hosts cannot, except final/former-router advertisements with lifetime zero | `Nd.AdvertisementState`, `Nd.Encodes` |
| RFC 4861 7.1.1 | Discard NS failing hop limit, checksum, code, minimum length, target, option lengths or unspecified-source destination/SLLA checks | `Nd.commonBroken`, `Nd.Rejects`, `Nd.Receives` |
| RFC 4861 7.1.2 | Discard NA failing hop limit, checksum, code, minimum length, nonmulticast target, multicast Solicited exclusion or option lengths | `Nd.commonBroken`, `Nd.Rejects`, `Nd.Receives` |
| RFC 4861 7.1.1, 7.1.2 | Ignore reserved, unknown and unused defined options | `Nd.bodyOf`, `Nd.interpret`, `Nd.usedOptions`, `Nd.Receives` |
| RFC 4861 7.2.2 | Multicast address-resolution NS includes SLLA | `Nd.Encodes` |
| RFC 4861 7.2.3 | Discard NS for targets neither assigned, proxied nor tentative | `Nd.broken`, `Nd.Receiver`, `Nd.Rejects` |
| RFC 4861 7.2.4 | NA Router flag matches role; multicast NS responses include TLLA | `Nd.Encodes` |
| RFC 4861 7.2.4 | Unspecified-source NS receives all-nodes NA with Solicited clear; otherwise unicast to source with Solicited set | `Nd.Cause.answers`, `Nd.Encodes` |
| RFC 4861 7.2.6 | Unsolicited NA clears Solicited and sets Router according to role | `Nd.Encodes` |
| RFC 4861 7.2.8 | Solicited proxy NA clears Override | `Nd.Encodes` |
| RFC 4861 8.1 | Host discards Redirect failing source, hop limit, checksum, code, minimum length, current first hop, destination, target or option-length checks | `Nd.broken`, `Nd.commonBroken`, `Nd.Rejects`, `Nd.Receives` |
| RFC 4861 8.1 | Ignore reserved, unknown and unused defined options; target need not match an advertised prefix | `Nd.bodyOf`, `Nd.usedOptions`, `Nd.broken` |
| RFC 4861 8.2 | Redirect target is destination or better router's link-local address | `Nd.Encodes` |
| RFC 4861 8.3 | Hosts never transmit Redirect | `Nd.Encodes` |
| RFC 4861 9 | Recognize all five defined options, ignore unknown options, retain valid options alongside unknown ones, and process arbitrary order and repetition | `Nd.interpret`, `Nd.Kind.uses`, `Nd.usedOptions`, `Nd.Receives` |
| RFC 4861 4.6.3, 8.2, 9 | Bound Redirect to IPv6 minimum MTU and quote as much of the triggering packet as fits | `Nd.RedirectQuote`, `Nd.Encodes`, `Nd.ProtectedRedirectMaximal` |
| RFC 4861 9 | Adding options never exceeds link MTU, including IP and encapsulation overhead | `Nd.Encodes`, `Nd.Ipv6PacketMatches`, `Nd.EncodesInEthernet` |
| RFC 4861 11.2 | Authenticate AH/ESP ND; silently discard authentication failures | `Nd.Ipv6Layer`, `Nd.ExtensionChain`, `Nd.ReceivesInEthernet` |
| RFC 4443 2.3; RFC 8200 8.1 | Compute and verify ICMPv6 checksum with the IPv6 pseudo-header and actual final destination | `Nd.pseudoHeader`, `Nd.checksumValid`, `Nd.checksumFor`, `Nd.Ipv6PacketMatches` |
| RFC 6980 5 | Do not send fragmented ND; discard ND with any Fragment header, including atomic fragments | `Nd.ExtensionChain`, `Nd.EncodesInEthernet`, `Nd.ReceivesInEthernet` |
| RFC 5095 3 | Routing Type zero cannot be processed as a recognized routing header | `Nd.ExtensionChain.routing` |
| RFC 8200 4.1 | Hop-by-Hop header appears only immediately after the base header | `Nd.ExtensionChain.options` |
| RFC 4302 2; RFC 4303 2, 3 | Bind AH/ESP lengths and authenticated contents to the supplied security provider | `Nd.ExtensionChain.authentication`, `Nd.ExtensionChain.esp`, `Nd.Ipv6Layer` |
| RFC 4291 2.5.2, 2.7 | Assigned/proxied/DAD addresses are neither unspecified nor multicast; forwarded Redirect triggers have valid unicast sources | `Nd.Sender.WellFormed`, `Nd.Receiver.WellFormed`, `Nd.Encodes` |

Sources:
* IEEE 802.3 clause 3 (MAC frame and packet format: addresses, Length/Type,
  MAC client data, pad, frame check sequence, frame size limits) and clause 4
  (MAC receive checks for frame size and Length/Type consistency).
* IEEE 802.1Q-2014 clauses 6.9.1, 6.9.3 and 9.2 to 9.6, tables 9-1
  and 9-2, and annex G.2.1 (C-tag reception, PCP/DEI, reserved VIDs,
  byte order and both tagged padding conventions).
* RFC 894 (IPv4 in Ethernet II frames: EtherType 0x0800, zero padding and
  the 1500-octet datagram limit) and RFC 7042 section 3 (the EtherType
  registry values used here).
* RFC 1122 section 2.3.3 and RFC 1042, Header Format and Frame Format (an
  IP datagram or ARP packet in an IEEE 802.3 length frame behind the 802.2
  LLC and SNAP headers, which a host on an Ethernet should be able to
  receive).
* RFC 826 (ARP: packet format, generation and the reception algorithm).
* RFC 2464 sections 2 to 7 (IPv6 over Ethernet: the MTU limit, EtherType
  0x86DD, the interface identifier and link-local address, the Ethernet
  form of the link-layer address option, multicast mapping).
* RFC 4862 section 5.5.3 b) (a Prefix Information option for the
  link-local prefix is ignored for address autoconfiguration).
* RFC 4861 section 4 (Neighbor Discovery message and option formats), with
  the validity checks of sections 6.1, 7.1 and 8.1, the option rules of
  section 9, the field limits of section 6.2.1, the flag rules of sections
  7.2.4, 7.2.6 and 7.2.8, the Redirect rules of sections 8.2 and 8.3 and the
  link-local prefix rule of section 6.3.4, which say which messages are
  valid, which options a receiver acts on and what a sender must put in the
  fields.
* RFC 8319 section 4 (raises the section 4.2 Router Lifetime and section
  6.2.1 MaxRtrAdvInterval and AdvDefaultLifetime ceilings to 65535 seconds).
* RFC 4443 section 2.3 and RFC 8200 section 8.1 (the ICMPv6 checksum and
  pseudo-header), RFC 4291 sections 2.4, 2.5.2, 2.5.6 and 2.7.1 (the address
  kinds the ND checks name), RFC 8200 section 5 (the 1280-octet minimum MTU
  the Redirect size rule refers to).
* RFC 6980 section 5 (no Fragment header in any of the five ND messages),
  RFC 5095 section 3 (Routing Type zero treated as unrecognized), and RFC 4302
  sections 2.1 to 2.6 and RFC 4303 sections 2 and 3 (AH/ESP encapsulation
  at the IPv6 security boundary named by RFC 4861 sections 3.3 and 11.2).

## How the spec is organised

Each protocol has the same four parts.

1. Decoders give every field its standard meaning or report a local error.
   Receive relations distinguish mandatory rejection from permitted policy
   choices: Ethernet maximum-size enforcement is optional, and undefined
   Length/Type values have no standard interpretation. ND validity also
   depends on the receiving interface and the node's role.
2. Where a receiver rejects for several independent reasons and the
   standard gives no order (Neighbor Discovery's checks are a list joined by
   "all of the following"), rejection is stated as the set of broken rules,
   and a receiver may report any one of them. None of these rejections puts
   anything on the wire: they are silent discards.
3. An encoder relation `...Encodes req b`: the byte strings a sender may
   emit for a request. It is a relation because the standards leave choices
   (pad contents, ARP's target hardware address in a request, option order
   and repetition).
4. Processing rules that the standard states on decoded messages (ND's
   "options not used by this message are ignored"). RFC 826's reception
   algorithm updates a translation table, so it is in `LinkHostRules` (`Arp.receive`).

`Interface`, at the end, is the codec the engine calls: its calls and the
obligations an implementation proves.

Byte strings are `List UInt8`; multi-octet numbers are big-endian ("high
byte first", RFC 826; IEEE 802.3 clause 3.2.6 for Length/Type) and read as
`Nat`.

## Scope

The C-tag obligations are stated at these definitions:

| IEEE 802.1Q-2014 section | Obligation | Definition |
| --- | --- | --- |
| 9.2 to 9.6, figure 9-1 | TPID, byte order and PCP/DEI/VID layout | `Eth.header`, `Eth.tciBytes`, `Eth.tciOf` |
| 6.9.1 b), table 9-2 | Discard VID 4095, permit priority tag VID zero | `Eth.decodeFor` |
| 9.3, table 9-2 | Tag representation and no transmitted VID 4095 | `Eth.Encodes` |
| 6.9.3 | Disabled DEI sends zero; enabled DEI carries drop eligibility | `Eth.EncodesAtPort` |
| 6.9.3 | Ignore received DEI when disabled; combine it with PCP when enabled | `Eth.Tci.dropEligible` |
| G.2.1 c), d) | Both end station padding conventions | `Eth.padAllowed`, `Eth.padLengthOk` |

* Ethernet: basic, Q-tagged and envelope frames, as a host
  interface hands them over (destination address to the end of the pad) and,
  separately, with the frame check sequence. Type frames (Ethernet II) carry
  their data with the pad, which the upper layer strips. Length frames carry
  exactly the indicated octets, with the pad rules of clauses 3.2.7 and 3.2.8.
  The outer C-tag is decoded; further encapsulations remain client octets.
* ARP: RFC 826's packet format and its Ethernet framing, for every hardware
  and protocol type (the format is generic), with the Ethernet/IPv4 case
  named.
* Neighbor Discovery: all five messages (Router Solicitation, Router
  Advertisement, Neighbor Solicitation, Neighbor Advertisement, Redirect)
  and all five options of RFC 4861 section 4.6, their receive validity
  checks and every MUST and MUST NOT on their fields.

## Left out, with reasons

* The physical layer (preamble, start frame delimiter, inter-packet gap,
  carrier extension, collisions, the half-duplex slot time): it sits below
  the frame boundary. A Fictionet link carries whole frames, so the frame
  starts at the destination address. The receive check that frames shorter
  than minFrameSize are discarded, which is what collision fragments become,
  is kept.
* Inner encapsulation semantics of provider S-tags, further stacked tags
  and MACsec: these belong to their respective MAC clients and service
  boundaries. Their envelope frames are included up to 2000 octets with
  FCS, and their payload is preserved (IEEE 802.3 clause 3.2.7).
* Contents of MAC Control frames (EtherType 0x8808, PAUSE and PFC, IEEE
  802.3 clause 31 and annexes 31B and 31D): link flow control between the
  two ends of one cable, handled by the interface hardware. A Fictionet link
  has no cable. They decode as an opaque EtherType payload.
* Sending RFC 1042 packets, and LLC contents other than RFC 1042's: a host
  "MAY be able to send packets using RFC-1042 encapsulation" (RFC 1122
  section 2.3.3) and this one sends RFC 894 only, the required default.
  Received RFC 1042 packets are read (`Eth.Frame.client`); any other
  length frame decodes with its LLC payload kept as octets. IPv6 is sent
  and received in type frames only (RFC 2464 section 3).
* Bridge behaviour of IEEE 802.1Q (VLAN membership, PVID, ingress
  filtering, forwarding, priority regeneration): a bridge function, not an
  end station's. The station-level tag rules (format, reserved VIDs,
  priority tagging with VID 0) are stated.
* ARP table aging and timeouts: RFC 826 says "The implementation of these
  is outside the scope of this protocol". The reception step is stated in
  `LinkHostRules` (`Arp.receive`); the
  table may also lose entries between packets.
* RFC 5227 (ARP probes and announcements) and RARP/InARP opcodes: other
  RFCs, not in the requested set. Their packets are RFC 826 packets and
  decode here, with the opcode kept as a number. A host that probes needs
  from its peers only RFC 826 (RFC 5227 section 1.3: "all that is required
  is that the peers on the same link correctly implement the ARP protocol
  as given in RFC 826").
* The algorithms of RFC 4861 sections 5 to 8 beyond message validation
  (neighbor cache states and timers, router and prefix lists, default router
  selection, randomized timers, what a received option changes in host
  state, such as copying an MTU value into LinkMTU): these relate messages to a
  node's state over time, which is the job of the ND engine's spec. This
  file states section 4's wire and option semantics and the cited validation
  and sending rules using fixed environmental facts (the node's role, the
  interface's valid and tentative addresses and those under Duplicate Address Detection, the
  host's first hop for a destination, the solicitation being answered, the
  Router Solicitation a Router Advertisement answers, the packet that
  triggered a Redirect, the better first hop it names and the target's
  link-layer address, the addresses a node proxies for, and a manually
  configured MTU). These facts describe the actual interface and events;
  they are not choices an encoder may invent. Establishing that a packet
  was received or forwarded and that a selected next hop is better is an
  engine trace obligation, not a Boolean witness in this message relation.
  The on-link effects of L-clear and absent options, and preservation of
  router routing tables on Redirect reception, are stated in
  `LinkHostRules` (`Nd.OnLinkEffects`, `Nd.ReceivesWithRoutes`).
  That includes section 6.3.4's rule that a host ignores
  an on-link Prefix Information option for the link-local prefix, and the
  range an MTU option's value must be in to be used (section 6.3.4 and RFC
  2464 section 2). Section 6.2.6's random delay and rate limit for Router
  Advertisements and section 7.2.4's anycast delay are timer rules and
  belong there too; the destinations 6.2.6 allows for a solicited Router
  Advertisement and the 6.2.1 ranges of MaxRtrAdvInterval and
  MinRtrAdvInterval are stated here.
* Options defined in other RFCs (RDNSS, route information, nonce, SEND
  options): not in RFC 4861. They decode as unrecognized options and are
  ignored, as section 9 requires.
* The IPv6 header itself and other ICMPv6 messages: they belong to the IP
  and ICMPv6 specs. ND here takes the IP source, destination and hop limit
  and the ICMPv6 message bytes. Serialized extension headers are supplied
  by the IPv6 layer and counted in packet-size constraints. `Ipv6PacketMatches`
  binds the actual base header, complete extension chain and ICMP bytes;
  `EncodesInEthernet` and `ReceivesInEthernet` compose these with Ethernet.
  IPv6 option semantics and type-specific routing processing remain the IP
  protocol's duties. Cryptographic transforms belong to the IPv6 security
  layer (RFC 4861 sections 3.3 and 11.2); `Ipv6Layer` supplies the actual
  routing decoder and authenticated AH/ESP opening operations, rather than
  an independently supplied acceptance flag. No chain length, order or
  repetition limit is imposed beyond the Hop-by-Hop placement rule and the
  packet length. A Fragment header is forbidden by RFC 6980 section 5.
* SEND (RFC 3971): not requested, and ND section 11.2 leaves it to that RFC.
-/

namespace Link

/-! ## Octet strings and numbers -/

/-- A byte string. -/
abbrev Bytes := List UInt8

/-- One octet as the shared prelude's byte (`Wire.Byte`), and back. -/
def toWire (x : UInt8) : Wire.Byte := ⟨x.toBitVec⟩
def ofWire (x : Wire.Byte) : UInt8 := UInt8.ofBitVec x.bv

/-- The octet at index `i`, or 0 past the end. Used only after a length
check has shown the index is in range. -/
def byteAt (b : Bytes) (i : Nat) : Nat := (b.getD i 0).toNat

/-- A 16-bit big-endian number at index `i`. -/
def be16At (b : Bytes) (i : Nat) : Nat := byteAt b i * 256 + byteAt b (i + 1)

/-- A 32-bit big-endian number at index `i`. -/
def be32At (b : Bytes) (i : Nat) : Nat :=
  ((byteAt b i * 256 + byteAt b (i + 1)) * 256 + byteAt b (i + 2)) * 256
    + byteAt b (i + 3)

/-- `n` as two big-endian octets (`n < 65536`). -/
def u16 (n : Nat) : Bytes := (Wire.beBytes 2 n).map ofWire

/-- `n` as four big-endian octets (`n < 2^32`). -/
def u32 (n : Nat) : Bytes := (Wire.beBytes 4 n).map ofWire

/-- The `n` octets starting at index `i`. -/
def slice (b : Bytes) (i n : Nat) : Bytes := (b.drop i).take n

/-! ## Part 1. Ethernet frames (IEEE 802.3 clause 3, IEEE 802.1Q clause 9) -/

namespace Eth

/-- A 48-bit MAC address, in the order its octets appear in the frame
(IEEE 802.3 clause 3.2.3). -/
abbrev Mac := Vector UInt8 6

/-- The six octets at index `i` as an address. -/
def macAt (b : Bytes) (i : Nat) : Mac := Vector.ofFn fun j => b.getD (i + j.val) 0

/-- The I/G bit: the first bit transmitted, which is the least significant
bit of the first octet (IEEE 802.3 clauses 3.2.3 a) and 3.3). Set means a
group address. -/
def isGroup (m : Mac) : Bool := m[0].toNat % 2 == 1

/-- The U/L bit, the second bit transmitted (IEEE 802.3 clause 3.2.3 b)).
Set means a locally administered address. -/
def isLocal (m : Mac) : Bool := m[0].toNat / 2 % 2 == 1

/-- The broadcast address: all ones (IEEE 802.3 clause 3.2.3 c)). -/
def broadcast : Mac := Vector.replicate 6 0xFF

/-- IEEE 802.3 clause 3.2.6: Length/Type values up to and including
maxValidFrame (1500) are a length. -/
def maxClientData : Nat := 1500

/-- IEEE 802.3 clause 3.2.6: values from 1536 (0x0600) up are a type. -/
def minType : Nat := 0x0600

/-- The C-VLAN tag protocol identifier (IEEE 802.1Q clause 9.5, table 9-1). -/
def tpidCTag : Nat := 0x8100

/-- minFrameSize is 64 octets with the 4-octet FCS (IEEE 802.3 clause 4.4.2),
so 60 octets from the destination address to the end of the pad. -/
def minFrameNoFcs : Nat := 60

/-- The three standardized frame capacities, including FCS (IEEE 802.3
clauses 3.2.7 and 4.2.7.1). This is a closed choice, not an arbitrary
caller-supplied size that can erase the limit. -/
inductive FrameLimit where
  | basic | qTagged | envelope
deriving DecidableEq, Repr

/-- IEEE 802.3 clause 4.2.7.1, with the four FCS octets removed. -/
def FrameLimit.withoutFcs : FrameLimit → Nat
  | .basic => 1514
  | .qTagged => 1518
  | .envelope => 1996

/-- EtherTypes named here (RFC 894, RFC 826, RFC 2464 section 3, RFC 7042
section 3 and appendix B). -/
def etherTypeIPv4 : Nat := 0x0800
def etherTypeArp : Nat := 0x0806
def etherTypeIPv6 : Nat := 0x86DD

/-- Tag control information (IEEE 802.1Q clause 9.6). -/
structure Tci where
  /-- Priority Code Point, 3 bits. -/
  pcp : Fin 8
  /-- Drop Eligible Indicator, 1 bit. -/
  dei : Bool
  /-- VLAN identifier, 12 bits. VID 0 encodes priority information without
  a VLAN identifier (table 9-2); ingress classification supplies the VLAN
  (6.9.1). It does not assert that the frame belongs to no VLAN. -/
  vid : Fin 4096
deriving DecidableEq, Repr

/-- The reserved VID 0xFFF: table 9-2 prohibits transmission in a tag
header; clause 6.9.1 b) 1) explicitly discards it on receipt. -/
def reservedVid : Nat := 0xFFF

/-- IEEE 802.1Q-2014 clause 6.9.3: the PCP decoding table supplies
`pcpDropEligible`; DEI contributes only when the port's Use_DEI is enabled.
Use_DEI defaults to false. Raw decoding retains the bit even when its
service interpretation is disabled. PCP is a code point, not necessarily
the service priority when an alternate PCP table is configured. -/
def Tci.dropEligible (t : Tci) (pcpDropEligible : Bool) (useDei : Bool := false) : Bool :=
  pcpDropEligible || (useDei && t.dei)

/-- The two octets of a TCI as a value. -/
def tciOf (hi lo : Nat) : Tci :=
  { pcp := ⟨hi / 32 % 8, by omega⟩
    dei := hi / 16 % 2 == 1
    vid := ⟨(hi % 16) * 256 + lo % 256, by omega⟩ }

/-- A TCI as two octets (IEEE 802.1Q clause 9.6: PCP in the top 3 bits, then
DEI, then the 12-bit VID). -/
def tciBytes (t : Tci) : Bytes :=
  u16 (t.pcp.val * 8192 + (if t.dei then 4096 else 0) + t.vid.val)

/-- What follows the address (and tag) fields. -/
inductive Payload where
  /-- Length/Type is a type (≥ 1536). `data` is the MAC client data with
  whatever pad the sender added: a receiver cannot tell pad from data in a
  type frame, and the client protocol determines its own length (IEEE 802.3
  clause 3.2.8; RFC 894; RFC 2464 section 3). -/
  | typed (etherType : Nat) (data : Bytes)
  /-- Length/Type is a length (≤ 1500). `data` is exactly the indicated
  octets of MAC client data (an LLC frame); the pad is removed (IEEE 802.3
  clauses 3.2.6 and 3.2.8). -/
  | llc (data : Bytes)
deriving DecidableEq, Repr

/-- A decoded frame. -/
structure Frame where
  dst : Mac
  src : Mac
  /-- The C-tag, if the outer Length/Type was 0x8100. -/
  tag : Option Tci
  payload : Payload
deriving DecidableEq, Repr

/-- Local decoding errors. Undefined Length/Type is a report that the
standard assigns no interpretation, not a mandated on-wire response or
an assertion that every MAC must discard it (IEEE 802.3 clause 4.2.9). -/
inductive Error where
  /-- Shorter than minFrameSize (IEEE 802.3 clauses 4.2.4.2.2 and 4.4.2). -/
  | tooShort
  /-- Larger than the selected frame capacity (IEEE 802.3 clauses 3.2.7,
  4.2.4.2.1 and 4.2.7.1). Reporting this is an allowed receiver choice;
  reception need not enforce the maximum size. -/
  | tooLong
  /-- Length/Type between 1501 and 1535: undefined (IEEE 802.3 clause
  3.2.6). -/
  | undefinedLengthType
  /-- A length larger than the MAC client data received, or a length
  smaller than the data where the excess is not a permitted pad (IEEE 802.3
  clauses 3.2.7, 3.2.8 and 4.2.4.2.1). -/
  | lengthMismatch
  /-- A C-tag with VID 0xFFF (IEEE 802.1Q table 9-2). -/
  | reservedVid
  /-- The frame check sequence does not match (IEEE 802.3 clause 3.2.9). -/
  | badFcs
deriving DecidableEq, Repr

/-- The pad a length frame may carry beyond its `len` octets of client data,
given the header length `h` (14, or 18 with a tag) and the total length
`total` without FCS. Pad exists only to bring a short frame up to
minFrameSize (IEEE 802.3 clause 3.2.8): the total is then exactly 60. A
tagged frame may instead keep the pad its untagged form had when the tag was
inserted, which makes the total 64 (IEEE 802.3 clause 3.2.7, Q-tagged frames;
IEEE 802.1Q-2014 annex G.2.1 c), d)). Both are allowed. -/
def padAllowed (h len total : Nat) : Prop :=
  (h + len < minFrameNoFcs ∧ total = minFrameNoFcs)
    ∨ (h = 18 ∧ h + len < 64 ∧ total = 64)

instance (h len total : Nat) : Decidable (padAllowed h len total) := by
  unfold padAllowed; exact inferInstance

/-- Decode a frame from destination address to pad, using a standardized
capacity. Maximum-size enforcement is optional (IEEE 802.3 clause
4.2.4.2.1); it does not relax length consistency or minimum-size checks.
An outer C-tag is interpreted as IEEE 802.1Q clauses 9.3 to 9.6 specify;
further encapsulations are MAC client data (802.3 clause 3.2.7). -/
def decodeFor (limit : FrameLimit) (enforceLimit : Bool) (b : Bytes) : Except Error Frame :=
  if b.length < minFrameNoFcs then .error .tooShort else
  let dst := macAt b 0
  let src := macAt b 6
  let outer := be16At b 12
  let (tag, h) : Option Tci × Nat :=
    if outer = tpidCTag then (some (tciOf (byteAt b 14) (byteAt b 15)), 18)
    else (none, 14)
  let lt := be16At b (h - 2)
  let data := b.drop h
  if enforceLimit ∧ b.length > limit.withoutFcs then .error .tooLong else
  if (tag.map (·.vid.val)) = some reservedVid then .error .reservedVid else
  if lt ≤ maxClientData then
    if lt > data.length then .error .lengthMismatch
    else if lt < data.length ∧ ¬ padAllowed h lt b.length then .error .lengthMismatch
    else .ok { dst, src, tag, payload := .llc (data.take lt) }
  else if lt < minType then .error .undefinedLengthType
  else .ok { dst, src, tag, payload := .typed lt data }

/-- Decode using the largest standardized frame capacity (IEEE 802.3
clause 3.2.7). `Receives` also represents smaller supported capacities
and the permitted choice not to enforce maximum receive length. -/
def decode (b : Bytes) : Except Error Frame := decodeFor .envelope true b

/-- Allowed receive results for whole frames without FCS, retaining the
capacity and maximum-length enforcement choices of IEEE 802.3 clauses
3.2.7 and 4.2.4.2.1. The undefined Length/Type range is reported locally
as undefined, rather than assigned an invented protocol meaning (4.2.9). -/
def Receives (b : Bytes) (out : Except Error Frame) : Prop :=
  ∃ limit enforceLimit, decodeFor limit enforceLimit b = out

/-! ### RFC 1042 packets in length frames (RFC 1122 section 2.3.3) -/

/-- RFC 1042, Header Format: the 802.2 LLC header with DSAP = SSAP = K1,
"The K1 value is 170 (decimal)", and "The control value is 3 (Unnumbered
Information)"; then the SNAP header, Organization Code K2, "The K2 value is
0 (zero)", and the EtherType. "The total length of the LLC Header and the
SNAP header is 8-octets." -/
def snapHeader (etherType : Nat) : Bytes := [170, 170, 3, 0, 0, 0] ++ u16 etherType

/-- The EtherType and data of an RFC 1042 packet carried as the LLC data of
a length frame: "IP datagrams and ARP requests and replies are transmitted
in standard 802.2 LLC Type 1 Unnumbered Information format, control code 3,
with the DSAP and the SSAP fields of the 802.2 header set to 170, the
assigned global SAP value for SNAP. The 24-bit Organization Code in the
SNAP is zero, and the remaining 16 bits are the EtherType" (RFC 1042,
Frame Format). `none` when the data does not start with those headers. -/
def snapClient (llc : Bytes) : Option (Nat × Bytes) :=
  if 8 ≤ llc.length ∧ llc.take 6 = [170, 170, 3, 0, 0, 0] then
    some (be16At llc 6, llc.drop 8)
  else none

/-- The client protocol and data of a received frame, in either
encapsulation a host on an Ethernet reads. "Every Internet host connected
to a 10Mbps Ethernet cable: MUST be able to send and receive packets using
RFC-894 encapsulation; SHOULD be able to receive RFC-1042 packets,
intermixed with RFC-894 packets" (RFC 1122 section 2.3.3). A type frame
names its EtherType (RFC 894). A length frame is an RFC 1042 packet when
its LLC data starts with the SNAP header; its data is exactly the octets
the Length field counts, the pad removed. "A receiver can distinguish
Ethernet and 802.3 frames by the value of the 802.3 Length field" (RFC
1122 section 2.3.3, Discussion). -/
def Frame.client (f : Frame) : Option (Nat × Bytes) :=
  match f.payload with
  | .typed etherType data => some (etherType, data)
  | .llc data => snapClient data

/-- A type frame's client is its EtherType and data (RFC 894). -/
theorem Frame.client_typed {f : Frame} {etherType : Nat} {data : Bytes}
    (h : f.payload = .typed etherType data) : f.client = some (etherType, data) := by
  simp [Frame.client, h]

/-- The LLC and SNAP headers in front of `data` read back as the EtherType
their last two octets spell, high octet first, and `data` (RFC 1042,
Header Format). -/
theorem snapClient_octets (hi lo : UInt8) (data : Bytes) :
    snapClient ([170, 170, 3, 0, 0, 0, hi, lo] ++ data) =
      some (hi.toNat * 256 + lo.toNat, data) := by
  simp [snapClient, be16At, byteAt]

/-- "IP = 2048, ARP = 2054" (RFC 1042, Frame Format): an IP datagram or an
ARP packet behind its SNAP header is read back whole. -/
theorem snapClient_ipv4 (data : Bytes) :
    snapClient (snapHeader etherTypeIPv4 ++ data) = some (etherTypeIPv4, data) := by
  have header : snapHeader etherTypeIPv4 = [170, 170, 3, 0, 0, 0, 8, 0] := by decide
  rw [header, snapClient_octets]
  rfl

theorem snapClient_arp (data : Bytes) :
    snapClient (snapHeader etherTypeArp ++ data) = some (etherTypeArp, data) := by
  have header : snapHeader etherTypeArp = [170, 170, 3, 0, 0, 0, 8, 6] := by decide
  rw [header, snapClient_octets]
  rfl

/-- A length frame whose LLC data is not RFC 1042's has no client here: a
different SSAP, for one. -/
example : snapClient ([170, 6, 3, 0, 0, 0, 8, 0] ++ List.replicate 20 0) = none := by decide
example : snapClient [170, 170, 3, 0, 0, 0, 8] = none := by decide

/-! ### Frame check sequence (IEEE 802.3 clause 3.2.9) -/

/-- The bits of one octet in transmission order: least significant bit
first (IEEE 802.3 clause 3.3). -/
def octetBits (x : UInt8) : List Bool := (List.range 8).map fun i => x.toNat.testBit i

/-- The bits of a byte string in transmission order. -/
def bitsOf (b : Bytes) : List Bool := b.flatMap octetBits

/-- The generator polynomial G(x) = x^32 + x^26 + x^23 + x^22 + x^16 + x^12
+ x^11 + x^10 + x^8 + x^7 + x^5 + x^4 + x^2 + x + 1, as the coefficients of
x^31 down to x^0 (the x^32 term is implicit). -/
def generatorLow : List Bool :=
  (List.range 32).map fun i => (0x04C11DB7 : Nat).testBit (31 - i)

/-- One step of polynomial long division by G(x): shift the next message
coefficient into the 32-coefficient remainder (highest degree first) and
subtract G when a term of degree 32 falls out. -/
def divStep (r : List Bool) (m : Bool) : List Bool :=
  let shifted := r.tail ++ [m]
  if r.headD false then List.zipWith (fun a g => a != g) shifted generatorLow
  else shifted

/-- The remainder of P(x) divided by G(x), where `p` lists the coefficients
of P with the highest degree first. -/
def polyRem (p : List Bool) : List Bool := p.foldl divStep (List.replicate 32 false)

/-- The CRC of the protected fields (destination address to the end of the
pad), as 32 bits in transmission order, x^31 first (IEEE 802.3 clause 3.2.9
steps a) to e)):
a) the first 32 bits are complemented;
b) the n bits are the coefficients of M(x) of degree n-1, the first bit of
   the destination address being the x^(n-1) term;
c) M(x) is multiplied by x^32 and divided by G(x), giving the remainder R(x);
d) and e) the coefficients of R(x) are complemented and form the CRC. -/
def crcBits (b : Bytes) : List Bool :=
  let bits := bitsOf b
  let m := (bits.take 32).map (! ·) ++ bits.drop 32
  (polyRem (m ++ List.replicate 32 false)).map (! ·)

/-- The four FCS octets a sender appends: the CRC bits in order, each octet
sent least significant bit first. -/
def fcsOctets (b : Bytes) : Bytes :=
  let c := crcBits b
  (List.range 4).map fun k =>
    UInt8.ofNat ((List.range 8).foldl
      (fun acc i => acc + (if c.getD (8 * k + i) false then 2 ^ i else 0)) 0)

/-- Decode a frame that ends with its 4-octet FCS. The FCS is valid when its
bits, in transmission order, are the CRC of the fields before it. -/
def decodeWithFcsFor (limit : FrameLimit) (enforceLimit : Bool) (b : Bytes) : Except Error Frame :=
  if b.length < minFrameNoFcs + 4 then .error .tooShort else
  let body := b.take (b.length - 4)
  let fcs := b.drop (b.length - 4)
  -- ReceiveDataDecap reports enforced excess size before checking the FCS
  -- (IEEE 802.3 clause 4.2.9).
  if enforceLimit ∧ body.length > limit.withoutFcs then .error .tooLong else
  if bitsOf fcs ≠ crcBits body then .error .badFcs else decodeFor limit enforceLimit body

/-- FCS validation with the envelope capacity (IEEE 802.3 clauses 3.2.9
and 3.2.7). The returned value is the decoded protocol value; keeping raw
pad octets at the MAC service interface is a separate delivery choice. -/
def decodeWithFcs (b : Bytes) : Except Error Frame := decodeWithFcsFor .envelope true b

/-- The same capacity choices with the mandatory FCS check (IEEE 802.3
clauses 3.2.9, 3.4 and 4.2.4.2.1). -/
def ReceivesWithFcs (b : Bytes) (out : Except Error Frame) : Prop :=
  ∃ limit enforceLimit, decodeWithFcsFor limit enforceLimit b = out

/-! ### Sending -/

/-- What a MAC client asks to send. -/
inductive Client where
  /-- An Ethernet II frame: EtherType and data. -/
  | typed (etherType : Nat) (data : Bytes)
  /-- A length frame: LLC data; the Length/Type field is its length. -/
  | llc (data : Bytes)
deriving DecidableEq, Repr

/-- A request to send one frame. -/
structure Request where
  dst : Mac
  src : Mac
  tag : Option Tci
  body : Client
deriving DecidableEq, Repr

/-- The Length/Type value a client body puts in the frame. -/
def Client.lengthType : Client → Nat
  | .typed et _ => et
  | .llc d => d.length

/-- The client data. -/
def Client.data : Client → Bytes
  | .typed _ d => d
  | .llc d => d

/-- The header octets: addresses, optional tag, Length/Type (IEEE 802.3
clause 3.1.1; IEEE 802.1Q clause 9.3). -/
def header (r : Request) : Bytes :=
  r.dst.toList ++ r.src.toList
    ++ (match r.tag with
        | some t => u16 tpidCTag ++ tciBytes t
        | none => [])
    ++ u16 r.body.lengthType

/-- The pad lengths a sender may add after `d` octets of client data with an
`h`-octet header (IEEE 802.3 clause 3.2.8: pad only up to minFrameSize; a
tagged frame may keep its untagged pad, totalling 64). Pad contents are not
specified, so any octets are allowed. -/
def padLengthOk (h d p : Nat) : Prop :=
  (minFrameNoFcs ≤ h + d ∧ p = 0) ∨ (h + d < minFrameNoFcs ∧ h + d + p = minFrameNoFcs)
    ∨ (h = 18 ∧ h + d < 64 ∧ h + d + p = 64)

/-- The frames (without FCS) a sender may emit for request `r`. -/
def Encodes (r : Request) (b : Bytes) : Prop :=
  -- The source address is an individual address (IEEE 802.3 clause 3.2.3).
  isGroup r.src = false
  -- A length frame has at most 1500 client octets; an envelope type frame
  -- can carry encapsulation data up to the 2000-octet total including FCS
  -- (IEEE 802.3 clauses 3.2.6 and 3.2.7).
  ∧ (header r).length + r.body.data.length ≤ FrameLimit.envelope.withoutFcs
  ∧ (∀ d, r.body = .llc d → d.length ≤ maxClientData)
  -- A type is in the type range and fits 16 bits (IEEE 802.3 clause 3.2.6).
  ∧ (∀ et d, r.body = .typed et d → minType ≤ et ∧ et < 65536)
  -- At the outer C-tag service boundary, 0x8100 is represented by `tag`,
  -- not by an untagged payload that would decode as a different frame
  -- (IEEE 802.1Q clauses 9.3 and 9.5). An encapsulated inner tag remains
  -- opaque MAC client data.
  ∧ (r.tag = none → ∀ d, r.body ≠ .typed tpidCTag d)
  -- VID 0xFFF is never transmitted in a tag (IEEE 802.1Q table 9-2).
  ∧ (∀ t, r.tag = some t → t.vid.val ≠ reservedVid)
  ∧ ∃ pad : Bytes,
      padLengthOk (if r.tag.isSome then 18 else 14) r.body.data.length pad.length
      ∧ b = header r ++ r.body.data ++ pad

/-- The frames a sender whose frame capacity is `limit` may emit for `r`.
An implementation supports basic, Q-tagged or envelope frames, with at most
1500, 1504 or 1982 octets of MAC Client Data (IEEE 802.3 clause 3.2.7). The
envelope capacity is for the prefixes and suffixes of encapsulation
protocols: the original MAC Client Data of a frame stays at most 1500
octets, so a station that sends plain untagged frames is held to `.basic`.
`Encodes` is this relation at the largest capacity. -/
def EncodesFor (limit : FrameLimit) (r : Request) (b : Bytes) : Prop :=
  (header r).length + r.body.data.length ≤ limit.withoutFcs ∧ Encodes r b

theorem encodesFor_envelope (r : Request) (b : Bytes) :
    EncodesFor .envelope r b ↔ Encodes r b :=
  ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

/-- Every pad octet of the frame `b` for `r` is zero. IEEE 802.3 clause
3.2.8 leaves pad contents open; RFC 894 fixes them for IP datagrams. -/
def ZeroPadded (r : Request) (b : Bytes) : Prop :=
  ∃ pad : Bytes, (∀ x ∈ pad, x = 0) ∧ b = header r ++ r.body.data ++ pad

/-- RFC 894, Frame Format: an IP datagram in an Ethernet frame. "The type
field of the Ethernet frame must contain the value hexadecimal 0800." "If
necessary, the data field should be padded (with octets of zero) to meet
the Ethernet minimum frame size." "The minimum length of the data field of
a packet sent over an Ethernet is 1500 octets, thus the maximum length of
an IP datagram sent over an Ethernet is 1500 octets." The frame is a basic
frame, or a Q-tagged one when it carries a C-tag. -/
def Ipv4Encodes (dst src : Mac) (tag : Option Tci) (datagram : Bytes) (b : Bytes) : Prop :=
  let r : Request := ⟨dst, src, tag, .typed etherTypeIPv4 datagram⟩
  datagram.length ≤ maxClientData ∧ Encodes r b ∧ ZeroPadded r b

/-- The frames with FCS a sender may emit for `r`. -/
def EncodesWithFcs (r : Request) (b : Bytes) : Prop :=
  ∃ f, Encodes r f ∧ b = f ++ fcsOctets f

/-- IEEE 802.1Q-2014 clause 6.9.3 at the sending port: Use_DEI defaults
to false, in which case the transmitted DEI is zero. When enabled it
encodes the service request's drop_eligible parameter. `Encodes` describes
raw wire representations; this relation additionally binds the bit to
the actual port setting and service request. -/
def EncodesAtPort (dropEligible : Bool) (r : Request) (b : Bytes)
    (useDei : Bool := false) : Prop :=
  Encodes r b ∧ ∀ t, r.tag = some t → t.dei = (useDei && dropEligible)

/-- IEEE 802.1Q-2014 figure 9-1: all PCP bits, DEI and priority tagging. -/
example : tciBytes { pcp := 7, dei := true, vid := 0 } = [0xF0, 0] := by decide

example : (tciOf 0xAF 0xFE).pcp.val = 5 ∧
    (tciOf 0xAF 0xFE).dei = false ∧ (tciOf 0xAF 0xFE).vid.val = 4094 := by decide

example : padAllowed 18 8 60 ∧ padAllowed 18 8 64 ∧ ¬ padAllowed 18 8 61 := by decide

example (t : Tci) : t.dropEligible false false = false := by
  simp [Tci.dropEligible]

example (r : Request) (b : Bytes) (t : Tci) (h : r.tag = some t)
    (bad : t.vid.val = reservedVid) : ¬ Encodes r b := by
  intro ok
  exact ok.2.2.2.2.2.1 t h bad

end Eth

/-! ## Part 2. ARP (RFC 826) -/

namespace Arp

/-- ares_op$REQUEST and ares_op$REPLY ("Definitions"). -/
def opRequest : Nat := 1
def opReply : Nat := 2

/-- ares_hrd$Ethernet ("Definitions"). -/
def hrdEthernet : Nat := 1

/-- An ARP packet ("Packet format"). The address lengths are the lengths of
the address fields: ar$hln is `sha.length` (= `tha.length`) and ar$pln is
`spa.length` (= `tpa.length`). -/
structure Packet where
  /-- ar$hrd, hardware address space, 16 bits. -/
  hrd : Nat
  /-- ar$pro, protocol address space, 16 bits; for Ethernet hardware an
  EtherType. -/
  pro : Nat
  /-- ar$op, 16 bits. RFC 826 defines 1 (REQUEST) and 2 (REPLY); the field
  is kept as received, since reception looks only at whether it is
  REQUEST. -/
  op : Nat
  /-- ar$sha, sender hardware address. -/
  sha : Bytes
  /-- ar$spa, sender protocol address. -/
  spa : Bytes
  /-- ar$tha, target hardware address. -/
  tha : Bytes
  /-- ar$tpa, target protocol address. -/
  tpa : Bytes
deriving DecidableEq, Repr

/-- Why an ARP packet is rejected. -/
inductive Error where
  /-- Fewer octets than the fixed fields and the four addresses whose
  lengths ar$hln and ar$pln give. -/
  | truncated
deriving DecidableEq, Repr

/-- Decode the Ethernet packet data of an ARP packet ("Packet format"):
hrd, pro, hln, pln, op, then sha (hln octets), spa (pln), tha (hln), tpa
(pln), with no padding between addresses ("There are no padding bytes
between addresses"). Octets after tpa are the frame's pad and are not part
of the packet. -/
def decode (b : Bytes) : Except Error Packet :=
  if b.length < 8 then .error .truncated else
  let hln := byteAt b 4
  let pln := byteAt b 5
  if b.length < 8 + 2 * hln + 2 * pln then .error .truncated else
  .ok { hrd := be16At b 0, pro := be16At b 2, op := be16At b 6,
        sha := slice b 8 hln,
        spa := slice b (8 + hln) pln,
        tha := slice b (8 + hln + pln) hln,
        tpa := slice b (8 + 2 * hln + pln) pln }

/-- The packet octets for `p`. -/
def bytes (p : Packet) : Bytes :=
  u16 p.hrd ++ u16 p.pro ++ [UInt8.ofNat p.sha.length, UInt8.ofNat p.spa.length]
    ++ u16 p.op ++ p.sha ++ p.spa ++ p.tha ++ p.tpa

/-- A well-formed packet: the hardware addresses have one length and the
protocol addresses another, each fitting the 8-bit length fields, and the
16-bit fields fit. -/
def WellFormed (p : Packet) : Prop :=
  p.tha.length = p.sha.length ∧ p.tpa.length = p.spa.length
  ∧ p.sha.length < 256 ∧ p.spa.length < 256
  ∧ p.hrd < 65536 ∧ p.pro < 65536 ∧ p.op < 65536

/-- The octets a sender may emit for packet `p`: exactly its fields. -/
def Encodes (p : Packet) (b : Bytes) : Prop := WellFormed p ∧ b = bytes p

/-- The Ethernet/IPv4 case ("Generalization": for the 10Mbit Ethernet
<ar$hrd, ar$hln> is <1, 6>; ar$pro is the IP EtherType and ar$pln 4). -/
def isEthernetIPv4 (p : Packet) : Bool :=
  p.hrd == hrdEthernet && p.pro == Eth.etherTypeIPv4
    && p.sha.length == 6 && p.spa.length == 4

/-- ARP on Ethernet: the frame type is ether_type$ADDRESS_RESOLUTION
(0x0806, RFC 826 "Packet format"; RFC 7042 appendix B). A request "is
broadcast to all stations"; a reply goes to the requester's hardware
address. The frame's source is "48.bit: Ethernet address of sender"
("Packet format"): the sending station's own hardware address, the same
address generation and the reply put in ar$sha. -/
def EthFrameFor (src : Bytes) (p : Packet) (toHw : Option Bytes) (r : Eth.Request) : Prop :=
  r.src.toList = src ∧ r.body = .typed Eth.etherTypeArp (bytes p)
  ∧ (match toHw with
     | none => r.dst = Eth.broadcast
     | some hw => r.dst.toList = hw)

/-- An ARP packet received in an Ethernet frame: the frame's type is 0x0806
and the packet decodes from its data (pad included, ignored after tpa).
The frame is an RFC 894 type frame or an RFC 1042 packet (RFC 1122 section
2.3.3; `Eth.Frame.client`). -/
def ofFrame (f : Eth.Frame) : Option (Except Error Packet) :=
  match f.client with
  | some (et, d) => if et = Eth.etherTypeArp then some (decode d) else none
  | none => none

end Arp

/-! ## Part 3. Neighbor Discovery (RFC 4861 section 4) -/

namespace Nd

/-- An IPv6 address. -/
abbrev Ip6 := Vector UInt8 16

/-- The sixteen octets at index `i`. -/
def ip6At (b : Bytes) (i : Nat) : Ip6 := Vector.ofFn fun j => b.getD (i + j.val) 0

/-- The unspecified address :: (RFC 4291 section 2.5.2). -/
def isUnspecified (a : Ip6) : Bool := a.toList.all (· == 0)

/-- Multicast: FF00::/8 (RFC 4291 section 2.7). -/
def isMulticast (a : Ip6) : Bool := a[0] == 0xFF

/-- Link-local unicast: FE80::/10 (RFC 4291 section 2.5.6). -/
def isLinkLocal (a : Ip6) : Bool := a[0] == 0xFE && a[1].toNat / 64 == 2

/-- The solicited-node multicast address of `a`: FF02:0:0:0:0:1:FF00::/104
followed by the low 24 bits of `a` (RFC 4291 section 2.7.1). -/
def solicitedNode (a : Ip6) : Ip6 :=
  Vector.ofFn fun j =>
    if j.val < 13 then
      [0xFF, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x01, 0xFF].getD j.val 0
    else a.toList.getD j.val 0

/-- Is `a` a solicited-node multicast address (of any target)? -/
def isSolicitedNode (a : Ip6) : Bool := solicitedNode a == a

/-- The all-nodes multicast address FF02::1 (RFC 4291 section 2.7.1). -/
def allNodes : Ip6 := Vector.ofFn fun j => if j.val = 0 then 0xFF else if j.val = 1 then 0x02
  else if j.val = 15 then 0x01 else 0

/-- The all-routers multicast address FF02::2 (RFC 4291 section 2.7.1). -/
def allRouters : Ip6 := Vector.ofFn fun j => if j.val = 0 then 0xFF else if j.val = 1 then 0x02
  else if j.val = 15 then 0x02 else 0

/-- ICMPv6 types (RFC 4861 sections 4.1 to 4.5). -/
inductive Kind where
  | routerSolicitation | routerAdvertisement | neighborSolicitation
  | neighborAdvertisement | redirect
deriving DecidableEq, Repr

def kindOf : Nat → Option Kind
  | 133 => some .routerSolicitation
  | 134 => some .routerAdvertisement
  | 135 => some .neighborSolicitation
  | 136 => some .neighborAdvertisement
  | 137 => some .redirect
  | _ => none

def Kind.type : Kind → Nat
  | .routerSolicitation => 133
  | .routerAdvertisement => 134
  | .neighborSolicitation => 135
  | .neighborAdvertisement => 136
  | .redirect => 137

/-- The fixed part's length, which is also the minimum ICMP length (sections
6.1.1: 8, 6.1.2: 16, 7.1.1: 24, 7.1.2: 24, 8.1: 40). Options start here. -/
def Kind.fixedLen : Kind → Nat
  | .routerSolicitation => 8
  | .routerAdvertisement => 16
  | .neighborSolicitation => 24
  | .neighborAdvertisement => 24
  | .redirect => 40

/-! ### Options (section 4.6) -/

/-- An option as framed: Type, Length in units of 8 octets (including the
type and length octets), and the `8 * len - 2` octets after them. -/
structure RawOption where
  type : Nat
  len : Nat
  body : Bytes
deriving DecidableEq, Repr

/-- Why the option area cannot be split into options. -/
inductive OptionError where
  /-- An option with Length 0: "The value 0 is invalid. Nodes MUST silently
  discard an ND packet that contains an option with length zero" (4.6). -/
  | zeroLength
  /-- The option area ends inside an option: fewer octets remain than the
  type and length fields, or than the option's Length (4.6). -/
  | truncated
deriving DecidableEq, Repr

/-- Remaining length is computed once at entry, then decremented. Rewalking
the remaining list for every short option would be quadratic. The second
result counts list-cell visits: two header cells and both the take and
drop of each body. Scalar field operations have constant cost. -/
def scanOptionsAux (remaining : Nat) (b : Bytes) :
    (List RawOption × Option OptionError) × Nat :=
  match b with
  | [] => (([], none), 1)
  | [_] => (([], some .truncated), 1)
  | t :: l :: rest =>
    if l.toNat = 0 then (([], some .zeroLength), 2)
    else if 8 * l.toNat > remaining then (([], some .truncated), 2)
    else
      let next := scanOptionsAux (remaining - 8 * l.toNat) (rest.drop (8 * l.toNat - 2))
      ((⟨t.toNat, l.toNat, rest.take (8 * l.toNat - 2)⟩ :: next.1.1, next.1.2),
        2 + 2 * (8 * l.toNat - 2) + next.2)
termination_by b.length
decreasing_by simp; omega

/-- Scan the option area (section 4.6), retaining the complete options
before a framing error. Their presence still matters to the independent
unspecified-source checks of sections 6.1.1 and 7.1.1. -/
def scanOptions (b : Bytes) : List RawOption × Option OptionError :=
  (scanOptionsAux b.length b).1

/-- Cost of this scanner, including its single initial length traversal.
This is a traversal measure, not a claim about translated Rust instructions. -/
def scanOptionsWork (b : Bytes) : Nat := b.length + (scanOptionsAux b.length b).2

/-- The linear scanner implements the same RFC framing rule, including
complete options before a malformed suffix. -/
theorem scanOptions_eq (b : Bytes) : scanOptions b =
    match b with
    | [] => ([], none)
    | [_] => ([], some .truncated)
    | t :: l :: rest =>
      if l.toNat = 0 then ([], some .zeroLength)
      else if 8 * l.toNat - 2 > rest.length then ([], some .truncated)
      else
        let next := scanOptions (rest.drop (8 * l.toNat - 2))
        (⟨t.toNat, l.toNat, rest.take (8 * l.toNat - 2)⟩ :: next.1, next.2) := by
  cases b with
  | nil => simp [scanOptions, scanOptionsAux]
  | cons t rest =>
    cases rest with
    | nil => simp [scanOptions, scanOptionsAux]
    | cons l rest =>
      simp only [scanOptions, scanOptionsAux, List.length_cons]
      by_cases zero : l.toNat = 0
      · simp [zero]
      · have positive : 0 < l.toNat := by omega
        by_cases short : 8 * l.toNat - 2 > rest.length
        · have short' : 8 * l.toNat > rest.length + 1 + 1 := by omega
          simp [zero, short, short']
        · have fits : ¬8 * l.toNat > rest.length + 1 + 1 := by omega
          have length : rest.length + 1 + 1 - 8 * l.toNat =
              (rest.drop (8 * l.toNat - 2)).length := by simp; omega
          simp only [zero, short, fits, ↓reduceIte, length]

/-- Every body cell is visited at most twice; the header charge and final
case are covered independently of option lengths and malformed suffixes. -/
theorem scanOptionsAux_work (b : Bytes) :
    (scanOptionsAux b.length b).2 ≤ 2 * b.length + 1 := by
  match b with
  | [] => simp [scanOptionsAux]
  | [_] => simp [scanOptionsAux]
  | t :: l :: rest =>
    rw [scanOptionsAux]
    split
    · simp; omega
    · rename_i nonzero
      split
      · simp; omega
      · rename_i fits
        have positive : 0 < l.toNat := by omega
        have enough : 8 * l.toNat - 2 ≤ rest.length := by
          simp only [List.length_cons] at fits
          omega
        have length : (t :: l :: rest).length - 8 * l.toNat =
            (rest.drop (8 * l.toNat - 2)).length := by simp; omega
        rw [length]
        have tail := scanOptionsAux_work (rest.drop (8 * l.toNat - 2))
        simp only [List.length_drop, List.length_cons] at tail ⊢
        omega
termination_by b.length
decreasing_by simp; omega

theorem scanOptions_work (b : Bytes) : scanOptionsWork b ≤ 3 * b.length + 1 := by
  have bound := scanOptionsAux_work b
  unfold scanOptionsWork
  omega

#print axioms scanOptions_eq
#print axioms scanOptions_work

/-- Split the entire option area, rejecting any framing error (4.6). -/
def parseOptions (b : Bytes) : Except OptionError (List RawOption) :=
  match scanOptions b with
  | (os, none) => .ok os
  | (_, some e) => .error e

/-- Option types (section 4.6). -/
def optSourceLinkAddr : Nat := 1
def optTargetLinkAddr : Nat := 2
def optPrefixInfo : Nat := 3
def optRedirectedHeader : Nat := 4
def optMtu : Nat := 5

/-- A lifetime of the Prefix Information option: "A value of all one bits
(0xffffffff) represents infinity" (4.6.2). -/
inductive Lifetime where
  | seconds (n : Nat)
  | infinity
deriving DecidableEq, Repr

def lifetimeOf (n : Nat) : Lifetime := if n = 0xFFFFFFFF then .infinity else .seconds n

/-- The prefix with the bits after the first `len` cleared: "The bits in the
prefix after the prefix length are reserved and ... ignored by the
receiver" (4.6.2). -/
def maskPrefix (a : Ip6) (len : Nat) : Ip6 :=
  Vector.ofFn fun j =>
    let x := a[j].toNat
    let keep := if len ≥ 8 * (j.val + 1) then 8 else if len ≤ 8 * j.val then 0 else len - 8 * j.val
    UInt8.ofNat (x / 2 ^ (8 - keep) * 2 ^ (8 - keep))

/-- The Prefix Information option's meaning (4.6.2). Reserved1, Reserved2
and the prefix bits after the prefix length are ignored. -/
structure PrefixInfo where
  /-- Number of leading valid bits, 0 to 128. -/
  prefixLength : Nat
  /-- L: on-link flag. -/
  onLink : Bool
  /-- A: autonomous address-configuration flag. -/
  autonomous : Bool
  validLifetime : Lifetime
  preferredLifetime : Lifetime
  /-- The prefix, masked to `prefixLength` bits. -/
  prefixAddr : Ip6
deriving DecidableEq, Repr

/-- What one option means. -/
inductive Option' where
  /-- Source Link-layer Address (4.6.1): the uninterpreted octets after the
  type and length fields; their format is the link type's (for Ethernet,
  `ethLinkAddr`). -/
  | sourceLinkAddr (addr : Bytes)
  /-- Target Link-layer Address (4.6.1). -/
  | targetLinkAddr (addr : Bytes)
  | prefixInfo (p : PrefixInfo)
  /-- Redirected Header (4.6.3): the IP header and data after the six
  reserved octets, padded to the option's 8-octet length by the sender. -/
  | redirectedHeader (data : Bytes)
  /-- MTU (4.6.4): the recommended MTU for the link. -/
  | mtu (value : Nat)
  /-- An option this document does not define: ignored (sections 4.1 to 4.5
  "Receivers MUST silently ignore any options they do not recognize", 9). -/
  | unrecognized (type : Nat) (body : Bytes)
  /-- A defined option whose Length or contents break its format: a Prefix
  Information option whose Length is not 4 (4.6.2 "Length 4") or whose
  Prefix Length exceeds 128 ("ranges from 0 to 128"), or an MTU option whose
  Length is not 1 (4.6.4 "Length 1"). -/
  | malformed (type : Nat) (body : Bytes)
deriving DecidableEq, Repr

/-- The meaning of one framed option. -/
def interpret (o : RawOption) : Option' :=
  if o.type = optSourceLinkAddr then .sourceLinkAddr o.body
  else if o.type = optTargetLinkAddr then .targetLinkAddr o.body
  else if o.type = optPrefixInfo then
    let b := o.body
    -- The body starts at the option's octet 2.
    if o.len ≠ 4 ∨ byteAt b 0 > 128 then .malformed o.type o.body
    else .prefixInfo
      { prefixLength := byteAt b 0
        onLink := byteAt b 1 / 128 % 2 == 1
        autonomous := byteAt b 1 / 64 % 2 == 1
        validLifetime := lifetimeOf (be32At b 2)
        preferredLifetime := lifetimeOf (be32At b 6)
        prefixAddr := maskPrefix (ip6At b 14) (byteAt b 0) }
  else if o.type = optRedirectedHeader then .redirectedHeader (o.body.drop 6)
  else if o.type = optMtu then
    if o.len ≠ 1 then .malformed o.type o.body else .mtu (be32At o.body 2)
  else .unrecognized o.type o.body

/-- On Ethernet the link-layer address option has Length 1 and carries the
48-bit address (RFC 2464 section 6). Any other length is not an Ethernet
address. -/
def ethLinkAddr (addr : Bytes) : Option Eth.Mac :=
  if addr.length = 6 then some (Eth.macAt addr 0) else none

/-- The option types each message uses (sections 6.1.1, 6.1.2, 7.1.1,
7.1.2, 8.1: "The only defined option(s) that may appear ..."). The contents
of other defined options "MUST be ignored and the packet processed as
normal", and 4.6.1 to 4.6.4 say the same from the option's side. -/
def Kind.uses : Kind → List Nat
  | .routerSolicitation => [optSourceLinkAddr]
  | .routerAdvertisement => [optSourceLinkAddr, optPrefixInfo, optMtu]
  | .neighborSolicitation => [optSourceLinkAddr]
  | .neighborAdvertisement => [optTargetLinkAddr]
  | .redirect => [optTargetLinkAddr, optRedirectedHeader]

/-! ### Messages (sections 4.1 to 4.5) -/

/-- The fixed part of each message, with its meaning. Reserved fields are
ignored on receipt and are not part of the value. -/
inductive Body where
  /-- Router Solicitation (4.1). -/
  | rs
  /-- Router Advertisement (4.2). -/
  -- Cur Hop Limit (`none` when 0: "unspecified (by this router)"); M,
  -- managed address configuration; O, other configuration; Router Lifetime
  -- in seconds (0: not a default router); Reachable Time and Retrans Timer
  -- in milliseconds (`none` when 0: unspecified).
  | ra (curHopLimit : Option Nat) (managed : Bool) (other : Bool)
      (routerLifetime : Nat) (reachableTime : Option Nat) (retransTimer : Option Nat)
  /-- Neighbor Solicitation (4.3). -/
  | ns (target : Ip6)
  /-- Neighbor Advertisement (4.4): R (router), S (solicited), O
  (override). -/
  | na (router solicited override : Bool) (target : Ip6)
  /-- Redirect (4.5). -/
  | redirect (target destination : Ip6)
deriving DecidableEq, Repr

/-- A decoded ND message: the fixed part and every option, in order, with
repeats kept ("There can also be multiple instances of the same option",
9). -/
structure Message where
  body : Body
  options : List Option'
deriving DecidableEq, Repr

/-- The fixed part of a message of kind `k` (the ICMP length is at least
`k.fixedLen`). -/
def bodyOf (k : Kind) (b : Bytes) : Body :=
  let opt (n : Nat) : Option Nat := if n = 0 then none else some n
  match k with
  | .routerSolicitation => .rs
  | .routerAdvertisement =>
    .ra (opt (byteAt b 4)) (byteAt b 5 / 128 % 2 == 1) (byteAt b 5 / 64 % 2 == 1)
      (be16At b 6) (opt (be32At b 8)) (opt (be32At b 12))
  | .neighborSolicitation => .ns (ip6At b 8)
  | .neighborAdvertisement =>
    .na (byteAt b 4 / 128 % 2 == 1) (byteAt b 4 / 64 % 2 == 1) (byteAt b 4 / 32 % 2 == 1)
      (ip6At b 8)
  | .redirect => .redirect (ip6At b 8) (ip6At b 24)

/-! ### The ICMPv6 checksum (RFC 4443 section 2.3, RFC 8200 section 8.1) -/

/-- The one's complement sum of the 16-bit words (RFC 1071, `Wire.onesSum`). -/
def onesSum (b : Bytes) : Nat := Wire.onesSum (b.map toWire)

/-- The IPv6 pseudo-header for ICMPv6 (RFC 8200 section 8.1): source,
destination, the 32-bit upper-layer packet length, three zero octets and
Next Header 58. -/
def pseudoHeader (src dst : Ip6) (len : Nat) : Bytes :=
  src.toList ++ dst.toList ++ u32 len ++ [0, 0, 0, 58]

/-- The IP view at the IPv6 upper-layer boundary (RFC 8200 section 8.1).
Source, destination and hop limit are the IP fields used by ND's checks.
Extension headers and their final-destination metadata are validated by
the IPv6 layer before this view is supplied. -/
structure IpFields where
  src : Ip6
  dst : Ip6
  hopLimit : Nat
  /-- Serialized extension headers before ICMPv6, already validated by the
  IPv6 layer (RFC 8200 sections 3 and 4). They count toward packet size but
  not the upper-layer length in the checksum pseudo-header (section 8.1). -/
  extensionHeaders : Bytes := []
  /-- Additional wire octets introduced by ESP protection, including its
  header, IV, padding, trailer and integrity data (RFC 4303 section 2).
  Extension headers recovered inside ESP are in `extensionHeaders`.
  `Ipv6PacketMatches` derives both from the actual protected payload. -/
  securityOverhead : Nat := 0
  /-- The final destination extracted by the IPv6 layer when a Routing
  header is present (RFC 8200 section 8.1). Otherwise absent. This is
  concrete packet metadata, not an encoder-selected checksum verdict. -/
  checksumDestination : Option Ip6 := none
deriving DecidableEq, Repr

/-- Complete IPv6 size at the ND boundary, including security expansion
(RFC 4861 section 9; RFC 8200 sections 3 and 8.1). -/
def IpFields.packetSize (ip : IpFields) (icmpLength : Nat) : Nat :=
  40 + ip.extensionHeaders.length + ip.securityOverhead + icmpLength

/-- The checksum destination (RFC 8200 section 8.1). Without extension
headers the wire destination must be used, regardless of supplied metadata.
With extensions, the validated Routing header may name a final destination
different from the current IPv6 header destination. -/
def IpFields.pseudoDestination (ip : IpFields) : Ip6 :=
  if ip.extensionHeaders.isEmpty then ip.dst else ip.checksumDestination.getD ip.dst

/-! ### IPv6 byte composition

| Standard section | Obligation | Definition |
| --- | --- | --- |
| RFC 8200 section 3 | Actual version, length, source, destination, hop limit | `Ipv6PacketMatches` |
| RFC 8200 sections 4, 4.1 | Chained Next Header; any order and repetition; Hop-by-Hop first | `ExtensionChain` |
| RFC 8200 sections 4.3, 4.4, 4.6 | Actual extension lengths, no truncation | `ExtensionChain` |
| RFC 8200 section 8.1 | Final routing destination and upper-layer checksum length | `Ipv6PacketMatches`, `pseudoHeader` |
| RFC 6980 section 5 | No Fragment header, including atomic fragments | `ExtensionChain`, `ReceivesInEthernet` |
| RFC 4861 section 11.2 | Authenticate AH/ESP; failed authentication is silent discard | `Ipv6Layer`, `ExtensionChain`, `ReceivesInEthernet` |
| RFC 4861 sections 4.5, 4.6.3, 9 | Count every extension and security octet for MTU and Redirect | `IpFields.packetSize`, `Encodes` |

This is the binding between layers, not a second specification of IPv6
option actions or routing algorithms. The IP spec supplies those rules.
RFC 8200 section 4.4 deliberately leaves recognized Routing Type formats
to their own specifications; RFC 4861 sections 3.3 and 11.2 likewise leave
cryptographic mechanisms to their security protocols.
-/

/-- Operations of the actual IPv6 routing and IPsec providers. These are
fixed dependencies of the interface, never existential encoder choices.
`routingFinal` decodes the final destination of a supported active Routing
header from its concrete octets (RFC 8200 sections 4.4 and 8.1).
`openSecurity` takes the complete IPv6 packet, protocol 50 or 51 and the
actual protected suffix; it returns its authenticated Next Header and
plaintext suffix, or none on any authentication/format failure. It includes
ESP padding/trailer validation and removal (RFC 4303 sections 2 and 3.4),
or AH integrity verification and header removal (RFC 4302 section 3.4).
The complete packet is supplied because AH authenticates IPv6 fields too.
The default has no configured routing types or security associations. -/
structure Ipv6Layer where
  routingFinal : Bytes → Option Ip6 := fun _ => none
  openSecurity : Bytes → Nat → Bytes → Option (Nat × Bytes) := fun _ _ _ => none

/-- Byte binding for an arbitrary finite extension chain ending in this
ICMPv6 message. `headers` retains the exact extension octets, including
headers recovered inside ESP; `extra` counts ESP wire expansion. The route
result is the last active Routing header's final destination. On reception
the IPv6 destination is already the final destination (RFC 8200 8.1).

No constructor skips an unknown Next Header, No Next Header, or a Fragment
header. In particular an atomic Fragment header cannot reach ND (RFC 6980
5). AH and ESP cannot bypass authentication, even when repeated or nested.
The IP layer must additionally apply its option actions and routing rules
before delivering the result; this relation binds serialization and the
checksum context, not those type-specific computations. -/
inductive ExtensionChain (layer : Ipv6Layer) (packet icmp : Bytes) (sending : Bool) :
    Bool → Nat → Bytes → Bytes → Nat → Option Ip6 → Prop where
  | upper (first : Bool) : ExtensionChain layer packet icmp sending first 58 icmp [] 0 none
  | options (first : Bool) (kind : Nat) (h rest headers : Bytes) (extra : Nat)
      (route : Option Ip6)
      (kindOk : kind = 0 ∨ kind = 60)
      (hopFirst : kind = 0 → first = true)
      (size : h.length = 8 * (byteAt h 1 + 1))
      (tail : ExtensionChain layer packet icmp sending false (byteAt h 0)
        rest headers extra route) :
      ExtensionChain layer packet icmp sending first kind (h ++ rest) (h ++ headers) extra route
  | routing (first : Bool) (h rest headers : Bytes) (extra : Nat)
      (route here : Option Ip6)
      (size : h.length = 8 * (byteAt h 1 + 1))
      (destination : if byteAt h 3 = 0 then here = none
        else byteAt h 2 ≠ 0 ∧
          ∃ final, layer.routingFinal h = some final ∧ here = some final)
      (tail : ExtensionChain layer packet icmp sending false (byteAt h 0)
        rest headers extra route) :
      ExtensionChain layer packet icmp sending first 43 (h ++ rest) (h ++ headers)
        extra (route.or here)
  | authentication (first : Bool) (h rest headers : Bytes) (extra : Nat)
      (route : Option Ip6)
      (size : h.length = 4 * (byteAt h 1 + 2))
      (minimum : h.length ≥ 12)
      (alignment : h.length % 8 = 0)
      (reserved : sending = true → be16At h 2 = 0)
      (authenticated : layer.openSecurity packet 51 (h ++ rest) = some (byteAt h 0, rest))
      (tail : ExtensionChain layer packet icmp sending false (byteAt h 0)
        rest headers extra route) :
      ExtensionChain layer packet icmp sending first 51 (h ++ rest) (h ++ headers) extra route
  | esp (first : Bool) (wire plain headers : Bytes) (next extra : Nat)
      (route : Option Ip6)
      (authenticated : layer.openSecurity packet 50 wire = some (next, plain))
      (nextByte : next < 256)
      (size : wire.length ≥ plain.length + 10)
      (tail : ExtensionChain layer packet icmp sending false next plain headers extra route) :
      ExtensionChain layer packet icmp sending first 50 wire headers
        (extra + (wire.length - plain.length)) route

/-- Exact IPv6 packet binding (RFC 8200 sections 3, 4 and 8.1). No bytes
are omitted or appended; the Payload Length counts the complete on-wire
chain, while ICMPv6's pseudo-header counts only `icmp`. Routing metadata
must equal the destination derived from the actual chain on send, and the
actual IPv6 destination at the recipient. Ethernet pad is outside `packet`.
`sending` also selects sender-only reserved-field rules. -/
def Ipv6PacketMatches (layer : Ipv6Layer) (sending : Bool)
    (ip : IpFields) (icmp packet : Bytes) : Prop :=
  ∃ h payload route, packet = h ++ payload ∧ h.length = 40
    ∧ byteAt h 0 / 16 = 6 ∧ be16At h 4 = payload.length
    ∧ byteAt h 7 = ip.hopLimit ∧ ip6At h 8 = ip.src ∧ ip6At h 24 = ip.dst
    ∧ ExtensionChain layer packet icmp sending true (byteAt h 6) payload
        ip.extensionHeaders ip.securityOverhead route
    ∧ payload.length = ip.extensionHeaders.length + ip.securityOverhead + icmp.length
    ∧ ip.checksumDestination = (if sending then route else none)

/-- Extension and security accounting is forced by the chain, rather than
an independent MTU assertion (RFC 8200 sections 3 and 8.1). -/
theorem ExtensionChain.length_eq (h : ExtensionChain layer packet icmp sending
    first next wire headers extra route) :
    wire.length = headers.length + extra + icmp.length := by
  induction h <;> simp_all [List.length_append] <;> omega

/-- RFC 6980 section 5 forbids even an atomic Fragment header. -/
theorem ExtensionChain.no_fragment :
    ¬ ExtensionChain layer packet icmp sending first 44 wire headers extra route := by
  intro h
  cases h; simp_all

/-- RFC 8200 section 4.7: No Next Header cannot carry ND. -/
example : ¬ ExtensionChain layer packet icmp sending first 59 wire headers extra route := by
  intro h
  cases h; simp_all

/-- RFC 8200 section 4.1: Hop-by-Hop cannot appear later in the chain. -/
example : ¬ ExtensionChain layer packet icmp sending false 0 wire headers extra route := by
  intro h
  cases h; simp_all

/-- RFC 4861 section 11.2: failed AH authentication cannot deliver ND. -/
example (failed : layer.openSecurity packet 51 wire = none) :
    ¬ ExtensionChain layer packet icmp sending first 51 wire headers extra route := by
  intro h
  cases h <;> simp_all

/-- RFC 4861 section 11.2: failed ESP authentication cannot deliver ND. -/
example (failed : layer.openSecurity packet 50 wire = none) :
    ¬ ExtensionChain layer packet icmp sending first 50 wire headers extra route := by
  intro h
  cases h <;> simp_all

/-- RFC 8200 section 4.1 permits repeated Destination Options headers. -/
example (layer : Ipv6Layer) (packet icmp : Bytes) (sending : Bool) :
    ExtensionChain layer packet icmp sending true 0
      ([60, 0, 0, 0, 0, 0, 0, 0] ++ [60, 0, 0, 0, 0, 0, 0, 0] ++
        [58, 0, 0, 0, 0, 0, 0, 0] ++ icmp)
      ([60, 0, 0, 0, 0, 0, 0, 0] ++ [60, 0, 0, 0, 0, 0, 0, 0] ++
        [58, 0, 0, 0, 0, 0, 0, 0]) 0 none := by
  have last := @ExtensionChain.options layer packet icmp sending false 60
    [58, 0, 0, 0, 0, 0, 0, 0] icmp [] 0 none (Or.inr rfl) (by decide) (by decide)
    (ExtensionChain.upper false)
  have middle := @ExtensionChain.options layer packet icmp sending false 60
    [60, 0, 0, 0, 0, 0, 0, 0] _ _ 0 none (Or.inr rfl) (by decide) (by decide) last
  simpa [List.append_assoc] using @ExtensionChain.options layer packet icmp sending true 0
    [60, 0, 0, 0, 0, 0, 0, 0] _ _ 0 none (Or.inl rfl) (by decide) (by decide) middle

/-- The checksum is valid when the one's complement sum over the
pseudo-header and the whole ICMPv6 message, checksum included, is all ones
(RFC 4443 section 2.3; the receiver check of RFC 1071). -/
def checksumValid (ip : IpFields) (icmp : Bytes) : Bool :=
  onesSum (pseudoHeader ip.src ip.pseudoDestination icmp.length ++ icmp) == 0xFFFF

/-- The checksum a sender puts in octets 2 and 3: the one's complement of
the one's complement sum with the checksum field zero (RFC 4443 section
2.3). -/
def checksumFor (ip : IpFields) (icmp : Bytes) : Nat :=
  let zeroed := icmp.take 2 ++ [0, 0] ++ icmp.drop 4
  0xFFFF - onesSum (pseudoHeader ip.src ip.pseudoDestination icmp.length ++ zeroed)

/-! ### Receive validity (sections 6.1, 7.1, 8.1) -/

/-- Reasons a received ND message is silently discarded. -/
inductive Error where
  /-- Hosts MUST silently discard any received Router Solicitation (6.1.1). -/
  | hostReceivedRs
  /-- IP Hop Limit is not 255. -/
  | hopLimit
  /-- ICMP checksum invalid. -/
  | checksum
  /-- ICMP Code is not 0. -/
  | code
  /-- ICMP length below the message's minimum. -/
  | tooShort
  /-- An option with length zero (4.6, and each validity list). -/
  | zeroLengthOption
  /-- The options do not fill the message exactly (4.6). -/
  | truncatedOption
  /-- NS or NA: the Target Address is multicast (7.1.1, 7.1.2). -/
  | targetMulticast
  /-- RS or NS from the unspecified address with a source link-layer
  address option (6.1.1, 7.1.1). -/
  | unspecifiedSourceWithSlla
  /-- NS from the unspecified address not sent to a solicited-node
  multicast address (7.1.1). -/
  | unspecifiedSourceNotSolicitedNode
  /-- NA to a multicast destination with the Solicited flag set (7.1.2). -/
  | solicitedToMulticast
  /-- RA or Redirect whose IP source is not link-local (6.1.2, 8.1). -/
  | sourceNotLinkLocal
  /-- Redirect whose IP source is not the current first-hop router for the
  ICMP Destination Address (8.1). -/
  | notFirstHop
  /-- Redirect whose ICMP Destination Address is multicast (8.1). -/
  | destinationMulticast
  /-- Redirect whose Target Address is neither link-local nor the ICMP
  Destination Address (8.1). -/
  | badRedirectTarget
  /-- NS whose Target Address is none of: a valid unicast or anycast address
  assigned to the receiving interface, an address the node proxies for, or
  a tentative address under Duplicate Address Detection (7.2.3: "A valid
  Neighbor Solicitation that does not meet any of the following
  requirements MUST be silently discarded"). -/
  | nsTargetNotOurs
deriving DecidableEq, Repr

/-- The node's role (6.1.1 treats hosts and routers differently). -/
inductive Role where
  | host
  | router
deriving DecidableEq, Repr

/-- The receiving node's view needed by the checks: its role, for a
host its current first-hop router for each destination (8.1), the
interface's addresses that 7.2.3 names, and the interface's MTU limit (RFC
2464 section 2). -/
structure Receiver where
  role : Role
  firstHop : Ip6 → Option Ip6
  /-- The "valid" unicast and anycast addresses assigned to the receiving
  interface (7.2.3, [ADDRCONF] RFC 4862 section 2). -/
  valid : Ip6 → Bool
  /-- The unicast and anycast addresses for which the node is offering proxy
  service (7.2.3, 7.2.8). -/
  proxied : Ip6 → Bool
  /-- The "tentative" addresses of the receiving interface on which
  Duplicate Address Detection is being performed (7.2.3). A Neighbor
  Solicitation for one of them "should be processed as described in
  [ADDRCONF]", which the ND engine's spec states. -/
  tentative : Ip6 → Bool
  /-- The manually configured MTU of the receiving Ethernet interface, if
  one is set (RFC 2464 section 2: an MTU option "larger than a manually
  configured value ... must be otherwise ignored"). -/
  configuredMtu : Option Nat

/-- Consistency of the receiver's actual interface view (RFC 4861 section
7.2.3; RFC 4291 sections 2.5.2 and 2.7; RFC 4862 section 2). Unspecified
and multicast addresses cannot be valid, tentative or proxied unicast or
anycast addresses. A tentative address is not yet valid. These constrain
the environment, not the contents of an incoming packet. -/
def Receiver.WellFormed (rx : Receiver) : Prop :=
  (∀ a, rx.valid a || rx.proxied a || rx.tentative a →
    isUnspecified a = false ∧ isMulticast a = false)
  ∧ (∀ a, rx.tentative a → rx.valid a = false)

/-- `cond` as a one-element list of the broken rule. -/
def brokenIf (cond : Bool) (e : Error) : List Error := if cond then [e] else []

/-- Does the option area contain an option of type `t`? -/
def hasOption (os : List RawOption) (t : Nat) : Bool := os.any (·.type == t)

/-- The validity checks of 6.1.1 (applied by routers), 6.1.2, 7.1.1, 7.1.2
and 8.1 (applied by hosts) to an ND message of kind `k`, without Redirect's
first-hop check, which needs the host's state. `broken` applies them only to
the receivers each section names. The message-specific checks need the
fixed part and are applied only when the
message is long enough to have one, and the option checks only when the
option area can be read. -/
def commonBroken (k : Kind) (ip : IpFields) (icmp : Bytes)
    (checkRedirect : Bool := true) : List Error :=
  let short := icmp.length < k.fixedLen
  let (raw, err) := scanOptions (icmp.drop k.fixedLen)
  let optErrs : List Error :=
    if short then [] else
    match err with
    | none => []
    | some .zeroLength => [.zeroLengthOption]
    | some .truncated => [.truncatedOption]
  -- A later malformed option does not erase an earlier complete option.
  let specific : List Error :=
    if short then [] else
    match bodyOf k icmp with
    | .rs =>
      brokenIf (isUnspecified ip.src && hasOption raw optSourceLinkAddr) .unspecifiedSourceWithSlla
    | .ra .. => brokenIf (!isLinkLocal ip.src) .sourceNotLinkLocal
    | .ns target =>
      brokenIf (isMulticast target) .targetMulticast
      ++ brokenIf (isUnspecified ip.src && !isSolicitedNode ip.dst)
           .unspecifiedSourceNotSolicitedNode
      ++ brokenIf (isUnspecified ip.src && hasOption raw optSourceLinkAddr)
           .unspecifiedSourceWithSlla
    | .na _ solicited _ target =>
      brokenIf (isMulticast target) .targetMulticast
      ++ brokenIf (isMulticast ip.dst && solicited) .solicitedToMulticast
    | .redirect target dest =>
      if !checkRedirect then [] else
      brokenIf (!isLinkLocal ip.src) .sourceNotLinkLocal
      ++ brokenIf (isMulticast dest) .destinationMulticast
      ++ brokenIf (!(isLinkLocal target || target == dest)) .badRedirectTarget
  brokenIf (ip.hopLimit != 255) .hopLimit
  ++ brokenIf (!checksumValid ip icmp) .checksum
  ++ brokenIf (byteAt icmp 1 != 0) .code
  ++ brokenIf short .tooShort
  ++ optErrs ++ specific

/-- Every applicable validation rule a received message of kind `k`
breaks. Hosts discard Router Solicitations (6.1.1). The Redirect address
checks of 8.1 apply to hosts; routers may inspect a Redirect but cannot
update routing tables (8.2). The general packet and option checks remain
(4.5, 4.6, 11.2; RFC 4443 section 2.3). -/
def broken (rx : Receiver) (k : Kind) (ip : IpFields) (icmp : Bytes) : List Error :=
  if rx.role = .host ∧ k = .routerSolicitation then [.hostReceivedRs] else
  if rx.role = .router ∧ k = .redirect then
    -- Section 8.1's full validity list is for hosts. Universal ND hop,
    -- checksum and zero-length-option checks still apply (11.2, 4.6;
    -- RFC 4443 section 2.3). Other bytes may be inspected privately.
    (commonBroken k ip icmp false).filter fun e =>
      e == .hopLimit || e == .checksum || e == .zeroLengthOption
  else
  commonBroken k ip icmp (rx.role == .host)
  ++ (if icmp.length < k.fixedLen then [] else
      match bodyOf k icmp with
      | .redirect _ dest =>
        brokenIf (rx.role == .host && rx.firstHop dest != some ip.src) .notFirstHop
      -- 7.2.3 applies to every node, host or router.
      | .ns target =>
        brokenIf (!(rx.valid target || rx.proxied target || rx.tentative target))
          .nsTargetNotOurs
      | _ => [])

/-- The decoded message, read from bytes that pass the length and option
checks. -/
def decodeFields (k : Kind) (icmp : Bytes) : Option Message :=
  if icmp.length < k.fixedLen then none else
  match parseOptions (icmp.drop k.fixedLen) with
  | .ok os => some { body := bodyOf k icmp, options := os.map interpret }
  | .error _ => none

/-- The ICMPv6 message `icmp`, carried with IP fields `ip`, is a valid ND
message `m` for receiver `rx`: its type is an ND type, it breaks no rule,
and `m` is its decoded value. -/
def Valid (rx : Receiver) (ip : IpFields) (icmp : Bytes) (m : Message) : Prop :=
  rx.WellFormed ∧ ∃ k, kindOf (byteAt icmp 0) = some k ∧ broken rx k ip icmp = []
    ∧ (k = .redirect → rx.role = .host)
    ∧ decodeFields k icmp = some m

/-- Receiver `rx` rejects `icmp` with `e`: `e` is one of the rules it
breaks. The checks are listed with no order, so any broken one may be
named. The message is silently discarded. -/
def Rejects (rx : Receiver) (ip : IpFields) (icmp : Bytes) (e : Error) : Prop :=
  rx.WellFormed ∧ ∃ k, kindOf (byteAt icmp 0) = some k ∧ e ∈ broken rx k ip icmp

/-- The kind of a body. -/
def Body.kind : Body → Kind
  | .rs => .routerSolicitation
  | .ra .. => .routerAdvertisement
  | .ns _ => .neighborSolicitation
  | .na .. => .neighborAdvertisement
  | .redirect .. => .redirect

/-- The type number of an option. -/
def Option'.type : Option' → Nat
  | .sourceLinkAddr _ => optSourceLinkAddr
  | .targetLinkAddr _ => optTargetLinkAddr
  | .prefixInfo _ => optPrefixInfo
  | .redirectedHeader _ => optRedirectedHeader
  | .mtu _ => optMtu
  | .unrecognized t _ => t
  | .malformed t _ => t

/-- Is an option malformed? -/
def Option'.isMalformed : Option' → Bool
  | .malformed .. => true
  | _ => false

/-- The options a valid message acts on: those its kind uses. Unrecognized
options and defined options not used by this kind are ignored (4.1 to 4.6,
6.1, 7.1, 8.1, 9). Each remaining option is processed independently and in
any order (9). -/
def usedOptions (m : Message) : List Option' :=
  m.options.filter fun o => m.body.kind.uses.contains o.type

/-- What a receiver does with a valid message. A used option that is
malformed (see `Option'.malformed`) has no defined meaning, and RFC 4861 does
not determine whether the message is then discarded or the option alone
is skipped; this relation leaves that local choice open. A used link-layer address option whose octets
are not an Ethernet address (RFC 2464 section 6) is the same case on
Ethernet. Otherwise the receiver acts on the fixed part and on the used
options, and "MUST NOT ignore valid options just because the ND message
contains unrecognized ones" (9). -/
inductive Outcome where
  | discard
  | accept (body : Body) (options : List Option')
  /-- Router-only handling, with no routing-table update (8.2). This is
  opaque: the host's Redirect address and format checks are not imposed.
  `Nd.ReceivesWithRoutes` in `LinkHostRules` states the state preservation. -/
  | routerRedirect
deriving DecidableEq, Repr

/-- Whether a used option is unusable on Ethernet. -/
def unusableOnEthernet : Option' → Bool
  | .malformed .. => true
  | .sourceLinkAddr a => (ethLinkAddr a).isNone
  | .targetLinkAddr a => (ethLinkAddr a).isNone
  | _ => false

/-- A prefix inside the link-local prefix FE80::/10 (RFC 4291 section
2.5.6): at least 10 bits long, with link-local leading bits. -/
def PrefixInfo.isLinkLocal (p : PrefixInfo) : Bool :=
  p.prefixLength ≥ 10 && Nd.isLinkLocal p.prefixAddr

/-- The minimum link MTU of IPv6, 1280 octets (RFC 8200 section 5), and the
largest MTU of IPv6 on Ethernet, 1500 octets (RFC 2464 section 2). -/
def minLinkMtu : Nat := 1280
def maxEthernetMtu : Nat := 1500

/-- Used options a receiver must not act on.
* "For each Prefix Information option with the on-link flag set, a host does
  the following: If the prefix is the link-local prefix, silently ignore the
  Prefix Information option" (6.3.4). For address autoconfiguration, of an
  option with the Autonomous flag set: "If the prefix is the link-local
  prefix, silently ignore the Prefix Information option" (RFC 4862 section
  5.5.3 b)). A link-local prefix option with either flag set is therefore
  ignored by a host; with both clear it conveys nothing to act on, and
  ignoring it is the SHOULD of 4.6.2 (`mayIgnore`).
* An MTU option is used by a host only "so long as the value is greater than
  or equal to the minimum link MTU [IPv6] and does not exceed the maximum
  LinkMTU value specified in the link-type-specific document" (6.3.4). On
  Ethernet that maximum is 1500: an MTU option "specifying an MTU larger
  than 1500, or larger than a manually configured value, ... must be
  otherwise ignored" (RFC 2464 section 2). The upper limit holds for any
  receiver of the Router Advertisement; the lower one is 6.3.4's, a host
  rule. -/
def mustIgnore (rx : Receiver) : Option' → Bool
  | .prefixInfo p => rx.role == .host && (p.onLink || p.autonomous) && p.isLinkLocal
  | .mtu v =>
    (rx.role == .host && decide (v < minLinkMtu))
    || decide (v > maxEthernetMtu)
    || (match rx.configuredMtu with | some c => decide (v > c) | none => false)
  | _ => false

/-- Used options a host may choose not to act on: "a host SHOULD ignore such
a prefix option" (4.6.2), whatever its flags. Ignoring is allowed, not
required, since it is a SHOULD. -/
def mayIgnore (rx : Receiver) : Option' → Bool
  | .prefixInfo p => rx.role == .host && p.isLinkLocal
  | _ => false

/-- The allowed outcomes for a received ND message on an Ethernet link. -/
def Receives (rx : Receiver) (ip : IpFields) (icmp : Bytes) (out : Outcome) : Prop :=
  rx.WellFormed ∧
  if rx.role = .router ∧ byteAt icmp 0 = Kind.redirect.type then
    out = .discard ∨ (broken rx .redirect ip icmp = [] ∧ out = .routerRedirect)
  else
  (¬ ∃ m, Valid rx ip icmp m) ∧ out = .discard
  ∨ ∃ m, Valid rx ip icmp m ∧
      let used := usedOptions m
      let bad := used.any unusableOnEthernet
      (∃ ign : Option' → Bool, (∀ o, ign o = true → mayIgnore rx o = true)
        ∧ out = .accept m.body
            (used.filter fun o => !unusableOnEthernet o && !mustIgnore rx o && !ign o))
      ∨ (bad ∧ out = .discard)

/-! ### Sending (sections 4.1 to 4.6, 6.2.1, 6.2.4, 9; RFC 2464 section 6) -/

/-- The interface's actual advertisement state (RFC 4861 sections 6.2.2
and 6.2.5). A former router may continue advertising after forwarding is
disabled, but only with Router Lifetime zero. The engine establishes this
state from interface configuration and the forwarding transition. -/
inductive AdvertisementState where
  | disabled
  | advertisingRouter
  | formerRouter
  /-- Final multicast advertisements when an interface ceases advertising
  (6.2.5), whether or not the node also ceases forwarding. -/
  | finalAdvertisements
deriving DecidableEq, Repr

/-- The sender's view needed by the sending rules. -/
structure Sender where
  role : Role
  /-- Addresses assigned to the sending interface. -/
  assigned : Ip6 → Prop
  /-- The sending interface's MAC address (RFC 2464 section 6: the address
  the interface currently responds to). -/
  mac : Eth.Mac
  /-- The link MTU (9: an ND packet including the IP header must not exceed
  it). At most 1500 on Ethernet (RFC 2464 section 2). -/
  linkMtu : Nat
  /-- MaxRtrAdvInterval in seconds (6.2.1), used by the Router Lifetime
  limit. `Encodes` requires the 6.2.1 range of 4 to 65535 (RFC 8319
  section 4) for any RA. -/
  maxRtrAdvInterval : Nat
  /-- MinRtrAdvInterval in seconds (6.2.1): "The minimum time allowed
  between sending unsolicited multicast Router Advertisements from the
  interface". `Encodes` requires its 6.2.1 range for any RA. -/
  minRtrAdvInterval : Nat
  /-- Addresses for which Duplicate Address Detection is in progress on the
  sending interface ([ADDRCONF], RFC 4862): the only case in which an NS may
  come from the unspecified address (4.3). -/
  dadInProgress : Ip6 → Prop
  /-- Addresses the node proxies for (7.2.8): addresses of other nodes for
  which it sends Neighbor Advertisements. -/
  proxied : Ip6 → Prop
  /-- Whether the interface is advertising, including the transition
  exceptions of 6.2.5. Advertisements are disabled by default (6.2.1). -/
  advertisements : AdvertisementState := .disabled

/-- An Ethernet IPv6 sender's configuration cannot evade the packet-size
or source-address rules: the MTU is between the IPv6 minimum and Ethernet
maximum (RFC 8200 section 5; RFC 2464 section 2), and assigned unicast or
anycast addresses exclude unspecified and multicast addresses (RFC 4291
sections 2.5.2, 2.6 and 2.7). The interface responds to an individual MAC
address (IEEE 802.3 clause 3.2.3; RFC 2464 section 6). -/
def Sender.WellFormed (s : Sender) : Prop :=
  minLinkMtu ≤ s.linkMtu ∧ s.linkMtu ≤ maxEthernetMtu
  ∧ Eth.isGroup s.mac = false
  ∧ (∀ a, s.assigned a ∨ s.proxied a ∨ s.dadInProgress a →
      isUnspecified a = false ∧ isMulticast a = false)
  ∧ (∀ a, s.dadInProgress a → ¬ s.assigned a)

/-- The better first hop a Redirect names (4.5, 8.2). -/
inductive RedirectHop where
  /-- "the destination is a neighbor" (4.5); "the target is a host" (8.2). -/
  | destination
  /-- "the target is a better first-hop router" (4.5), with that router's
  link-local address. -/
  | router (linkLocal : Ip6)
deriving DecidableEq, Repr

/-- The actual event supplied by the surrounding engine (RFC 4861
sections 6.2.6, 7.2.4 and 8.2). The caller must establish its occurrence
from reception or forwarding; it is not an existential encoder choice.
Packet checks below constrain its concrete bytes and reply fields. -/
inductive Cause where
  /-- RS, unsolicited RA, NS, and unsolicited NA. -/
  | none
  /-- An RA answering this received Router Solicitation (6.1.1, 6.2.6).
  The actual packet permits checking validity before answering it. -/
  | answersRs (ip : IpFields) (icmp : Bytes)
  /-- An NA answering this received Neighbor Solicitation (7.1.1, 7.2.4).
  Source, destination and target are read from the validated packet. -/
  | answers (ip : IpFields) (icmp : Bytes)
  /-- A Redirect triggered by the IPv6 packet `trigger`, naming the better
  first hop `hop`, with the target's link-layer address if the router knows
  it (8.2: "link-layer address of the target, if known"). -/
  | redirects (trigger : Bytes) (hop : RedirectHop) (targetMac : Option Eth.Mac)

/-- The framed option octets: type, Length, body. -/
def RawOption.bytes (o : RawOption) : Bytes := UInt8.ofNat o.type :: UInt8.ofNat o.len :: o.body

/-- The reserved octets of each message's fixed part are zero ("MUST be
initialized to zero by the sender"): RS octets 4-7 (4.1); RA the low 6 bits
of octet 5 (4.2); NS octets 4-7 (4.3); NA the low 5 bits of octet 4 and
octets 5-7 (4.4); Redirect octets 4-7 (4.5). -/
def fixedReservedZero (k : Kind) (b : Bytes) : Prop :=
  match k with
  | .routerSolicitation | .neighborSolicitation | .redirect =>
    ∀ i, 4 ≤ i → i < 8 → byteAt b i = 0
  | .routerAdvertisement => byteAt b 5 % 64 = 0
  | .neighborAdvertisement => byteAt b 4 % 32 = 0 ∧ ∀ i, 5 ≤ i → i < 8 → byteAt b i = 0

/-- The sender rules for one framed option, wherever it appears:
Prefix Information has Length 4, a Prefix Length of at most 128, zero
Reserved1 (low 6 bits of its octet 3) and Reserved2, prefix bits after the
prefix length zero, and a Preferred Lifetime not exceeding the Valid
Lifetime (4.6.2; 6.2.1 AdvPreferredLifetime); Redirected Header has zero
reserved octets (4.6.3); MTU has Length 1 and zero Reserved (4.6.4);
AdvLinkMTU zero suppresses the option specifically in an RA (6.2.3).
On Ethernet a link-layer address option has Length 1 and carries a
48-bit address (RFC
2464 section 6). Which address it carries depends on the message; see
`linkAddrOk`. -/
def optionSenderOk (o : RawOption) : Prop :=
  -- Type and Length are both eight-bit fields (RFC 4861 section 4.6).
  o.type < 256 ∧ o.len ≥ 1 ∧ o.len < 256 ∧ o.body.length = 8 * o.len - 2 ∧
  (o.type = optSourceLinkAddr ∨ o.type = optTargetLinkAddr → o.len = 1 ∧ o.body.length = 6)
  ∧ (o.type = optPrefixInfo →
      o.len = 4 ∧ byteAt o.body 0 ≤ 128 ∧ byteAt o.body 1 % 64 = 0
      ∧ (∀ i, 10 ≤ i → i < 14 → byteAt o.body i = 0)
      ∧ maskPrefix (ip6At o.body 14) (byteAt o.body 0) = ip6At o.body 14
      ∧ be32At o.body 6 ≤ be32At o.body 2)
  ∧ (o.type = optRedirectedHeader → ∀ i, i < 6 → byteAt o.body i = 0)
  ∧ (o.type = optMtu → o.len = 1 ∧ byteAt o.body 0 = 0 ∧ byteAt o.body 1 = 0)

/-- The address a link-layer address option carries. Source Link-Layer
Address "contains the link-layer address of the sender of the packet"
(4.6.1): the interface's MAC address (RFC 2464 section 6). Target
Link-Layer Address "contains the link-layer address of the target" (4.6.1):
in an NA that is "the sender of the advertisement" (4.4), and in a Redirect
it is the target's address (4.5 "The link-layer address for the target";
8.2 "link-layer address of the target, if known"), so it appears only when
the router knows it. 4.6.1 defines no target for RS, RA or NS, where the
option is ignored; there only its format is fixed. -/
def linkAddrOk (s : Sender) (cause : Cause) (k : Kind) (o : RawOption) : Prop :=
  (o.type = optSourceLinkAddr → o.body = s.mac.toList)
  ∧ (o.type = optTargetLinkAddr →
      match k with
      | .neighborAdvertisement => o.body = s.mac.toList
      | .redirect =>
        match cause with
        | .redirects _ _ (some m) => o.body = m.toList
        | _ => False
      | _ => True)

/-- RFC 4861 sections 4.6.3 and 8.2: an actual prefix of the triggering
packet, followed only by the padding needed for the option's eight-octet
length unit. Padding contents are unspecified. -/
def RedirectQuote (o : RawOption) (trigger : Bytes) (n : Nat) : Prop :=
  n ≤ trigger.length ∧ (o.body.drop 6).take n = trigger.take n
    ∧ o.len = (8 + n + 7) / 8

/-- The ICMPv6 bytes and IP fields `s` may send for a message whose fixed
part is `body` and whose options, in the chosen order, are `opts`.
For ESP, quote maximality additionally depends on re-encapsulation and is
enforced by `ProtectedRedirectMaximal` in `EncodesInEthernet`. -/
def Encodes (s : Sender) (cause : Cause) (body : Body) (opts : List RawOption)
    (ip : IpFields) (icmp : Bytes) : Prop :=
  let k := body.kind
  let has (t : Nat) := hasOption opts t
  -- The fixed part decodes to `body`, the options follow it, and the
  -- message carries type, code 0 and the correct checksum.
  s.WellFormed
  ∧ icmp.length ≥ k.fixedLen
  ∧ byteAt icmp 0 = k.type ∧ byteAt icmp 1 = 0
  ∧ bodyOf k icmp = body
  ∧ icmp.drop k.fixedLen = opts.flatMap RawOption.bytes
  ∧ fixedReservedZero k icmp
  ∧ be16At icmp 2 = checksumFor ip icmp
  ∧ (∀ o ∈ opts, optionSenderOk o ∧ linkAddrOk s cause k o)
  -- Hop Limit 255 (4.1 to 4.5 IP fields).
  ∧ ip.hopLimit = 255
  -- "When adding options to an ND packet, a node MUST NOT exceed the link
  -- MTU" (9), counting the IPv6 header and any extension headers.
  ∧ ip.packetSize icmp.length ≤ s.linkMtu
  ∧ match body with
    | .rs =>
      -- Source: "An IP address assigned to the sending interface, or the
      -- unspecified address if no address is assigned to the sending
      -- interface" (4.1).
      (s.assigned ip.src ∨ (isUnspecified ip.src ∧ ¬ ∃ a, s.assigned a))
      -- SLLA "MUST NOT be included if the Source Address is the
      -- unspecified address" (4.1).
      ∧ (isUnspecified ip.src → has optSourceLinkAddr = false)
      -- Destination: "A host sends Router Solicitations to the all-routers
      -- multicast address" (6.3.7), the "typically" of 4.1.
      ∧ ip.dst = allRouters
    | .ra _ _ _ lifetime reachable _ =>
      -- Only advertising interfaces send RAs (6.2.2). Hosts do not send
      -- them (6.2.4), except a former router whose forwarding was disabled
      -- may continue advertising with lifetime zero (6.2.5).
      (s.advertisements = .advertisingRouter ∧ s.role = .router
        ∨ s.advertisements = .formerRouter ∧ s.role = .host ∧ lifetime = 0
        ∨ s.advertisements = .finalAdvertisements ∧ lifetime = 0
          ∧ cause = .none ∧ ip.dst = allNodes)
      -- Source "MUST be the link-local address assigned to the interface"
      -- (4.2).
      ∧ isLinkLocal ip.src ∧ s.assigned ip.src
      -- MaxRtrAdvInterval "MUST be no less than 4 seconds and no greater
      -- than 1800 seconds" (6.2.1), with RFC 8319 section 4: "change 1800
      -- to 65535 seconds".
      ∧ 4 ≤ s.maxRtrAdvInterval ∧ s.maxRtrAdvInterval ≤ 65535
      -- MinRtrAdvInterval "MUST be no less than 3 seconds and no greater
      -- than .75 * MaxRtrAdvInterval" (6.2.1).
      ∧ 3 ≤ s.minRtrAdvInterval ∧ 4 * s.minRtrAdvInterval ≤ 3 * s.maxRtrAdvInterval
      -- AdvDefaultLifetime "MUST be either zero or between
      -- MaxRtrAdvInterval and 9000 seconds" (6.2.1), with RFC 8319
      -- section 4: "change 9000 to 65535 seconds".
      ∧ (lifetime = 0 ∨ (s.maxRtrAdvInterval ≤ lifetime ∧ lifetime ≤ 65535))
      -- AdvReachableTime "MUST be no greater than 3,600,000" (6.2.1).
      ∧ (∀ r, reachable = some r → r ≤ 3600000)
      -- AdvLinkMTU zero means no MTU option is sent (6.2.3). An unused
      -- MTU option in another message is only subject to its format.
      ∧ (∀ o ∈ opts, o.type = optMtu → be32At o.body 2 ≠ 0)
      -- Destination (4.2: "Typically the Source Address of an invoking
      -- Router Solicitation or the all-nodes multicast address").
      ∧ match cause with
        -- An answer to a solicitation: "A router MAY choose to unicast the
        -- response directly to the soliciting host's address (if the
        -- solicitation's source address is not the unspecified address),
        -- but the usual case is to multicast the response to the all-nodes
        -- group" (6.2.6).
        | .answersRs rsIp rs =>
          -- Hosts, including former routers, discard solicitations (6.1.1).
          s.role = .router
          ∧ byteAt rs 0 = Kind.routerSolicitation.type
          ∧ commonBroken .routerSolicitation rsIp rs = []
          ∧ (ip.dst = allNodes ∨ (isUnspecified rsIp.src = false ∧ ip.dst = rsIp.src))
        -- Unsolicited advertisements are multicast advertisements (6.2.4:
        -- "Whenever a multicast advertisement is sent from an interface,
        -- the timer is reset"; 6.2.5: "final multicast Router
        -- Advertisements"), sent to all-nodes (4.2).
        | .none => ip.dst = allNodes
        | _ => False
    | .ns target =>
      -- Source: an assigned address, or "(if Duplicate Address Detection is
      -- in progress [ADDRCONF]) the unspecified address" (4.3). A DAD
      -- solicitation's target is the address being checked (RFC 4862
      -- section 5.4.2).
      (s.assigned ip.src ∨ (isUnspecified ip.src ∧ s.dadInProgress target))
      -- Destination: the solicited-node address of the target, or the
      -- target (4.3).
      ∧ (ip.dst = solicitedNode target ∨ ip.dst = target)
      -- Target "MUST NOT be a multicast address" (4.3).
      ∧ isMulticast target = false
      -- From the unspecified address: no SLLA (4.3) and a solicited-node
      -- destination (7.1.1).
      ∧ (isUnspecified ip.src → has optSourceLinkAddr = false ∧ isSolicitedNode ip.dst)
      -- Otherwise, on a link layer with addresses, SLLA "MUST be included in
      -- multicast solicitations" (4.3).
      ∧ (isUnspecified ip.src = false → isMulticast ip.dst → has optSourceLinkAddr)
    | .na router solicited override target =>
      -- Source: an address assigned to the interface (4.4).
      s.assigned ip.src
      -- "if the node is a router, it MUST set the Router flag to one;
      -- otherwise, it MUST set the flag to zero" (7.2.4 for solicited, 7.2.6
      -- for unsolicited advertisements).
      ∧ (router = true ↔ s.role = .router)
      -- Target "MUST NOT be a multicast address" (4.4).
      ∧ isMulticast target = false
      -- S "MUST NOT be set in multicast advertisements or in unsolicited
      -- unicast advertisements" (4.4).
      ∧ (isMulticast ip.dst → solicited = false)
      ∧ match cause with
        | .answers nsIp ns =>
          let nsSrc := nsIp.src
          let nsDst := nsIp.dst
          let nsTarget := ip6At ns 8
          byteAt ns 0 = Kind.neighborSolicitation.type
          ∧ commonBroken .neighborSolicitation nsIp ns = []
          -- Destination: the solicitation's source, or all-nodes if that
          -- was unspecified; Target: the solicitation's target (4.4).
          ∧ ip.dst = (if isUnspecified nsSrc then allNodes else nsSrc)
          -- "If the source of the solicitation is the unspecified address,
          -- the node MUST set the Solicited flag to zero ... Otherwise, the
          -- node MUST set the Solicited flag to one" (7.2.4).
          ∧ solicited = !isUnspecified nsSrc
          ∧ target = nsTarget
          -- "A node sends a Neighbor Advertisement in response to a valid
          -- Neighbor Solicitation targeting one of the node's assigned
          -- addresses" (7.2.4), or an address it proxies for (7.2.8). By
          -- 7.2.3 the target is a valid address of the interface, unicast
          -- or anycast, or a proxied one; a solicitation for a tentative
          -- address goes to Duplicate Address Detection ([ADDRCONF]) and is
          -- not answered with an NA.
          ∧ (s.assigned nsTarget ∨ s.proxied nsTarget)
          ∧ ¬ s.dadInProgress nsTarget
          -- TLLA "MUST be included on link layers that have addresses when
          -- responding to multicast solicitations" (4.4).
          ∧ (isMulticast nsDst → has optTargetLinkAddr)
          -- "All solicited proxy Neighbor Advertisement messages MUST have
          -- the Override flag set to zero" (7.2.8).
          ∧ (s.proxied target → override = false)
        | .none =>
          -- Unsolicited: S "MUST be set to zero" (7.2.6). "The Target
          -- Address field in the unsolicited advertisement is set to an IP
          -- address of the interface, and the Target Link-Layer Address
          -- option is filled with the new link-layer address" (7.2.6; the
          -- address itself is fixed by `linkAddrOk`). A proxy sends them for
          -- the addresses it proxies, and an anycast member for its anycast
          -- address, which is assigned to the interface (7.2.6, 7.2.7).
          solicited = false
          ∧ (s.assigned target ∨ s.proxied target)
          ∧ has optTargetLinkAddr
        | _ => False
    | .redirect target dest =>
      -- "A host MUST NOT send Redirect messages" (8.3).
      s.role = .router
      -- Source "MUST be the link-local address assigned to the interface"
      -- (4.5).
      ∧ isLinkLocal ip.src ∧ s.assigned ip.src
      -- Destination not multicast (8.1, 8.2).
      ∧ isMulticast dest = false
      -- The whole redirect packet does not exceed the minimum IPv6 MTU,
      -- 1280 octets (4.5, 4.6.3, 9; RFC 8200 section 5).
      ∧ ip.packetSize icmp.length ≤ minLinkMtu
      ∧ match cause with
        | .redirects trigger hop _ =>
          -- The invoking packet has a complete IPv6 base header, version
          -- six, and its declared payload (RFC 8200 section 3). A router
          -- cannot forward a packet with an unspecified or multicast
          -- source (RFC 4291 sections 2.5.2 and 2.7).
          trigger.length ≥ 40 ∧ byteAt trigger 0 / 16 = 6
          ∧ trigger.length = 40 + be16At trigger 4
          ∧ isUnspecified (ip6At trigger 8) = false
          ∧ isMulticast (ip6At trigger 8) = false
          -- Destination: the source of the triggering packet (4.5).
          ∧ ip.dst = ip6At trigger 8
          -- Target: "When the target is the actual endpoint of
          -- communication, i.e., the destination is a neighbor, the Target
          -- Address field MUST contain the same value as the ICMP
          -- Destination Address field. Otherwise, the target is a better
          -- first-hop router and the Target Address MUST be the router's
          -- link-local address" (4.5); "If the target is a router, that
          -- router's link-local address MUST be used. If the target is a
          -- host, the target address field MUST be set to the same value as
          -- the Destination Address field" (8.2).
          ∧ (match hop with
             | .destination => target = dest
             | .router ll => target = ll ∧ isLinkLocal ll)
          -- "In the Destination Address field: the destination address of
          -- the invoking IP packet" (8.2). With `isMulticast dest = false`
          -- above, this states 8.2's condition that the invoking packet's
          -- destination "is not a multicast address".
          ∧ dest = ip6At trigger 24
          -- The transmitted redirect contains a Redirected Header (8.2:
          -- "In the options: ... Redirected Header"), carrying "as much of
          -- the forwarded packet as can fit without the redirect packet
          -- exceeding the minimum MTU" (8.2; 4.5, 4.6.3): a prefix of it,
          -- cut only where one more octet would push the padded option over
          -- the limit.
          -- Repeated options are permitted (9).
          ∧ has optRedirectedHeader
          ∧ ∀ o ∈ opts, o.type = optRedirectedHeader →
              ∃ n, RedirectQuote o trigger n
                ∧ (ip.securityOverhead = 0 → n < trigger.length →
                    ip.packetSize icmp.length - 8 * o.len
                      + 8 * ((8 + n + 1 + 7) / 8) > minLinkMtu)
        -- A Redirect is sent only for a packet the router forwards (8.2).
        | _ => False

/-- A router SHOULD NOT send a prefix option for the
link-local prefix (4.6.2). -/
def NoLinkLocalPrefix (o : RawOption) : Prop :=
  o.type = optPrefixInfo → ¬ (byteAt o.body 0 ≥ 10 ∧ isLinkLocal (ip6At o.body 14))

/-- RFC 4861's SHOULDs on these fields, stated so that a stack can be held
to them separately. They are not part of `Encodes`. -/
def Recommended (cause : Cause) (anycastOrProxy : Bool) (body : Body)
    (opts : List RawOption) (ip : IpFields) : Prop :=
  let has (t : Nat) := hasOption opts t
  match body with
  -- SLLA SHOULD be included when the source is specified (4.1).
  | .rs => isUnspecified ip.src = false → has optSourceLinkAddr
  -- Prefix options SHOULD NOT advertise the link-local prefix (4.6.2).
  | .ra .. => ∀ o ∈ opts, NoLinkLocalPrefix o
  -- SLLA SHOULD be included in unicast solicitations (4.3).
  | .ns _ => isUnspecified ip.src = false → has optSourceLinkAddr
  | .na _ _ override _ =>
    match cause with
    | .answers _ _ =>
      -- "If the Target Address is either an anycast address or a unicast
      -- address for which the node is providing proxy service, or the
      -- Target Link-Layer Address option is not included, the Override
      -- flag SHOULD be set to zero. Otherwise, the Override flag SHOULD be
      -- set to one" (7.2.4).
      override = (!anycastOrProxy && has optTargetLinkAddr)
      -- TLLA: "When responding to a unicast Neighbor Solicitation this
      -- option SHOULD be included" (4.4); for a multicast solicitation it
      -- is a MUST, in `Encodes`. 7.2.4's "MAY be omitted" for unicast
      -- solicitations is the freedom a SHOULD leaves.
      ∧ has optTargetLinkAddr
    -- Unsolicited: 4.4 says O "SHOULD be set ... in unsolicited
    -- advertisements", but 7.2.6 says "The Override flag MAY be set to
    -- either zero or one", and 7.2.8 lets a proxy send them with O set to
    -- one. The sections conflict, so both values are allowed.
    | _ => override = true ∨ override = false
  -- TLLA SHOULD be included if known (4.5).
  | .redirect .. =>
    match cause with
    | .redirects _ _ (some _) => has optTargetLinkAddr
    | _ => True

/-! ### On Ethernet (RFC 2464 sections 3 and 7) -/

/-- The Ethernet address an IPv6 multicast destination maps to: 33-33
followed by the last four octets of the address (RFC 2464 section 7). -/
def multicastMac (dst : Ip6) : Eth.Mac :=
  Vector.ofFn fun j => if j.val < 2 then 0x33 else dst[j.val + 10]'(by have := j.isLt; omega)

/-- An IPv6 packet (ND included) is sent in a frame of type 0x86DD (RFC 2464
section 3); to a multicast destination, the frame goes to the mapped
address (section 7). -/
def EthFrameOk (dst : Ip6) (r : Eth.Request) : Prop :=
  (∃ d, r.body = .typed Eth.etherTypeIPv6 d)
  ∧ (isMulticast dst → r.dst = multicastMac dst)

/-- RFC 2464 sections 2, 3 and 7: an IPv6 packet to `dst` in an Ethernet
frame, on an interface whose link MTU is `linkMtu`. "The default MTU size
for IPv6 packets on an Ethernet is 1500 octets. This size may be reduced by
a Router Advertisement containing an MTU option which specifies a smaller
MTU, or by manual configuration of each node." The link MTU is therefore at
most 1500, and no packet longer than it is sent (RFC 8200 section 5). "The
data field contains the IPv6 header followed immediately by the payload,
and possibly padding octets to meet the minimum frame size." -/
def Ipv6Encodes (linkMtu : Nat) (dst : Ip6) (packet : Bytes) (r : Eth.Request)
    (wire : Bytes) : Prop :=
  linkMtu ≤ maxEthernetMtu ∧ packet.length ≤ linkMtu
  ∧ r.body = .typed Eth.etherTypeIPv6 packet ∧ EthFrameOk dst r ∧ Eth.Encodes r wire

/-- RFC 2464 section 4: the Interface Identifier of an Ethernet interface,
from its built-in 48-bit address. "The OUI of the Ethernet address (the
first three octets) becomes the company_id of the EUI-64 (the first three
octets). The fourth and fifth octets of the EUI are set to the fixed value
FFFE hexadecimal. The last three octets of the Ethernet address become the
last three octets of the EUI-64. The Interface Identifier is then formed
from the EUI-64 by complementing the 'Universal/Local' (U/L) bit, which is
the next-to-lowest order bit of the first octet of the EUI-64." -/
def interfaceIdentifier (mac : Eth.Mac) : Vector UInt8 8 :=
  #v[mac[0] ^^^ 2, mac[1], mac[2], 0xFF, 0xFE, mac[3], mac[4], mac[5]]

/-- RFC 2464 section 4's example: built-in address 34-56-78-9A-BC-DE gives
36-56-78-FF-FE-9A-BC-DE. -/
example : interfaceIdentifier #v[0x34, 0x56, 0x78, 0x9A, 0xBC, 0xDE] =
    #v[0x36, 0x56, 0x78, 0xFF, 0xFE, 0x9A, 0xBC, 0xDE] := by decide

/-- RFC 2464 section 5: "The IPv6 link-local address for an Ethernet
interface is formed by appending the Interface Identifier, as defined
above, to the prefix FE80::/64." -/
def linkLocalOf (identifier : Vector UInt8 8) : Ip6 :=
  Vector.ofFn fun j =>
    if h : j.val < 8 then (if j.val = 0 then 0xFE else if j.val = 1 then 0x80 else 0)
    else identifier[j.val - 8]'(by have := j.isLt; omega)

example : linkLocalOf (interfaceIdentifier #v[0x34, 0x56, 0x78, 0x9A, 0xBC, 0xDE]) =
    #v[0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0x36, 0x56, 0x78, 0xFF, 0xFE, 0x9A, 0xBC, 0xDE] := by decide

/-- Two payloads use the same encapsulation choices while carrying different
ICMP bytes. Ordinary extension bytes stay fixed. AH retains its fixed
fields and header size but regenerates its integrity data. ESP retains
SPI and sequence number but regenerates encryption, padding and integrity
data through the actual security provider. This is a counterfactual size
comparison for one send event, not a second transmission of its sequence
number (RFC 4302 section 2; RFC 4303 section 2). -/
inductive SameEncapsulation (layer : Ipv6Layer) (packet candidate : Bytes) :
    Nat → Bytes → Bytes → Prop where
  | upper (a b : Bytes) : SameEncapsulation layer packet candidate 58 a b
  | extension (kind : Nat) (h a b : Bytes)
      (kindOk : kind = 0 ∨ kind = 43 ∨ kind = 60)
      (size : h.length = 8 * (byteAt h 1 + 1))
      (tail : SameEncapsulation layer packet candidate (byteAt h 0) a b) :
      SameEncapsulation layer packet candidate kind (h ++ a) (h ++ b)
  | authentication (h h' a b : Bytes)
      (fixed : h.take 12 = h'.take 12) (size : h.length = h'.length)
      (headerSize : h.length = 4 * (byteAt h 1 + 2))
      (minimum : h.length ≥ 12)
      (tail : SameEncapsulation layer packet candidate (byteAt h 0) a b) :
      SameEncapsulation layer packet candidate 51 (h ++ a) (h' ++ b)
  | esp (a b plain plain' : Bytes) (next : Nat)
      (fixed : a.take 8 = b.take 8)
      (opened : layer.openSecurity packet 50 a = some (next, plain))
      (opened' : layer.openSecurity candidate 50 b = some (next, plain'))
      (tail : SameEncapsulation layer packet candidate next plain plain') :
      SameEncapsulation layer packet candidate 50 a b

/-- The IPv6 base header stays fixed except for its Payload Length when
growing the quoted packet (RFC 8200 section 3). -/
def SameEnvelope (layer : Ipv6Layer) (packet candidate : Bytes) : Prop :=
  ∃ h h' a b, h.length = 40 ∧ h'.length = 40
    ∧ packet = h ++ a ∧ candidate = h' ++ b
    ∧ h.take 4 = h'.take 4 ∧ h.drop 6 = h'.drop 6
    ∧ SameEncapsulation layer packet candidate (byteAt h 6) a b

/-- RFC 4861 sections 4.6.3 and 8.2 require as much of the forwarded packet
as fits within 1280 octets. With ESP the padding can shrink or grow when
the quote grows, so adding a constant overhead to a candidate length is
incorrect. Each Redirected Header occurrence must be maximal among valid
re-encodings with the same other options and encapsulation choices.
`Encodes` bounds each candidate's actual packet size; `Ipv6PacketMatches`
binds that size to the actual authenticated wire representation. -/
def ProtectedRedirectMaximal (layer : Ipv6Layer) (s : Sender) (cause : Cause)
    (body : Body) (opts : List RawOption) (packet : Bytes) : Prop :=
  match body, cause with
  | .redirect .., .redirects trigger _ _ =>
    ∀ before o after, opts = before ++ o :: after → o.type = optRedirectedHeader →
      ∃ n, RedirectQuote o trigger n ∧
        ¬ ∃ o' ip' icmp' candidate n', n < n' ∧ RedirectQuote o' trigger n'
          ∧ o'.type = optRedirectedHeader
          ∧ Encodes s cause body (before ++ o' :: after) ip' icmp'
          ∧ Ipv6PacketMatches layer true ip' icmp' candidate
          ∧ SameEnvelope layer packet candidate
  | _, _ => True

/-- Closed Ethernet composition with any permitted IPv6 extension chain
(RFC 4861 sections 4 and 9; RFC 2464 sections 3 and 7; RFC 8200 sections
3, 4 and 8.1). The actual sender MAC, IPv6 fields, extension and security
octets, final destination and ICMP bytes are bound to the Ethernet payload.
Traffic Class and Flow Label remain the IPv6 layer's choices. -/
def EncodesInEthernet (s : Sender) (cause : Cause) (body : Body)
    (opts : List RawOption) (ip : IpFields) (icmp : Bytes)
    (r : Eth.Request) (wire : Bytes) (layer : Ipv6Layer := {}) : Prop :=
  Encodes s cause body opts ip icmp
  ∧ r.src = s.mac ∧ EthFrameOk ip.dst r ∧ Eth.Encodes r wire
  ∧ ∃ packet, r.body = .typed Eth.etherTypeIPv6 packet
      ∧ Ipv6PacketMatches layer true ip icmp packet
      ∧ (ip.securityOverhead = 0 ∨ ProtectedRedirectMaximal layer s cause body opts packet)

/-- Receive composition at the IPv6 delivery boundary. The IP layer first
applies its option actions and routing rules; `wire` is the actual Ethernet
frame and its payload length separates IPv6 from Ethernet padding (RFC
2464 section 3). Fragment headers, a broken chain, and failed AH/ESP
authentication have no `Ipv6PacketMatches` witness and are silently
discarded (RFC 6980 section 5; RFC 4861 section 11.2). Otherwise every ND
validation rule still applies to the exact recovered message. -/
def ReceivesInEthernet (rx : Receiver) (wire : Bytes) (out : Outcome)
    (layer : Ipv6Layer := {}) : Prop :=
  ∃ f data, Eth.Receives wire (.ok f) ∧ f.payload = .typed Eth.etherTypeIPv6 data
    ∧ let packet := data.take (40 + be16At data 4)
      let binding := fun ip icmp => Ipv6PacketMatches layer false ip icmp packet
      ((∃ ip icmp, binding ip icmp ∧ Receives rx ip icmp out)
        ∨ ((¬ ∃ ip icmp, binding ip icmp) ∧ out = .discard))

end Nd

/-! ## Standard examples and rejected inputs

RFC 826's An Example uses symbolic X and Y. These locally administered MACs
and documentation IPv4 addresses instantiate those symbols; the request's
target hardware bytes are one permitted choice. ND has no hexadecimal packet
test vectors in RFC 4861: the checks below instantiate its message formats
and validity lists. Existing checks above cover C-tag padding and security
encapsulation rejection as well.
-/

namespace Examples

def xMac : Eth.Mac := #v[2, 0, 0, 0, 0, 1]
def yMac : Eth.Mac := #v[2, 0, 0, 0, 0, 2]
def xIp : Bytes := [192, 0, 2, 1]
def yIp : Bytes := [192, 0, 2, 2]
def arpRequest : Arp.Packet :=
  ⟨1, 0x0800, 1, xMac.toList, xIp, List.replicate 6 0, yIp⟩
def arpReply : Arp.Packet :=
  ⟨1, 0x0800, 2, yMac.toList, yIp, xMac.toList, xIp⟩
def requestWire : Bytes :=
  [0, 1, 8, 0, 6, 4, 0, 1, 2, 0, 0, 0, 0, 1, 192, 0, 2, 1,
   0, 0, 0, 0, 0, 0, 192, 0, 2, 2]
def replyWire : Bytes :=
  [0, 1, 8, 0, 6, 4, 0, 2, 2, 0, 0, 0, 0, 2, 192, 0, 2, 2,
   2, 0, 0, 0, 0, 1, 192, 0, 2, 1]

example : Arp.Encodes arpRequest requestWire :=
  ⟨by unfold Arp.WellFormed; decide, by decide⟩
example : Arp.decode requestWire = .ok arpRequest := by rfl
example : Arp.decode (requestWire ++ List.replicate 18 0) = .ok arpRequest := by rfl
example : Arp.Encodes arpReply replyWire :=
  ⟨by unfold Arp.WellFormed; decide, by decide⟩
example : Arp.decode replyWire = .ok arpReply := by rfl

example : Arp.decode (requestWire.take 27) = .error .truncated := by rfl

/-- RFC 826 broadcasts ARP requests; RFC 894/2464 preserve the type field. -/
example : Eth.header ⟨Eth.broadcast, xMac, none, .typed Eth.etherTypeArp requestWire⟩ =
    [255, 255, 255, 255, 255, 255, 2, 0, 0, 0, 0, 1, 8, 6] := by decide
example : Eth.decode (List.replicate 59 0) = .error .tooShort := by rfl
set_option maxRecDepth 2048 in
example : Eth.decode (xMac.toList ++ yMac.toList ++ [5, 221] ++ List.replicate 46 0) =
    .error .undefinedLengthType := by rfl
example : Eth.decode (xMac.toList ++ yMac.toList ++ [0x81, 0, 0x0F, 0xFF, 8, 0]
    ++ List.replicate 42 0) = .error .reservedVid := by rfl

/-- RFC 2464 sections 6 and 7, and RFC 4861 sections 4.1 and 6.1.1. -/
def rsIp : Nd.IpFields := ⟨Vector.replicate 16 0, Nd.allRouters, 255, [], 0, none⟩
def router : Nd.Receiver := ⟨.router, fun _ => none, fun _ => false,
  fun _ => false, fun _ => false, none⟩
def host : Nd.Receiver := { router with role := .host }
def rsWire : Bytes := [133, 0, 0x7B, 0xB8, 0, 0, 0, 0]

example : Nd.multicastMac Nd.allRouters = #v[0x33, 0x33, 0, 0, 0, 2] := by decide
example : Nd.parseOptions [1, 1, 2, 0, 0, 0, 0, 1] =
    .ok [⟨1, 1, xMac.toList⟩] := by
  simp [Nd.parseOptions, Nd.scanOptions, Nd.scanOptionsAux, xMac]
example : Nd.interpret ⟨1, 1, xMac.toList⟩ = .sourceLinkAddr xMac.toList := by decide
example : Nd.checksumFor rsIp rsWire = 0x7BB8 ∧
    Nd.checksumValid rsIp rsWire = true := by decide +kernel
example : Nd.commonBroken .routerSolicitation rsIp rsWire = [] := by decide +kernel
example : Nd.Valid router rsIp rsWire ⟨.rs, []⟩ := by
  refine ⟨?_, .routerSolicitation, rfl, ?_, ?_, ?_⟩
  · simp [Nd.Receiver.WellFormed, router]
  · decide +kernel
  · simp
  · simp [Nd.decodeFields, Nd.Kind.fixedLen, rsWire, Nd.parseOptions,
      Nd.scanOptions, Nd.scanOptionsAux, Nd.bodyOf]
example : Nd.broken host .routerSolicitation rsIp rsWire = [.hostReceivedRs] := by decide
example : Nd.Error.hopLimit ∈
    Nd.commonBroken .routerSolicitation { rsIp with hopLimit := 254 } rsWire := by decide
example : Nd.Error.checksum ∈
    Nd.commonBroken .routerSolicitation rsIp [133, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
example : Nd.Error.code ∈
    Nd.commonBroken .routerSolicitation rsIp [133, 1, 0, 0, 0, 0, 0, 0] := by decide +kernel
example : Nd.parseOptions [1, 0] = .error .zeroLength := by
  simp [Nd.parseOptions, Nd.scanOptions, Nd.scanOptionsAux]
example : Nd.parseOptions [1, 1, 2] = .error .truncated := by
  simp [Nd.parseOptions, Nd.scanOptions, Nd.scanOptionsAux]
example : Nd.Error.unspecifiedSourceWithSlla ∈
    Nd.commonBroken .routerSolicitation rsIp
      (rsWire ++ [1, 1, 2, 0, 0, 0, 0, 1]) := by decide +kernel

/-- RFC 4861 section 9 retains known options alongside unknown and repeated ones. -/
example : Nd.usedOptions ⟨.ra none false false 0 none none,
    [.mtu 1500, .unrecognized 250 [0, 0, 0, 0, 0, 0],
     .sourceLinkAddr xMac.toList, .mtu 1280, .targetLinkAddr yMac.toList]⟩ =
    [.mtu 1500, .sourceLinkAddr xMac.toList, .mtu 1280] := by decide
/-- RFC 4861 section 6.3.4 and RFC 4862 section 5.5.3 b): a host ignores a
link-local prefix option with the on-link flag, the Autonomous flag or
both; a router's processing is not a host's. -/
example : ∀ onLink autonomous : Bool,
    let p : Nd.PrefixInfo := ⟨64, onLink, autonomous, .infinity, .infinity,
      #v[0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    Nd.mustIgnore host (.prefixInfo p) = (onLink || autonomous) ∧
    Nd.mayIgnore host (.prefixInfo p) = true ∧
    Nd.mustIgnore router (.prefixInfo p) = false := by decide

example : Nd.mustIgnore host (.mtu 1501) = true ∧
    Nd.mustIgnore { host with configuredMtu := some 1400 } (.mtu 1401) = true ∧
    Nd.mustIgnore host (.mtu 1280) = false := by decide

/-- RFC 4861 sections 6.1.2, 7.1.1, 7.1.2 and 8.1 supply the
message-specific rejection cases in addition to the common checks. -/
def multicastTargetNs : Bytes := [135, 0, 0, 0, 0, 0, 0, 0] ++ Nd.allNodes.toList
def solicitedMulticastNa : Bytes :=
  [136, 0, 0, 0, 0x40, 0, 0, 0] ++ (Vector.replicate 16 0).toList
def redirectWire : Bytes := [137, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 32 0

example : Nd.Rejects host rsIp multicastTargetNs .targetMulticast := by
  refine ⟨?_, .neighborSolicitation, rfl, ?_⟩
  · simp [Nd.Receiver.WellFormed, host, router]
  · decide +kernel
example : Nd.Error.sourceNotLinkLocal ∈ Nd.commonBroken .routerAdvertisement rsIp
    ([134, 0, 0, 0] ++ List.replicate 12 0) := by decide +kernel
example : Nd.Error.solicitedToMulticast ∈
    Nd.commonBroken .neighborAdvertisement rsIp solicitedMulticastNa := by decide +kernel
example : Nd.Error.notFirstHop ∈ Nd.broken host .redirect rsIp redirectWire := by decide +kernel
example : Nd.Error.tooShort ∈
    Nd.commonBroken .neighborAdvertisement rsIp [136, 0, 0, 0] := by decide +kernel


/-- A host with no assigned address, sending from the unspecified address
(RFC 4861 section 4.1). -/
def soliciting : Nd.Sender where
  role := .host
  assigned := fun _ => False
  mac := xMac
  linkMtu := 1500
  maxRtrAdvInterval := 600
  minRtrAdvInterval := 198
  dadInProgress := fun _ => False
  proxied := fun _ => False

theorem soliciting_wellFormed : soliciting.WellFormed :=
  ⟨by decide, by decide, by decide, fun _ h => by simp [soliciting] at h,
    fun _ h => by simp [soliciting] at h⟩

/-- RFC 4861 sections 4.1 and 6.3.7: the solicitation to all-routers is one
the host may send. -/
example : Nd.Encodes soliciting .none .rs [] rsIp rsWire := by
  refine ⟨soliciting_wellFormed, by decide, by decide, by decide, by decide, by decide, ?_,
    by decide +kernel, by simp, rfl, by decide, ?_⟩
  · intro i h4 h8
    obtain rfl | rfl | rfl | rfl : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals rfl
  · exact ⟨Or.inr ⟨by decide, by simp [soliciting]⟩, fun _ => rfl, rfl⟩

/-- RFC 4861 section 6.3.7: "A host sends Router Solicitations to the
all-routers multicast address." No sender may address one to all-nodes,
whatever its octets. -/
theorem rs_not_allNodes (s : Nd.Sender) (cause : Nd.Cause) (opts : List Nd.RawOption)
    (ip : Nd.IpFields) (icmp : Bytes) (dst : ip.dst = Nd.allNodes) :
    ¬ Nd.Encodes s cause .rs opts ip icmp := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, dest⟩ := h
  rw [dst] at dest
  exact absurd dest (by decide)

/-- A router's link-local address. -/
def routerLl : Nd.Ip6 := #v[0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
/-- A router advertising from `routerLl`, with MaxRtrAdvInterval `interval`. -/
def advertiser (interval : Nat) : Nd.Sender where
  role := .router
  assigned := fun a => a = routerLl
  mac := yMac
  linkMtu := 1500
  maxRtrAdvInterval := interval
  minRtrAdvInterval := 3
  dadInProgress := fun _ => False
  proxied := fun _ => False
  advertisements := .advertisingRouter

theorem advertiser_wellFormed (interval : Nat) : (advertiser interval).WellFormed := by
  refine ⟨by simp [advertiser, Nd.minLinkMtu], by simp [advertiser, Nd.maxEthernetMtu],
    by show Eth.isGroup yMac = false; decide, fun a h => ?_, fun _ h => by simp [advertiser] at h⟩
  simp only [advertiser, or_false] at h
  subst h
  decide

def raIp : Nd.IpFields := ⟨routerLl, Nd.allNodes, 255, [], 0, none⟩
/-- Router Lifetime 12000 seconds (0x2EE0), checksum 0x0D4F. -/
def raLong : Bytes := [134, 0, 0x0D, 0x4F, 64, 0, 0x2E, 0xE0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- Router Lifetime 65535 seconds, checksum 0x3C2F. -/
def raLongest : Bytes := [134, 0, 0x3C, 0x2F, 64, 0, 0xFF, 0xFF, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 8192 in
/-- RFC 8319 section 4: a 4000-second MaxRtrAdvInterval with a 12000-second
Router Lifetime, both above RFC 4861's old ceilings, is a valid
advertisement. -/
example : Nd.Encodes (advertiser 4000) .none (.ra (some 64) false false 12000 none none) []
    raIp raLong := by
  refine ⟨advertiser_wellFormed _, by decide, by decide, by decide, by decide, by decide,
    by simp only [Nd.fixedReservedZero, Nd.Body.kind]; decide, by decide +kernel, by simp, rfl,
    by decide, ?_⟩
  exact ⟨Or.inl ⟨rfl, rfl⟩, by decide, rfl, by decide, by decide, by decide, by decide,
    Or.inr ⟨by decide, by decide⟩, by simp, by simp, rfl⟩

set_option maxRecDepth 8192 in
/-- RFC 8319 section 4: 65535 seconds is allowed for both. -/
example : Nd.Encodes (advertiser 65535) .none (.ra (some 64) false false 65535 none none) []
    raIp raLongest := by
  refine ⟨advertiser_wellFormed _, by decide, by decide, by decide, by decide, by decide,
    by simp only [Nd.fixedReservedZero, Nd.Body.kind]; decide, by decide +kernel, by simp, rfl,
    by decide, ?_⟩
  exact ⟨Or.inl ⟨rfl, rfl⟩, by decide, rfl, by decide, by decide, by decide, by decide,
    Or.inr ⟨by decide, by decide⟩, by simp, by simp, rfl⟩

/-- RFC 8319 section 4: no advertisement has a MaxRtrAdvInterval or a
nonzero Router Lifetime above 65535 seconds. -/
theorem ra_ceilings {s : Nd.Sender} {cause : Nd.Cause} {hop : Option Nat}
    {managed other : Bool} {lifetime : Nat} {reachable retrans : Option Nat}
    {opts : List Nd.RawOption} {ip : Nd.IpFields} {icmp : Bytes}
    (h : Nd.Encodes s cause (.ra hop managed other lifetime reachable retrans) opts ip icmp) :
    4 ≤ s.maxRtrAdvInterval ∧ s.maxRtrAdvInterval ≤ 65535 ∧ lifetime ≤ 65535 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, low, high, -, -, life, -⟩ := h
  exact ⟨low, high, by omega⟩

/-- RFC 4861 section 6.2.1: MinRtrAdvInterval "MUST be no less than 3
seconds and no greater than .75 * MaxRtrAdvInterval" for every interface
that sends a Router Advertisement. -/
theorem ra_min_interval {s : Nd.Sender} {cause : Nd.Cause} {hop : Option Nat}
    {managed other : Bool} {lifetime : Nat} {reachable retrans : Option Nat}
    {opts : List Nd.RawOption} {ip : Nd.IpFields} {icmp : Bytes}
    (h : Nd.Encodes s cause (.ra hop managed other lifetime reachable retrans) opts ip icmp) :
    3 ≤ s.minRtrAdvInterval ∧ 4 * s.minRtrAdvInterval ≤ 3 * s.maxRtrAdvInterval := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, low, high, -⟩ := h
  exact ⟨low, high⟩

/-- A MinRtrAdvInterval of 2 seconds, or of more than three quarters of
MaxRtrAdvInterval, sends no advertisement. -/
example : ¬ Nd.Encodes { advertiser 600 with minRtrAdvInterval := 2 } .none
    (.ra (some 64) false false 1800 none none) [] raIp raLong :=
  fun h => absurd (ra_min_interval h).1 (by decide)
example : ¬ Nd.Encodes { advertiser 600 with minRtrAdvInterval := 451 } .none
    (.ra (some 64) false false 1800 none none) [] raIp raLong :=
  fun h => absurd (ra_min_interval h).2 (by decide)

example : ¬ Nd.Encodes (advertiser 65536) .none (.ra (some 64) false false 65535 none none) []
    raIp raLongest := fun h => absurd (ra_ceilings h).2.1 (by decide)

end Examples

/-! ## Interface: the codec as the engine uses it

Below the codec is the Fictionet link, which carries whole frames from the
destination address to the end of the pad (Scope above). Above it is the
link engine (`LinkEngineSpec`), whose adapter calls the codec. A codec is
six calls (`Codec`). Each decoder returns one of the results Parts 1 to 3
allow, and each encoder returns bytes the matching `Encodes` relation
allows, and returns some whenever such bytes exist. `CodecObligations`, at
the end, is what a codec implementation proves.

The choices the relations leave open stay open: the frame capacity and
maximum-size enforcement on receive (`Eth.Receives`), pad contents and
ARP's request target hardware address on send, and the options a host may
ignore (`Nd.mayIgnore`). The ND calls work on the ICMPv6 message with its
IP fields; `ndInEthernet` composes them with an Ethernet frame. -/

namespace Interface

/-- A codec's calls. Rust: the Ethernet, ARP and Neighbor Discovery
encode and decode functions the engine's adapter calls. -/
structure Codec where
  /-- Decode a frame without FCS, from destination address to pad. -/
  ethDecode : Bytes → Except Eth.Error Eth.Frame
  /-- Encode a frame request, pad included; `none` when nothing encodes it. -/
  ethEncode : Eth.Request → Option Bytes
  /-- Decode an ARP packet from a frame's client data, pad included. -/
  arpDecode : Bytes → Except Arp.Error Arp.Packet
  /-- Encode an ARP packet; `none` when it is not well formed. -/
  arpEncode : Arp.Packet → Option Bytes
  /-- Receive one ICMPv6 message with its IP fields, for the receiver's view. -/
  ndReceive : Nd.Receiver → Nd.IpFields → Bytes → Nd.Outcome
  /-- Write the ICMPv6 octets of an ND message, checksum included, for the
  sender's view, the event that causes it, its fixed part, its options in
  order and its IP fields; `none` when nothing encodes it. -/
  ndEncode : Nd.Sender → Nd.Cause → Nd.Body → List Nd.RawOption → Nd.IpFields → Option Bytes

/-- Every frame has a permitted receive result: the envelope capacity with
the maximum enforced is one choice (IEEE 802.3 clauses 3.2.7, 4.2.4.2.1). -/
theorem eth_receives_total (b : Bytes) : ∃ out, Eth.Receives b out :=
  ⟨_, .envelope, true, rfl⟩

/-- Every ICMPv6 message has a permitted ND outcome for a well-formed
receiver, so `CodecObligations.ndReceive` can be met. -/
theorem nd_receives_total {rx : Nd.Receiver} (hrx : rx.WellFormed) (ip : Nd.IpFields)
    (icmp : Bytes) : ∃ out, Nd.Receives rx ip icmp out := by
  by_cases hr : rx.role = .router ∧ byteAt icmp 0 = Nd.Kind.redirect.type
  · refine ⟨.discard, hrx, ?_⟩
    split
    · exact Or.inl rfl
    · exact absurd hr ‹_›
  · by_cases hv : ∃ m, Nd.Valid rx ip icmp m
    · obtain ⟨m, hm⟩ := hv
      refine ⟨.accept m.body ((Nd.usedOptions m).filter fun o =>
        !Nd.unusableOnEthernet o && !Nd.mustIgnore rx o && !false), hrx, ?_⟩
      split
      · exact absurd ‹_› hr
      · exact Or.inr ⟨m, hm, Or.inl ⟨fun _ => false, ⟨fun _ h => by simp at h, rfl⟩⟩⟩
    · refine ⟨.discard, hrx, ?_⟩
      split
      · exact absurd ‹_› hr
      · exact Or.inl ⟨hv, rfl⟩

/-- A decoded frame of type 0x0806 carries the ARP packet the codec reads
from its data (RFC 826 Packet format). -/
theorem arp_ofFrame {c : Codec} (h : ∀ b, c.arpDecode b = Arp.decode b) {f : Eth.Frame}
    {d : Bytes} (hf : f.payload = .typed Eth.etherTypeArp d) :
    Arp.ofFrame f = some (c.arpDecode d) := by
  simp [Arp.ofFrame, Eth.Frame.client, hf, h]

/-- An ND outcome the codec computes for the ICMPv6 message an Ethernet
frame carries is a permitted outcome for the frame (RFC 2464 section 3;
RFC 8200 sections 3 and 4). -/
theorem ndInEthernet {c : Codec}
    (h : ∀ rx ip icmp, rx.WellFormed → Nd.Receives rx ip icmp (c.ndReceive rx ip icmp))
    {rx : Nd.Receiver} (hrx : rx.WellFormed) {layer : Nd.Ipv6Layer} {wire data icmp : Bytes}
    {f : Eth.Frame} {ip : Nd.IpFields} (he : Eth.Receives wire (.ok f))
    (hp : f.payload = .typed Eth.etherTypeIPv6 data)
    (hb : Nd.Ipv6PacketMatches layer false ip icmp (data.take (40 + be16At data 4))) :
    Nd.ReceivesInEthernet rx wire (c.ndReceive rx ip icmp) layer :=
  ⟨f, data, he, hp, Or.inl ⟨ip, icmp, hb, h rx ip icmp hrx⟩⟩

/-! ### Checks

RFC 826's request from X, broadcast in an Ethernet frame padded to the
minimum size: every permitted receive choice decodes the same frame, and
it carries the request. -/

private def requestFrame : Bytes :=
  Eth.header ⟨Eth.broadcast, Examples.xMac, none, .typed Eth.etherTypeArp Examples.requestWire⟩
    ++ Examples.requestWire ++ List.replicate 18 0

set_option maxRecDepth 8192 in
example : ∃ f, (∀ limit enforce, Eth.decodeFor limit enforce requestFrame = .ok f)
    ∧ f.dst = Eth.broadcast ∧ Arp.ofFrame f = some (.ok Examples.arpRequest) :=
  ⟨_, fun limit enforce => by cases limit <;> cases enforce <;> rfl, rfl, rfl⟩

/-! ### Obligations -/

/-- What a codec implementation proves. -/
structure CodecObligations (c : Codec) : Prop where
  /-- Every frame decodes to a permitted result (Part 1). -/
  ethDecode : ∀ b, Eth.Receives b (c.ethDecode b)
  /-- An encoded frame is one `Eth.Encodes` allows. -/
  ethEncodeSound : ∀ r b, c.ethEncode r = some b → Eth.Encodes r b
  /-- A request that some frame encodes is encoded. -/
  ethEncodeComplete : ∀ r, (∃ b, Eth.Encodes r b) → ∃ b, c.ethEncode r = some b
  /-- ARP decoding is RFC 826's (Part 2). -/
  arpDecode : ∀ b, c.arpDecode b = Arp.decode b
  /-- An encoded ARP packet is exactly its fields. -/
  arpEncodeSound : ∀ p b, c.arpEncode p = some b → Arp.Encodes p b
  /-- A well-formed packet is encoded. -/
  arpEncodeComplete : ∀ p, Arp.WellFormed p → ∃ b, c.arpEncode p = some b
  /-- For a well-formed receiver, every ND message gets a permitted outcome
  (Part 3). -/
  ndReceive : ∀ rx ip icmp, rx.WellFormed → Nd.Receives rx ip icmp (c.ndReceive rx ip icmp)
  /-- Encoded ND octets are ones `Nd.Encodes` allows. -/
  ndEncodeSound : ∀ s cause body opts ip icmp,
    c.ndEncode s cause body opts ip = some icmp → Nd.Encodes s cause body opts ip icmp
  /-- A message that some octets encode is encoded. -/
  ndEncodeComplete : ∀ s cause body opts ip,
    (∃ icmp, Nd.Encodes s cause body opts ip icmp) → ∃ icmp, c.ndEncode s cause body opts ip = some icmp

end Interface

end Link

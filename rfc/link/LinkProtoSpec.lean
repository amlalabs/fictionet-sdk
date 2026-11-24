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
* IEEE Std 802.3-2012 clause 3 (MAC frame and packet format: addresses, Length/Type,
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

The totality of the receive relations, at the end, says every frame and
every ND message has a permitted result.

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
  the frame boundary. The frames here start at the destination address, as a
  host interface hands them over (Scope above). The receive check that frames shorter
  than minFrameSize are discarded, which is what collision fragments become,
  is kept.
* Inner encapsulation semantics of provider S-tags, further stacked tags
  and MACsec: these belong to their respective MAC clients and service
  boundaries. Their envelope frames are included up to 2000 octets with
  FCS, and their payload is preserved (IEEE 802.3 clause 3.2.7).
* Contents of MAC Control frames (EtherType 0x8808, PAUSE and PFC, IEEE
  802.3 clause 31 and annexes 31B and 31D): link flow control between the
  two ends of one cable, handled by the interface hardware below the frames
  a host interface hands over. They decode as an opaque EtherType payload.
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
  node's state over time, and a host's are stated in `LinkNdHost`. This
  file states section 4's wire and option semantics and the cited validation
  and sending rules using fixed environmental facts (the node's role, the
  interface's valid and tentative addresses and those under Duplicate Address Detection, the
  host's first hop for a destination, the solicitation being answered, the
  Router Solicitation a Router Advertisement answers, the packet that
  triggered a Redirect, the better first hop it names and the target's
  link-layer address, the addresses a node proxies for, and a manually
  configured MTU). These facts describe the actual interface and events;
  they are not choices an encoder may invent. Establishing that a packet
  was received or forwarded and that a selected next hop is better is a fact
  about the node's own events (`Cause`), not a Boolean witness in this
  message relation.
  The on-link effects of L-clear and absent options, and preservation of
  router routing tables on Redirect reception, are stated in
  `LinkHostRules` (`Nd.OnLinkEffects`, `Nd.ReceivesWithRoutes`).
  That includes section 6.3.4's rule that a host ignores
  an on-link Prefix Information option for the link-local prefix, and the
  range an MTU option's value must be in to be used (section 6.3.4 and RFC
  2464 section 2). Section 6.2.6's random delay and rate limits for Router
  Advertisements and section 7.2.4's anycast delay are timing rules, stated
  over send times in `LinkNdHost` (`Nd.Host.SolicitedRaDelay`,
  `Nd.Host.MulticastRaSpacing`, `Nd.Host.UnsolicitedRaSpacing`,
  `Nd.Host.AnycastNaDelayRecommended`); the destinations 6.2.6 allows for a solicited Router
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

-- The IEEE text above each rule here is quoted verbatim from IEEE Std
-- 802.3-2012 (IEEE Standard for Ethernet, Section One) and IEEE Std
-- 802.1Q-2014 (Bridges and Bridged Networks), each block naming its edition
-- and clause; the RFC rules on Ethernet frames (RFC 894, RFC 1042 by way of
-- RFC 1122 section 2.3.3, RFC 2464, RFC 7042) are copied verbatim where they
-- are stated. The standards' page headers, page footers and footnotes are
-- left out, and a word the printed page hyphenates across a line break is
-- written whole.

-- IEEE Std 802.3-2012 clause 3.1.1, verbatim:
--
-- 3.1.1 Packet format
--
-- Figure 3–1 shows the fields of a packet: the Preamble, Start Frame Delimiter (SFD), the addresses of the
-- MAC frame’s destination and source, a length or type field to indicate the length or protocol type of the
-- following field that contains the MAC client data, a field that contains padding if required, and the Frame
-- Check Sequence (FCS) field containing a cyclic redundancy check value to detect errors in a received MAC
-- frame. An Extension field is added, if required (for 1000 Mb/s half duplex operation only). Of these fields,
-- all are of fixed size except for the MAC Client Data, Pad and Extension fields, which may contain an integer
-- number of octets between the minimum and maximum values that are determined by the specific
-- implementation of the MAC. See 4.4 for particular MAC parameters.
--
--                      7 OCTETS                      PREAMBLE
--
--                       1 OCTET                        SFD
--
--                      6 OCTETS                 DESTINATION ADDRESS
--
--                                                                                     PACKET
--                      6 OCTETS                  SOURCE ADDRESS
--                                                                                              OCTETS
--
--                                                                             FRAME
--                      2 OCTETS                    LENGTH/TYPE                                 TRANSMITTED
--                                                                                              TOP TO BOTTOM
--           46 TO 1500 OR 1504                    MAC CLIENT DATA
--           OR 1982 OCTETS
--               (SEE 3.2.7)                            PAD
--
--                      4 OCTETS              FRAME CHECK SEQUENCE
--
--                                                   EXTENSION
--
--                             LSB                                             MSB
--                                        0                                7
--                                    b                                b
--
--                                               BITS
--                                               TRANSMITTED
--                                               LEFT TO RIGHT
--
--                                                Figure 3–1—Packet format
--
-- The minimum and maximum MAC frame size limits in 4.4 refer to that portion of the packet from the
-- dEstination Address field through the Frame Check Sequence field, inclusive (i.e., the MAC frame).
--
-- Relative to Figure 3–1, the octets of a packet are transmitted from top to bottom, and the bits of each octet
-- are transmitted from left to right.
--
-- IEEE Std 802.3-2012 clauses 3.2.3, 3.2.3.1 and 3.2.5, verbatim:
--
-- 3.2.3 Address fields
--
-- Each MAC frame shall contain two address fields: the Destination Address field and the Source Address
-- field, in that order. The Destination Address field shall specify the destination addressee(s) for which the
-- MAC frame is intended. The Source Address field shall identify the station from which the MAC frame was
-- initiated. The representation of each address field shall be as follows (see Figure 3–3):
--
--    a)    Each address field shall be 48 bits in length.
--    b)    The first bit (LSB) shall be used in the Destination Address field as an address type designation bit
--          to identify the Destination Address either as an individual or as a group address. If this bit is 0, it
--          shall indicate that the address field contains an individual address. If this bit is 1, it shall indicate that
--          the address field contains a group address that identifies none, one or more, or all of the stations
--          connected to the LAN. In the Source Address field, the first bit is reserved and set to 0.
--    c)    The second bit shall be used to distinguish between locally or globally administered addresses. For
--          globally administered (or U, universal) addresses, the bit is set to 0. If an address is to be assigned
--          locally, this bit shall be set to 1. Note that for the broadcast address, this bit is also a 1.
--    d)    Each octet of each address field shall be transmitted least significant bit first.
--
--                                        I/G            U/L                46-BIT ADDRESS
--
--                                               I/G = 0 INDIVIDUAL ADDRESS
--                                               I/G = 1 GROUP ADDRESS
--                                               U/L = 0 GLOBALLY ADMINISTERED ADDRESS
--                                               U/L = 1 LOCALLY ADMINISTERED ADDRESS
--
--                                         Figure 3–3—Address field format
--
-- 3.2.3.1 Address designation
--
-- A MAC sublayer address is one of two types:
--
--    a)    Individual Address. The address associated with a particular station on the network.
--    b)    Group Address. A multidestination address, associated with one or more stations on a given
--          network. There are two kinds of multicast addresses:
--          1) Multicast-Group Address. An address associated by higher-level convention with a group of
--               logically related stations.
--          2) Broadcast Address. A distinguished, predefined multicast address that always denotes the set of
--               all stations on a given LAN.
--
-- All 1’s in the Destination Address field shall be predefined to be the Broadcast Address. This group shall be
-- predefined for each communication medium to consist of all stations actively connected to that medium; it
-- shall be used to broadcast to all the active stations on that medium. All stations shall be able to recognize the
-- Broadcast Address. It is not necessary that a station be capable of generating the Broadcast Address.
--
-- The address space shall also be partitioned into locally administered and globally administered addresses.
-- The nature of a body and the procedures by which it administers these global (U) addresses is beyond the
-- scope of this standard.
--
-- 3.2.5 Source Address field
--
-- The Source Address field specifies the station sending the MAC frame. The Source Address field is not
-- interpreted by the MAC sublayer.
--
-- IEEE Std 802.3-2012 clause 3.3, verbatim:
--
-- 3.3 Order of bit transmission
--
-- Each octet of the MAC frame, with the exception of the FCS, is transmitted least significant bit first.

namespace Eth

/-- A 48-bit MAC address, in the order its octets appear in the frame
(IEEE 802.3 clause 3.2.3 a)). -/
abbrev Mac := Vector UInt8 6

/-- The six octets at index `i` as an address. -/
def macAt (b : Bytes) (i : Nat) : Mac := Vector.ofFn fun j => b.getD (i + j.val) 0

/-- The I/G bit: the first bit transmitted, which is the least significant
bit of the first octet (IEEE 802.3 clauses 3.2.3 b), d) and 3.3). Set means
a group address. -/
def isGroup (m : Mac) : Bool := m[0].toNat % 2 == 1

/-- The U/L bit, the second bit transmitted (IEEE 802.3 clause 3.2.3 c)).
Set means a locally administered address. -/
def isLocal (m : Mac) : Bool := m[0].toNat / 2 % 2 == 1

/-- The broadcast address: all ones (IEEE 802.3 clause 3.2.3.1). -/
def broadcast : Mac := Vector.replicate 6 0xFF

-- IEEE Std 802.3-2012 clause 3.2.6, verbatim:
--
-- 3.2.6 Length/Type field
--
-- This two-octet field takes one of two meanings, depending on its numeric value. For numerical evaluation,
-- the first octet is the most significant octet of this field.
--    a) If the value of this field is less than or equal to 1500 decimal (05DC hexadecimal), then the Length/
--          Type field indicates the number of MAC client data octets contained in the subsequent MAC Client
--          Data field of the basic frame (Length interpretation).
--    b) If the value of this field is greater than or equal to 1536 decimal (0600 hexadecimal), then the
--          Length/Type field indicates the Ethertype of the MAC client protocol (Type interpretation).
--          The Length and Type interpretations of this field are mutually exclusive.
--           When used as a Type field, it is the responsibility of the MAC client to ensure that the MAC client
--           operates properly when the MAC sublayer pads the supplied MAC Client data, as discussed in 3.2.7.
--
-- Regardless of the interpretation of the Length/Type field, if the length of the MAC Client Data field is less
-- than the minimum required for proper operation of the protocol, a Pad field (a sequence of octets) will be
-- added after the MAC Client Data field but prior to the FCS field, specified below. The procedure that
-- determines the size of the Pad field is specified in 4.2.8. The Length/Type field is transmitted and received
-- with the high order octet first.
--
-- NOTE—Clause 2 of IEEE Std 802 defines a set of Ethertype values and associated mechanisms for use in prototype and
-- vendor-specific protocol development.

/-- IEEE 802.3 clause 3.2.6 a): Length/Type values up to and including
1500 decimal (05DC hexadecimal) are a length. -/
def maxClientData : Nat := 1500

/-- IEEE 802.3 clause 3.2.6 b): values from 1536 (0x0600) up are a type. -/
def minType : Nat := 0x0600

-- IEEE Std 802.1Q-2014 clauses 9.4 and 9.5, verbatim:
--
-- 9.4 TPID formats
--
-- The TPID includes an EtherType value that is used to identify the frame as a tagged frame and to select the
-- correct tag decoding functions. Such an EtherType is known as the Tag EtherType.
--
-- Where the ISS instance used to transmit and receive tagged frames is provided by a media access control
-- method that can support EtherType encoding directly (e.g., is an IEEE 802.3 MAC) or is media access
-- method independent (e.g., 6.8), the TPID is EtherType encoded, i.e., is two octets in length and comprises
-- solely the assigned EtherType value.
--
-- Where the ISS instance is provided by a media access method that cannot directly support EtherType
-- encoding (e.g., is an IEEE 802.11 MAC), the TPID is encoded according to the rule for a Subnetwork
-- Access Protocol (Clause 9 of IEEE Std 802-2014) that encapsulates Ethernet frames over LLC, and
-- comprises the SNAP header (AA-AA-03) followed by the SNAP PID (00-00-00) followed by the two octets
-- of the assigned EtherType value.
--
-- 9.5 Tag Protocol identification
--
-- The following types of tags are specified:
--
--    a)    A C-TAG, for general use by C-VLAN Bridges (5.9) and C-VLAN components of Provider Edge
--          Bridges (5.10.1).
--    b)    An S-TAG, reserved for use by S-VLAN Bridges (5.10), the S-VLAN component of Provider Edge
--          Bridges (5.10.1) and BEBs (5.12), and C-VLAN Bridges signaling priority to a PBN or a PBBN
--          (6.13).
--    c)    An I-TAG, reserved for use by BEBs (5.7, 5.8, 5.12).
--
-- NOTE—The S-TAG is identical to the B-TAG (see 25.2).
--
-- A distinct EtherType has been allocated (Table 9-1) for use in the TPID field (9.4) of each tag type so they
-- can be distinguished from each other, and from other protocols.
--
--                                     Table 9-1—IEEE 802.1Q EtherType allocations
--
--                Tag Type                                         Name                                             Value
--
--        Customer VLAN Tag             IEEE 802.1Q Tag Protocol EtherType                                          81-00
--                                      (802.1QTagType)
--
--        Service VLAN Tag or           IEEE 802.1Q Service Tag EtherType                                           88-a8
--        Backbone VLAN Tag             (802.1QSTagType)
--
--        Backbone Service              IEEE 802.1Q Backbone Service Instance Tag                                   88-e7
--        Instance Tag                  EtherType (802.1QITagType)

/-- The C-VLAN tag protocol identifier (IEEE 802.1Q clauses 9.4 and 9.5,
table 9-1: 81-00, EtherType encoded on an IEEE 802.3 MAC). -/
def tpidCTag : Nat := 0x8100

-- IEEE Std 802.3-2012 clause 4.4.2, verbatim (Table 4–2's heading and its
-- frame size rows; the rows for slotTime, interPacketGap,
-- attemptLimit, backoffLimit, jamSize, burstLimit and ipgStretchRatio and
-- the table's notes are not about frames and are left out):
--
-- 4.4.2 MAC parameters
--
-- The parameter values shown in Table 4–2 shall be used for their corresponding MAC data rate.
--
--                                            Table 4–2—MAC parameters
--
--                                                                    MAC data rate
--
--         Parameters                Up to and
--                                                                                                        40 Gb/s and
--                                   including                1 Gb/s                 10 Gb/s
--                                                                                                         100 Gb/s
--                                   100 Mb/s
--
--   maxBasicFrameSize               1518 octets            1518 octets            1518 octets             1518 octets
--
--   maxEnvelopeFrameSize            2000 octets            2000 octets            2000 octets             2000 octets
--
--   minFrameSize                512 bits (64 octets)   512 bits (64 octets)   512 bits (64 octets)    512 bits (64 octets)

/-- minFrameSize is 64 octets with the 4-octet FCS (IEEE 802.3 clause 4.4.2),
so 60 octets from the destination address to the end of the pad. -/
def minFrameNoFcs : Nat := 60

-- IEEE Std 802.3-2012 clause 3.2.7, verbatim:
--
-- 3.2.7 MAC Client Data field
--
-- The MAC Client Data field contains a sequence of octets. Full data transparency is provided in the sense that
-- any arbitrary sequence of octet values may appear in the MAC Client Data field up to a maximum field
-- length determined by the particular implementation.
--
-- Ethernet implementations shall support at least one of three maximum MAC Client Data field sizes defined
-- as follows:
--
--      a)   1500 decimal—basic frames (see 1.4.102)
--      b)   1504 decimal—Q-tagged frames (see 1.4.334)
--      c)   1982 decimal—envelope frames (see 1.4.184)
--
-- If layer management is implemented, frames with a MAC Client Data field larger than the supported maximum
-- MAC Client Data field size are counted. It is recommended that new implementations support the
-- transmission and reception of envelope frames, item c) above.
--
-- NOTE 1—The envelope frame is intended to allow inclusion of additional prefixes and suffixes required by higher layer
-- encapsulation protocols (see 1.4.180) such as those defined by the IEEE 802.1 working group (such as Provider Bridges
-- and MAC Security), ITU-T or IETF (such as MPLS). The original MAC Client Data field maximum remains 1500
-- octets while the encapsulation protocols may add up to an additional 482 octets. Use of these extra octets for other purposes
-- is not recommended, and may result in MAC frames being dropped or corrupted as they may violate maximum
-- MAC frame size restrictions if encapsulation protocols are required to operate on them.
--
-- NOTE 2—All IEEE 802.3 MAC frames share a common format. The processing of the three types of MAC frames is
-- not differentiated within the IEEE 802.3 MAC, except for management. However, they may be distinguished within the
-- MAC client.
--
-- NOTE 3—All Q-tagged frames are envelope frames, but not all envelope frames are Q-tagged frames.
--
-- See 4.4 for a discussion of MAC parameters; see 4.2.3.3 for a discussion of the minimum frame size and
-- minFrameSize.
--
-- IEEE Std 802.3-2012 clauses 1.4.102, 1.4.184 and 1.4.334, verbatim:
--
-- 1.4.102 basic frame: A MAC frame that carries a Length/Type field with the Length or Type interpretation
-- and has a maximum length of 1518 octets. The basic frame is not intended to allow inclusion of additional
-- tags (i.e., untagged) or encapsulations required by higher layer protocols. (See IEEE Std 802.3, 3.2.7.)
--
-- 1.4.184 envelope frame: A MAC frame that carries a Length/Type field with the Type interpretation that
-- may indicate additional encapsulation information within the MAC client data and has a maximum length of
-- 2000 octets. The envelope frame is intended to allow inclusion of additional prefixes and suffixes required
-- by higher layer encapsulation protocols. The encapsulation protocols may use up to 482 octets. (See
-- IEEE 802.3, 3.2.7.)
--
-- 1.4.334 Q-tagged frame: A MAC frame with a specific Ethertype value, and that has a maximum length of
-- 1522 octets. (See IEEE Std 802.3, 3.2.7 and IEEE Std 802.1Q, Annex G.)
--
-- IEEE Std 802.3-2012 clause 4.2.7.1, verbatim (the constants on frame
-- sizes and the Length/Type field; the others, on timing and the physical
-- layer, are left out):
--
-- 4.2.7.1 Common constants, types, and variables
--
-- The following declarations of constants, types and variables are used by the MAC frame transmission and
-- reception sections of each CSMA/CD sublayer:
--
--    const
--       addressSize = 48; {In bits, in compliance with 3.2.3}
--       lengthOrTypeSize = 16; {In bits}
--       clientDataSize = ...; {In bits, size of MAC Client Data; see 4.2.2.2, a) 3)}
--       padSize = ...; {In bits, = max (0, minFrameSize – (2 x addressSize + lengthOrTypeSize +
--                                                   clientDataSize + crcSize))}
--       dataSize = ...; {In bits, = clientDataSize + padSize}
--       crcSize = 32; {In bits, 32-bit CRC}
--       frameSize = ...; {In bits, = 2 x addressSize + lengthOrTypeSize + dataSize + crcSize; see 4.2.2.2, a)}
--       minFrameSize = ..; {In bits, see 4.4}
--       maxBasicFrameSize = 1518; {In octets, see 3.2.7, 4.4}
--       maxEnvelopeFrameSize = 2000; {In octets, see 3.2.7, 4.4}
--       qTagPrefixSize = 4; {In octets, length of Q-tag prefix, see 3.2.7, 4.4}
--       maxFrameSizeLimit = maxBasicFrameSize or (maxBasicFrameSize + qTagPrefixSize) or
--                            maxEnvelopeFrameSize ; {in octets}
--       [extend, extensionBit and extensionErrorBit, left out here]
--       minTypeValue = 1536; {Minimum value of the Length/Type field for Type interpretation}
--       maxBasicDataSize = 1500;
--                            {In octets, the maximum length of the MAC Client Data field of the basic frame.}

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

-- RFC 7042 Appendix B, verbatim:
--
-- Appendix B.  Ethertypes
--
--    This appendix lists some Ethertypes specified for IETF protocols or
--    by IEEE 802 as known at the time of publication.  A more up-to-date
--    list may be available on the IANA web site, currently at [IANA].  The
--    IEEE Registration Authority page of Ethertypes,
--    http://standards.ieee.org/regauth/ethertype/eth.txt, may also be
--    useful.  See Section 3 above.
--
-- B.1.  Some Ethertypes Specified by the IETF
--
--    0x0800  Internet Protocol Version 4 (IPv4)
--    0x0806  Address Resolution Protocol (ARP)
--    0x0808  Frame Relay ARP
--    0x22F3  TRILL
--    0x22F4  L2-IS-IS
--    0x8035  Reverse Address Resolution Protocol (RARP)
--    0x86DD  Internet Protocol Version 6 (IPv6)
--    0x880B  Point-to-Point Protocol (PPP)
--    0x880C  General Switch Management Protocol (GSMP)
--    0x8847  MPLS
--    0x8848  MPLS with upstream-assigned label
--    0x8861  Multicast Channel Allocation Protocol (MCAP)
--    0x8863  PPP over Ethernet (PPPoE) Discovery Stage
--    0x8864  PPP over Ethernet (PPPoE) Session Stage
--    0x893B  TRILL Fine Grained Labeling (FGL)
--    0x8946  TRILL RBridge Channel
--
-- B.2.  Some IEEE 802 Ethertypes
--
--    0x8100  IEEE Std 802.1Q   - Customer VLAN Tag Type (C-Tag, formerly
--                                 called the Q-Tag) (initially Wellfleet)
--    0x8808  IEEE Std 802.3    - Ethernet Passive Optical Network (EPON)
--    0x888E  IEEE Std 802.1X   - Port-based network access control
--    0x88A8  IEEE Std 802.1Q   - Service VLAN tag identifier (S-Tag)
--    0x88B5  IEEE Std 802      - Local Experimental Ethertype
--    0x88B6  IEEE Std 802      - Local Experimental Ethertype


/-- EtherTypes named here (RFC 894, RFC 826, RFC 2464 section 3, RFC 7042
section 3 and appendix B). -/
def etherTypeIPv4 : Nat := 0x0800
def etherTypeArp : Nat := 0x0806
def etherTypeIPv6 : Nat := 0x86DD

-- IEEE Std 802.1Q-2014 clauses 9.2, 9.3 and 9.6, verbatim:
--
-- 9.2 Representation and encoding of tag fields
--
-- In this subclause, octets are numbered starting from 1 and increasing in the order in which they are encoded
-- in the sequence of octets that constitute an MSDU.
--
-- Where bits in consecutive octets are used to encode a binary number in a single field, the lower octet number
-- encodes the more significant bits of the field, and the LSB of the lower octet number and the most
-- significant bit (MSB) of the next octet both form part of the field.
--
-- Where the value of a field comprising a sequence of octets is represented as a sequence of two-digit
-- hexadecimal values separated by hyphens (e.g., A1-5B-03), the leftmost hexadecimal value (A1 in this
-- example) appears in the lowest numbered octet of the field and the rightmost hexadecimal value (03 in this
-- example) appears in the highest numbered octet of the field.
--
-- The bits in an octet are numbered from 1 to 8, where 1 is the LSB.
--
-- When the terms set and reset are used in the text to indicate the values of single-bit fields, set is encoded as a
-- binary 1 and reset as a binary 0 (zero).
--
-- When the encoding of a field or a number of fields is represented using a diagram:
--
--    a)    Octets are shown with the lowest numbered octet nearest the top of the page, the octet numbering
--          increasing from the top to bottom; or
--    b)    Octets are shown with the lowest numbered octet nearest the left of the page, the octet numbering
--          increasing from left to right;
--    c)    Within an octet, bits are shown with bit 8 to the left and bit 1 to the right.
--
-- 9.3 Tag format
--
-- Each tag comprises the following sequential information elements:
--
--    a)    A Tag Protocol Identifier (TPID) (9.4);
--    b)    Tag Control Information (TCI) that is dependent on the tag type (9.5, 9.6);
--    c)    Additional information, if and as required by the tag type and TCI.
--
-- The tag encoding function supports each EISS (6.8) instance by using an instance of the ISS to transmit and
-- receive frames and encodes the above information in the first and subsequent octets of the MSDU that will
-- accompany an ISS M_UNITDATA.request, immediately prior to encoding the sequence of octets that
-- constitute the corresponding EISS M_UNITDATA.request’s MSDU. On reception the tag decoding function
-- is selected by the TPID and decodes the TCI and additional information octets (if present) prior to issuing an
-- EISS M_UNITDATA.indication with an MSDU that comprises the subsequent octets.
--
-- 9.6 VLAN Tag Control Information (TCI)
--
-- The VLAN TCI field (Figure 9-1) is two octets in length and encodes the vlan_identifier, drop_eligible, and
-- priority parameters of the corresponding EISS M_UNITDATA.request as unsigned binary numbers.
--
--                Octets:   1                                           2
--
--                               PCP                                                       VID
--                                          DEI
--
--                  Bits:    8          6   5       4              1    8                                       1
--                                                 Figure 9-1—VLAN TCI format
--
-- The VID is encoded in a 12-bit field. A VLAN Bridge may not support the full range of VID values but shall
-- support the use of all VID values in the range 0 through a maximum N, less than or equal to 4094 and specified
-- for that implementation. Table 9-2 identifies VID values that have specific meanings or uses.
--
--                                                Table 9-2—Reserved VID values
--
--         VID value
--                                                                       Meaning/Use
--       (hexadecimal)
--            0              The null VID. Indicates that the tag header contains only priority information; no VID is
--                           present in the frame. This VID value shall not be configured as a PVID or a member of a VID
--                           Set, or configured in any FDB entry, or used in any Management operation.
--            1              The default PVID value used for classifying frames on ingress through a Bridge Port. The
--                           PVID value of a Port can be changed by management.
--            2              The default SR_PVID value used for SRP (35.2.1.4(i)) Stream related traffic. The SR_PVID
--                           value of a Port can be changed by management.
--           FFF             Reserved for implementation use. This VID value shall not be configured as a PVID or a
--                           member of a VID Set, or transmitted in a tag header. This VID value may be used to indicate a
--                           wildcard match for the VID in management operations or FDB entries.
--
-- NOTE 1—There is a distinction between the range of VIDs that an implementation can support and the maximum
-- number of active VIDs supported at any one time. An implementation supports only 16 active VIDs, for example, may
-- use VIDs chosen from anywhere in the identifier space, or from a limited range. The latter can result in difficulties where
-- different Bridges in the same network support different maximums. It is recommended that new implementations of this
-- standard support the full range of VIDs, even if the number of active VIDs is limited.
--
-- The priority and drop_eligible parameters are conveyed in the 3-bit PCP field and the DEI field as specified
-- in 6.9.3.
--
-- NOTE 2—Previous versions of this standard used bit 5 of octet 1 of the TCI in C-TAGs as a Canonical Format Indicator
-- (CFI). Bridges conformant to this version of the standard will not interoperate with Bridges that set the CFI as a result of
-- inserting C-TAGs in frames received from an 802.5 Token Ring LAN. Bridges conformant to this version of the
-- standard will interoperate with Bridges that forward bit 5 of octet 1 as a CFI but do not have 802.5 Token Ring
-- interfaces.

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

-- IEEE Std 802.1Q-2014 clause 6.9.1, verbatim:
--
-- 6.9.1 Data indications
--
-- On receipt of an M_UNITDATA.indication primitive from the ISS, the received frame is discarded if
--
--      a)   The initial octets of the mac_service_data_unit do not contain a valid VLAN tag header (9.3) of the
--           type used to support the EISS (9.5), and the Acceptable Frame Types is Admit Only VLAN-tagged
--           frames; or
--      b)   The initial octets of the mac_service_data_unit contain a valid VLAN tag header (9.3) of the type
--           used to support the EISS (9.5), and
--           1) The VID value is FFF, reserved in Table 9-2 for future implementation use; or
--           2) The VID translation table is supported and the translated VID value (relay VID) is FFF
--                (indicating local discard); or
--           3) The VID value is 000 (indicating Priority-tagged), and the Acceptable Frame Types is Admit
--                Only VLAN-tagged frames; or
--           4) The VID value is in the range 001-FFE, and the Acceptable Frame Types is Admit Only
--                Untagged and Priority-tagged frames.
--
-- Otherwise, an EM_UNITDATA.indication primitive is invoked, with parameter values determined as
-- follows:
--
-- The destination_address, source_address, and frame_check_sequence parameters carry values equal to
-- the corresponding parameters in the received data indication. The values of the remaining parameters are
-- affected by the contents of the tag header if the frame contains a VLAN tag of the type supported by this
-- instance of the EISS.
--
-- The value of the mac_service_data_unit parameter is as follows:
--
--      c)   If the frame is tagged, then the value used is equal to the value of the received
--           mac_service_data_unit following removal of the tag header.
--      d)   Otherwise, the value used is equal to the value of the received mac_service_data_unit.
--
-- The value of the vlan_identifier parameter is as follows:
--
--      e)   The value contained in the VID field, optionally translated using the VID translation table, if the
--           frame is VLAN-tagged;
--      f)   The value of the PVID for the Port, if Port-and-Protocol-based VLAN classification is not supported
--           and the frame is untagged, Priority-tagged, or the VID translation table is supported and the
--           translated VID value (relay VID) is zero;
--      g)   As determined by Port-and-Protocol-based VLAN classification (6.12) if that capability is
--           implemented and the frame is untagged or Priority-tagged or the VID translation table is supported
--           and the translated VID value (relay VID) is zero.
--
-- The value of the drop_eligible and priority parameters are determined as follows:
--
--      h)   If the frame is tagged, the value of the drop_eligible parameter and the received priority value are
--           decoded from the tag header as described in 6.9.3. Otherwise,
--      i)   The received priority value and the drop_eligible parameter value are the values in the
--           M_UNITDATA.indication.
--      j)   The value of the priority parameter is then regenerated from the received priority, as specified in
--           6.9.4.

/-- The reserved VID 0xFFF: table 9-2 prohibits transmission in a tag
header; clause 6.9.1 b) 1) explicitly discards it on receipt. -/
def reservedVid : Nat := 0xFFF

-- IEEE Std 802.1Q-2014 clause 6.9.3, verbatim:
--
-- 6.9.3 Priority Code Point encoding
--
-- The priority and drop_eligible parameters are encoded in the PCP field of the VLAN tag using the Priority
-- Code Point Encoding Table for the Port, and they are decoded from the PCP using the Priority Code Point
-- Decoding Table. For each Port, the Priority Code Point Encoding Table has 16 entries, corresponding to
-- each of the possible combinations of the eight possible values of priority (0 through 7) with the two possible
-- values of drop_eligible (True or False). For each Port, the Priority Code Point Decoding Table has 8 entries,
-- corresponding to each of the possible PCP values.
--
-- Alternative values for each table are specified as rows in Table 6-2 and Table 6-3, with each alternative
-- labeled by the number of distinct priorities that can be communicated, and the number of these for which
-- drop precedence can be communicated. For example, the table entries 6P2D allow six distinct priorities with
-- drop precedence for two. The default values (8P0D) specify a PCP value equal to the priority value and do
-- not support communication of drop precedence in the PCP field. The combination of the priority and
-- drop_eligible parameters is shown by the priority alone if drop_eligible is False, and by the priority followed
-- by the letters “DE” if drop_eligible is True.
--
-- If the VLAN tag is an S-TAG, then Table 6-2 and Table 6-3 shall be supported. If the VLAN tag is a
-- C-TAG, then the 8P0D row of each table shall be supported, and the remaining rows may be supported.
--
-- NOTE—To avoid potential misordering of packets, all Ports on a LAN should select the same row of Table 6-2 and
-- Table 6-3. Interoperability considerations with Bridges supporting only the 8P0D row are discussed in I.8.
--
--                                                 Table 6-2—Priority Code Point encoding
--
--          priority                 7       7DE   6       6DE   5       5DE   4        4DE    3       3DE   2        2DE   1       1DE   0        0DE
--        drop_eligible
--
--                        8P0D       7        7    6        6    5        5    4         4     3        3    2         2    1        1    0         0
--                       (default)
--
--      PCP               7P1D       7        7    6        6    5        4    5         4     3        3    2         2    1        1    0         0
--
--                        6P2D       7        7    6        6    5        4    5         4     3        2    3         2    1        1    0         0
--
--                        5P3D       7        7    6        6    5        4    5         4     3        2    3         2    1        0    1         0
--
--                                                 Table 6-3—Priority Code Point decoding
--
--                      PCP              7             6             5              4              3              2             1              0
--
--                        8P0D           7             6             5              4              3              2             1              0
--                       (default)
--
--        priority        7P1D           7             6             4             4DE             3              2             1              0
--
--      drop_eligible     6P2D           7             6             4             4DE             2             2DE            1              0
--
--                        5P3D           7             6             4             4DE             2             2DE            0             0DE
--
-- The values in the Priority Code Point Encoding Table and Priority Code Point Decoding Table may be
-- modified by management, as described in Clause 12. If this capability is provided, the value of the table
-- entries shall be independently settable for each Port. The values shall be constrained as follows:
--
--      a)              For any two priority values with the same drop_eligible value, the lower priority shall not map to a
--                      higher PCP than the higher priority.
--      b)              The lower of any two PCP values shall not map to a higher priority than the higher PCP.
--      c)              With the exception of values 0 and 1, any priority value combined with drop_eligible True shall not
--                      map to a higher PCP than the same priority value combined with drop_eligible False.
--      d)              With the exception of values 0 and 1, any PCP value shall not map to a priority value combined with
--                      drop_eligible True if a lower PCP maps to the same priority value combined with drop_eligible
--                      False.
--
-- The values may be further constrained, but if the tables can be modified, the default values shown in Table
-- 6-2 and Table 6-3, and the alternative sets of values in Table 6-2 and Table 6-3 shall be settable.
--
-- The drop_eligible parameter may also be encoded in and decoded from the Drop Eligible Indicator (DEI) in
-- the VLAN tag. Use of the DEI allows the VLAN tag to convey eight distinct priorities, each with a DEI. If
-- this capability is provided, it shall be independently manageable for each Port by means of a Use_DEI
-- parameter. If the Use_DEI is True for the Port, the drop_eligible parameter is encoded in the DEI of
-- transmitted frames, and the drop_eligible parameter shall be True for a received frame if the DEI is set in the
-- VLAN tag or the Priority Code Point Decoding Table indicates drop_eligible True for the received PCP
-- value. If the Use_DEI parameter is False, the DEI shall be transmitted as zero and ignored on receipt. The
-- default value of the Use_DEI parameter is False.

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

-- IEEE Std 802.3-2012 clause 3.4, verbatim:
--
-- 3.4 Invalid MAC frame
--
-- An invalid MAC frame shall be defined as one that meets at least one of the following conditions:
--
--      a)   The frame length is inconsistent with a length value specified in the length/type field. If the length/
--           type field contains a type value as defined by 3.2.6, then the frame length is assumed to be consistent
--           with this field and should not be considered an invalid frame on this basis.
--      b)   It is not an integral number of octets in length.
--      c)   The bits of the incoming frame (exclusive of the FCS field itself) do not generate a CRC value
--           identical to the one received.
--
-- The contents of invalid MAC frames shall not be passed to the LLC or MAC Control sublayers. The
-- occurrence of invalid MAC frames may be communicated to network management.
--
-- IEEE Std 802.3-2012 clauses 4.2.4.2.1 and 4.2.4.2.2, verbatim:
--
-- 4.2.4.2.1 Framing
--
-- The CSMA/CD sublayer recognizes the boundaries of an incoming MAC frame by monitoring the
-- receiveDataValid signal provided by the Physical Layer. Two possible length errors can occur that indicate
-- ill-framed data: the MAC frame may be too long, or its length may not be an integer number of octets.
--
--      a)   Maximum Frame Size. The receiving CSMA/CD sublayer is not required to enforce the MAC frame
--           size limit, but it is allowed to truncate MAC frames longer than maxFrameSizeLimit octets (see
--           4.2.7.1). If optional layer management is implemented, such frames may be counted whether or not
--           they are truncated. They may also be reported as an implementation-dependent error.
--
--                                                      CAUTION
--      It is recommended that any implementation that truncates MAC frames should invalidate those frames as they
--      may have severely weakened error protection and may cause serious problems if forwarded to the MAC client.
--
--      b)   Integer Number of Octets in Frame. Since the format of a valid MAC frame specifies an integer
--           number of octets, only a collision or an error can produce a MAC frame with a length that is not an
--           integer multiple of 8 bits. Complete MAC frames (that is, not rejected as collision fragments; see
--           4.2.4.2.2) that do not contain an integer number of octets are truncated to the nearest octet boundary.
--           If frame check sequence validation detects an error in such a MAC frame, the status code alignmentError
--           is reported.
-- When a burst of MAC frames is received while operating in half duplex mode at an operating speed of
-- 1000 Mb/s, the individual MAC frames within the burst are delimited by sequences of interpacket fill
-- symbols, which are conveyed to the receiving MAC sublayer as extension bits. Once the collision filtering
-- requirements for a given MAC frame, as described in 4.2.4.2.2, have been satisfied, the receipt of an
-- extension bit can be used as an indication that all of the data bits of the MAC frame have been received.
--
-- 4.2.4.2.2 Collision filtering
--
-- In the absence of a collision, the shortest valid transmission in half duplex mode must be at least one
-- slotTime in length. Within a burst of frames, the first frame of a burst must be at least slotTime bits in length
-- in order to be accepted by the receiver, while subsequent frames within a burst must be at least
-- minFrameSize in length. Anything less is presumed to be a fragment resulting from a collision, and is
-- discarded by the receiver. In half duplex mode, occasional collisions are a normal part of the Media Access
-- management procedure. The discarding of such a fragment by a MAC is not reported as an error.
--
-- The shortest valid transmission in full duplex mode must be at least minFrameSize in length. While
-- collisions do not occur in full duplex mode MACs, a full duplex MAC nevertheless discards received frames
-- containing less than minFrameSize bits. The discarding of such a frame by a MAC is not reported as an
-- error.
--
-- IEEE Std 802.3-2012 clause 4.2.9, verbatim (the receive status codes,
-- ReceiveDataDecap, RemovePad and ReceiveLinkMgmt; the address
-- recognition it calls is quoted at `Link.Eth.Recognition` in
-- `LinkHostRules`). The ‡ marks are the standard's own:
--
-- The receiveDisabled status code (if layer management is implemented) indicates that the receiver is not
-- enabled. Successful reception is indicated by the status code receiveOK. The frameTooLong error code (if
-- layer management is implemented) indicates that the last frame received had a frameSize beyond the
-- maximum allowable frame size. The code frameCheckError indicates that the frame received was damaged
-- by a transmission error. The lengthError indicates that the lengthOrTypeParam value was both consistent
-- with a length interpretation of this field (i.e., its value was less than or equal to maxValidFrame), and
-- inconsistent with the frameSize of the received frame. The code alignmentError indicates that the frame
-- received was damaged, and that in addition, its length was not an integer number of octets. ReceiveStatus is
-- not mapped to any MAC client parameter by the service interface defined in 2.3.2. ReceiveStatus may be
-- used in an implementation dependent manner.
--
--      function ReceiveDataDecap: ReceiveStatus;
-- ‡      var status: ReceiveStatus; {Holds receive status information}
--     begin
-- ‡      with incomingFrame do
-- ‡         begin
-- ‡            view := fields;
-- ‡            receiveSucceeding := LayerMgmtRecognizeAddress(destinationField);
--              if receiveSucceeding then
--                  begin {Disassemble MAC frame}
--                     destinationParam := destinationField;
--                     sourceParam := sourceField;
--                     lengthOrTypeParam := lengthOrTypeField;
--                     dataParam := RemovePad(lengthOrTypeField, dataField);
--                     fcsParamValue := fcsField;
--                     fcsParamPresent := passReceiveFCSMode;
--                     exceedsMaxLength := ...; {Check to determine if received MAC frame size exceeds
--                                                  maxFrameSizeLimit.
--                                                  MAC implementations use maxFrameSizeLimit to
--                                                  determine if management counts the frame as too long.
--                                                  It is recommended that new implementations support
--                                                  maxFrameSizeLimit = maxEnvelopeFrameSize )
--                     if exceedsMaxLength then status := frameTooLong
--                     else if fcsField = CRC32(incomingFrame) and extensionOK then
-- ‡                          if validLength then status := receiveOK else status := lengthError
-- ‡                   else if excessBits = 0 or not extensionOK then status := frameCheckError
-- ‡                   else status := alignmentError;
-- ‡                   LayerMgmtReceiveCounters(status); {Update receive counters in 5.2.4.3}
--                     view := bits
--                  end {Disassemble MAC frame}
-- ‡         end; {With incomingFrame}
-- ‡      ReceiveDataDecap := status
--     end; {ReceiveDataDecap}
--
-- The function RemovePad strips any padding that was generated to meet the minFrameSize constraint, if
-- possible. When the MAC sublayer operates in the mode that enables passing of the frame check sequence
-- field of all received MAC frames to the MAC client (passReceiveFCSMode variable is true), it shall not
-- strip the padding and it shall leave the data field of the MAC frame intact. Length checking is provided for
-- Length interpretations of the Length/Type field. For Length/Type field values in the range between
-- maxBasicDataSize and minTypeValue, the behavior of the RemovePad function is unspecified:
--
--     function RemovePad(var lengthOrTypeParam: LengthOrTypeValue; dataParam: DataValue): DataValue;
--     begin
--        if lengthOrTypeParam ≥ minTypeValue then
--            begin
--               validLength := true; {Don’t perform length checking for Type interpretation}
--               RemovePad := dataParam
--            end
--         else if lengthOrTypeParam ≤ maxBasicDataSize then
--            begin
--                validLength := {For length interpretations of the Length/Type field, check to determine if value
--                                  represented by Length/Type field matches the received clientDataSize};
--                if validLength and not passReceiveFCSMode then
--                    RemovePad := {Truncate the dataParam (when present) to the value represented by the
--                                     lengthOrTypeParam (in octets) and return the result}
--                else RemovePad := dataParam
--            end
--      end; {RemovePad}
--
-- ReceiveLinkMgmt attempts repeatedly to receive the bits of a frame, discarding any fragments from
-- collisions by comparing them to the minimum valid frame size:
--
--      procedure ReceiveLinkMgmt;
--      begin
--         repeat
--            StartReceive;
--            while receiving do nothing; {Wait for frame to finish arriving}
--            excessBits := frameSize mod 8;
--            frameSize := frameSize – excessBits; {Truncate to octet boundary}
--            receiveSucceeding := receiveSucceeding and (frameSize ≥ minFrameSize)
--                                                   {Reject collision fragments}
--         until receiveSucceeding
--      end; {ReceiveLinkMgmt}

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

-- IEEE Std 802.3-2012 clause 3.2.8, verbatim:
--
-- 3.2.8 Pad field
--
-- A minimum MAC frame size is required for correct CSMA/CD protocol operation (see 4.2.3.3 and 4.4). If
-- necessary, a Pad field (in units of octets) is appended after the MAC Client Data field prior to calculating
-- and appending the FCS field. The size of the Pad, if any, is determined by the size of the MAC Client Data
-- field supplied by the MAC client and the minimum MAC frame size and address size MAC parameters (see
-- 4.4).
--
-- The length of the Pad field required for MAC Client Data that is clientDatasize/8 octets long is
-- max [0, minFrameSize – (clientDatasize + 2 × addressSize + 48)] bits.
--
-- IEEE Std 802.1Q-2014 annex G.2.1, verbatim:
--
-- G.2.1 Treatment of PAD fields in IEEE 802.3 frames
--
-- The minimum frame size constraint placed on IEEE 802.3/Ethernet frames requires frames to carry zero or
-- more pad octets following the MAC client data, in order to ensure that no frame of total length less than
-- 64 octets is transmitted on the medium. This requirement means that frames whose overall length would
-- otherwise be less than 64 octets in length have (64-len) octets of padding added after the MAC client data,
-- where len is the size of the frame before padding.
--
-- When tagged frames are transmitted by a Bridge on an IEEE 802.3 MAC, there are two permissible
-- approaches, as follows:
--   a)     Keep the minimum frame size generated by the Bridge equal to 64 octets. This implies that the
--          number of pad octets in a received untagged IEEE 802.3 frame would be reduced by up to 4 octets
--          when that frame was tagged;
--   b)     Adopt a minimum tagged frame length of 68 octets. This implies that the number of pad octets in a
--          received untagged IEEE 802.3 frame would not be adjusted when tagging such frames; equally, if
--          subsequently untagged, no pad adjustment would be necessary before transmission on IEEE 802.3/
--          Ethernet.
--
-- There is a similar choice to be made in end stations that generate tagged frames:
--   c)     In some existing implementations, the decision about whether pad octets are needed will be made at
--          a point where it is impractical to distinguish between tagged and untagged frames. In these cases, the
--          end station will use a minimum frame size of 64 octets for all frames;
--   d)     In other cases, the padding decision will be taken at a point before it is known whether the frame will
--          be transmitted tagged or untagged. In these cases, the end station will use a minimum tagged frame
--          size of 68 octets and a minimum of 64 octets for untagged frames.
--
-- These approaches are all consistent with the IEEE 802.3 frame specification.
--
-- The implication is that, for correct operation on IEEE 802.3/Ethernet, all devices have to be capable of
-- correctly handling tagged frames of less than 68 octets in length (G.2.3).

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

-- RFC 1122 section 2.3.3, verbatim:
--
--       2.3.3  Ethernet and IEEE 802 Encapsulation
--
--          The IP encapsulation for Ethernets is described in RFC-894
--          [LINK:3], while RFC-1042 [LINK:4] describes the IP
--          encapsulation for IEEE 802 networks.  RFC-1042 elaborates and
--          replaces the discussion in Section 3.4 of [INTRO:2].
--
--          Every Internet host connected to a 10Mbps Ethernet cable:
--
--          o    MUST be able to send and receive packets using RFC-894
--               encapsulation;
--
--          o    SHOULD be able to receive RFC-1042 packets, intermixed
--               with RFC-894 packets; and
--
--          o    MAY be able to send packets using RFC-1042 encapsulation.
--
--          An Internet host that implements sending both the RFC-894 and
--          the RFC-1042 encapsulations MUST provide a configuration switch
--          to select which is sent, and this switch MUST default to RFC-
--          894.
--
--          Note that the standard IP encapsulation in RFC-1042 does not
--          use the protocol id value (K1=6) that IEEE reserved for IP;
--          instead, it uses a value (K1=170) that implies an extension
--          (the "SNAP") which can be used to hold the Ether-Type field.
--          An Internet system MUST NOT send 802 packets using K1=6.
--
--          Address translation from Internet addresses to link-layer
--          addresses on Ethernet and IEEE 802 networks MUST be managed by
--          the Address Resolution Protocol (ARP).
--
--          The MTU for an Ethernet is 1500 and for 802.3 is 1492.
--
--          DISCUSSION:
--               The IEEE 802.3 specification provides for operation over a
--               10Mbps Ethernet cable, in which case Ethernet and IEEE
--               802.3 frames can be physically intermixed.  A receiver can
--               distinguish Ethernet and 802.3 frames by the value of the
--               802.3 Length field; this two-octet field coincides in the
--               header with the Ether-Type field of an Ethernet frame.  In
--               particular, the 802.3 Length field must be less than or
--               equal to 1500, while all valid Ether-Type values are
--               greater than 1500.
--
--               Another compatibility problem arises with link-layer
--               broadcasts.  A broadcast sent with one framing will not be
--               seen by hosts that can receive only the other framing.
--
--               The provisions of this section were designed to provide
--               direct interoperation between 894-capable and 1042-capable
--               systems on the same cable, to the maximum extent possible.
--               It is intended to support the present situation where
--               894-only systems predominate, while providing an easy
--               transition to a possible future in which 1042-capable
--               systems become common.
--
--               Note that 894-only systems cannot interoperate directly
--               with 1042-only systems.  If the two system types are set
--               up as two different logical networks on the same cable,
--               they can communicate only through an IP gateway.
--               Furthermore, it is not useful or even possible for a
--               dual-format host to discover automatically which format to
--               send, because of the problem of link-layer broadcasts.
--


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
assigned global SAP value for SNAP [6].  The 24-bit Organization Code in the
SNAP is zero, and the remaining 16 bits are the EtherType" (RFC 1042,
Frame Format). `none` when the data does not start with those headers. -/
def snapClient (llc : Bytes) : Option (Nat × Bytes) :=
  if 8 ≤ llc.length ∧ llc.take 6 = [170, 170, 3, 0, 0, 0] then
    some (be16At llc 6, llc.drop 8)
  else none

/-- The client protocol and data of a received frame, in either
encapsulation a host on an Ethernet reads. "Every Internet host connected
to a 10Mbps Ethernet cable:
o    MUST be able to send and receive packets using RFC-894 encapsulation;
o    SHOULD be able to receive RFC-1042 packets, intermixed with RFC-894 packets"
(RFC 1122 section 2.3.3). A type frame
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

-- IEEE Std 802.3-2012 clause 3.2.9, verbatim:
--
-- 3.2.9 Frame Check Sequence (FCS) field
--
-- A cyclic redundancy check (CRC) is used by the transmit and receive algorithms to generate a CRC value
-- for the FCS field. The FCS field contains a 4-octet (32-bit) CRC value. This value is computed as a function
-- of the contents of the protected fields of the MAC frame: the Destination Address, Source Address, Length/
-- Type field, MAC Client Data, and Pad (that is, all fields except FCS). The encoding is defined by the
-- following generating polynomial.
--
--    G(x) = x^32 + x^26 + x^23 + x^22 + x^16 + x^12 + x^11 + x^10 + x^8 + x^7 + x^5 + x^4 + x^2 + x + 1
--
-- Mathematically, the CRC value corresponding to a given MAC frame is defined by the following procedure:
--
--    a)    The first 32 bits of the frame are complemented.
--    b)    The n bits of the protected fields are then considered to be the coefficients of a polynomial M(x) of
--          degree n – 1. (The first bit of the Destination Address field corresponds to the x^(n–1) term and the last
--          bit of the MAC Client Data field (or Pad field if present) corresponds to the x^0 term.)
--    c)    M(x) is multiplied by x^32 and divided by G(x), producing a remainder R(x) of degree ≤ 31.
--    d)    The coefficients of R(x) are considered to be a 32-bit sequence.
--    e)    The bit sequence is complemented and the result is the CRC.
--
-- The 32 bits of the CRC value are placed in the FCS field so that the x^31 term is the left-most bit of the first
-- octet, and the x^0 term is the right most bit of the last octet. (The bits of the CRC are thus transmitted in the
-- order x^31, x^30,…, x^1, x^0.) See Hammond, et al. [B36].
--
-- (The printed standard sets exponents as superscripts; they are written
-- here with ^.)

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

-- The IEEE text `header`, `padLengthOk`, `Encodes`, `EncodesFor` and
-- `EncodesAtPort` state is quoted verbatim above: IEEE Std 802.3-2012
-- clauses 3.1.1, 3.2.3, 3.2.6, 3.2.7 and 3.2.8, and IEEE Std 802.1Q-2014
-- clauses 6.9.3, 9.2 to 9.6 (with table 9-2) and annex G.2.1.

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

-- RFC 894, Frame Format and Address Mappings, verbatim:
--
-- Frame Format
--
--    IP datagrams are transmitted in standard Ethernet frames.  The type
--    field of the Ethernet frame must contain the value hexadecimal 0800.
--    The data field contains the IP header followed immediately by the IP
--    data.
--
--    The minimum length of the data field of a packet sent over an
--    Ethernet is 46 octets.  If necessary, the data field should be padded
--    (with octets of zero) to meet the Ethernet minimum frame size.  This
--    padding is not part of the IP packet and is not included in the total
--    length field of the IP header.
--
--    The minimum length of the data field of a packet sent over an
--    Ethernet is 1500 octets, thus the maximum length of an IP datagram
--    sent over an Ethernet is 1500 octets.  Implementations are encouraged
--    to support full-length packets.  Gateway implementations MUST be
--    prepared to accept full-length packets and fragment them if
--    necessary.  If a system cannot receive full-length packets, it should
--    take steps to discourage others from sending them, such as using the
--    TCP Maximum Segment Size option [4].
--
--    Note:  Datagrams on the Ethernet may be longer than the general
--    Internet default maximum packet size of 576 octets.  Hosts connected
--    to an Ethernet should keep this in mind when sending datagrams to
--    hosts not on the same Ethernet.  It may be appropriate to send
--    smaller datagrams to avoid unnecessary fragmentation at intermediate
--    gateways.  Please see [4] for further information on this point.
--
-- Address Mappings
--
--    The mapping of 32-bit Internet addresses to 48-bit Ethernet addresses
--    can be done several ways.  A static table could be used, or a dynamic
--    discovery procedure could be used.
--
--    Static Table
--
--       Each host could be provided with a table of all other hosts on the
--       local network with both their Ethernet and Internet addresses.
--
--    Dynamic Discovery
--
--       Mappings between 32-bit Internet addresses and 48-bit Ethernet
--       addresses could be accomplished through the Address Resolution
--       Protocol (ARP) [5].  Internet addresses are assigned arbitrarily
--       on some Internet network.  Each host's implementation must know
--       its own Internet address and respond to Ethernet Address
--       Resolution packets appropriately.  It should also use ARP to
--       translate Internet addresses to Ethernet addresses when needed.
--
--    Broadcast Address
--
--       The broadcast Internet address (the address on that network with a
--       host part of all binary ones) should be mapped to the broadcast
--       Ethernet address (of all binary ones, FF-FF-FF-FF-FF-FF hex).
--
--    The use of the ARP dynamic discovery procedure is strongly
--    recommended.
--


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

-- RFC 826, Packet format, verbatim:
--
-- Packet format:
-- --------------
--
-- To communicate mappings from <protocol, address> pairs to 48.bit
-- Ethernet addresses, a packet format that embodies the Address
-- Resolution protocol is needed.  The format of the packet follows.
--
--     Ethernet transmission layer (not necessarily accessible to
-- 	 the user):
-- 	48.bit: Ethernet address of destination
-- 	48.bit: Ethernet address of sender
-- 	16.bit: Protocol type = ether_type$ADDRESS_RESOLUTION
--     Ethernet packet data:
-- 	16.bit: (ar$hrd) Hardware address space (e.g., Ethernet,
-- 			 Packet Radio Net.)
-- 	16.bit: (ar$pro) Protocol address space.  For Ethernet
-- 			 hardware, this is from the set of type
-- 			 fields ether_typ$<protocol>.
-- 	 8.bit: (ar$hln) byte length of each hardware address
-- 	 8.bit: (ar$pln) byte length of each protocol address
-- 	16.bit: (ar$op)  opcode (ares_op$REQUEST | ares_op$REPLY)
-- 	nbytes: (ar$sha) Hardware address of sender of this
-- 			 packet, n from the ar$hln field.
-- 	mbytes: (ar$spa) Protocol address of sender of this
-- 			 packet, m from the ar$pln field.
-- 	nbytes: (ar$tha) Hardware address of target of this
-- 			 packet (if known).
-- 	mbytes: (ar$tpa) Protocol address of target.
--

-- RFC 826, Related issue, verbatim:
--
-- Related issue:
-- ---------------
--
-- It may be desirable to have table aging and/or timeouts.  The
-- implementation of these is outside the scope of this protocol.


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
address generation and the reply put in ar$sha. The frame carries no
IEEE 802.1Q tag: the station is one untagged interface (as its IPv4 frames,
`Eth.SendsIpv4`), and a reply goes out on the hardware the request came in
on, not on a VLAN the log picks.

RFC 826, Packet Reception, verbatim:

	Send the packet to the (new) target hardware address on
	    the same hardware on which the request was received. -/
def EthFrameFor (src : Bytes) (p : Packet) (toHw : Option Bytes) (r : Eth.Request) : Prop :=
  r.src.toList = src ∧ r.body = .typed Eth.etherTypeArp (bytes p)
  ∧ (match toHw with
     | none => r.dst = Eth.broadcast
     | some hw => r.dst.toList = hw)
  ∧ r.tag = none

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
-- RFC 4291 section 2.5.2, verbatim:
--
-- 2.5.2.  The Unspecified Address
--
--    The address 0:0:0:0:0:0:0:0 is called the unspecified address.  It
--    must never be assigned to any node.  It indicates the absence of an
--    address.  One example of its use is in the Source Address field of
--    any IPv6 packets sent by an initializing host before it has learned
--    its own address.
--
--    The unspecified address must not be used as the destination address
--    of IPv6 packets or in IPv6 Routing headers.  An IPv6 packet with a
--    source address of unspecified must never be forwarded by an IPv6
--    router.
--

-- RFC 4291 section 2.5.6, verbatim:
--
-- 2.5.6.  Link-Local IPv6 Unicast Addresses
--
--    Link-Local addresses are for use on a single link.  Link-Local
--    addresses have the following format:
--
--    |   10     |
--    |  bits    |         54 bits         |          64 bits           |
--    +----------+-------------------------+----------------------------+
--    |1111111010|           0             |       interface ID         |
--    +----------+-------------------------+----------------------------+
--
--    Link-Local addresses are designed to be used for addressing on a
--    single link for purposes such as automatic address configuration,
--    neighbor discovery, or when no routers are present.
--
--    Routers must not forward any packets with Link-Local source or
--    destination addresses to other links.
--

-- RFC 4291 sections 2.7 and 2.7.1, verbatim:
--
-- 2.7.  Multicast Addresses
--
--    An IPv6 multicast address is an identifier for a group of interfaces
--    (typically on different nodes).  An interface may belong to any
--    number of multicast groups.  Multicast addresses have the following
--    format:
--
--    |   8    |  4 |  4 |                  112 bits                   |
--    +------ -+----+----+---------------------------------------------+
--    |11111111|flgs|scop|                  group ID                   |
--    +--------+----+----+---------------------------------------------+
--
--       binary 11111111 at the start of the address identifies the address
--       as being a multicast address.
--
--                                     +-+-+-+-+
--       flgs is a set of 4 flags:     |0|R|P|T|
--                                     +-+-+-+-+
--
--          The high-order flag is reserved, and must be initialized to 0.
--
--          T = 0 indicates a permanently-assigned ("well-known") multicast
--          address, assigned by the Internet Assigned Numbers Authority
--          (IANA).
--
--          T = 1 indicates a non-permanently-assigned ("transient" or
--          "dynamically" assigned) multicast address.
--
--          The P flag's definition and usage can be found in [RFC3306].
--
--          The R flag's definition and usage can be found in [RFC3956].
--
--       scop is a 4-bit multicast scope value used to limit the scope of
--       the multicast group.  The values are as follows:
--
--          0  reserved
--          1  Interface-Local scope
--          2  Link-Local scope
--          3  reserved
--          4  Admin-Local scope
--          5  Site-Local scope
--          6  (unassigned)
--          7  (unassigned)
--          8  Organization-Local scope
--          9  (unassigned)
--          A  (unassigned)
--          B  (unassigned)
--          C  (unassigned)
--          D  (unassigned)
--          E  Global scope
--          F  reserved
--
--          Interface-Local scope spans only a single interface on a node
--          and is useful only for loopback transmission of multicast.
--
--          Link-Local multicast scope spans the same topological region as
--          the corresponding unicast scope.
--
--          Admin-Local scope is the smallest scope that must be
--          administratively configured, i.e., not automatically derived
--          from physical connectivity or other, non-multicast-related
--          configuration.
--
--          Site-Local scope is intended to span a single site.
--
--          Organization-Local scope is intended to span multiple sites
--          belonging to a single organization.
--
--          scopes labeled "(unassigned)" are available for administrators
--          to define additional multicast regions.
--
--       group ID identifies the multicast group, either permanent or
--       transient, within the given scope.  Additional definitions of the
--       multicast group ID field structure are provided in [RFC3306].
--
--    The "meaning" of a permanently-assigned multicast address is
--    independent of the scope value.  For example, if the "NTP servers
--    group" is assigned a permanent multicast address with a group ID of
--    101 (hex), then
--
--       FF01:0:0:0:0:0:0:101 means all NTP servers on the same interface
--       (i.e., the same node) as the sender.
--
--       FF02:0:0:0:0:0:0:101 means all NTP servers on the same link as the
--       sender.
--
--       FF05:0:0:0:0:0:0:101 means all NTP servers in the same site as the
--       sender.
--
--       FF0E:0:0:0:0:0:0:101 means all NTP servers in the Internet.
--
--    Non-permanently-assigned multicast addresses are meaningful only
--    within a given scope.  For example, a group identified by the non-
--    permanent, site-local multicast address FF15:0:0:0:0:0:0:101 at one
--    site bears no relationship to a group using the same address at a
--    different site, nor to a non-permanent group using the same group ID
--    with a different scope, nor to a permanent group with the same group
--    ID.
--
--    Multicast addresses must not be used as source addresses in IPv6
--    packets or appear in any Routing header.
--
--    Routers must not forward any multicast packets beyond of the scope
--    indicated by the scop field in the destination multicast address.
--
--    Nodes must not originate a packet to a multicast address whose scop
--    field contains the reserved value 0; if such a packet is received, it
--    must be silently dropped.  Nodes should not originate a packet to a
--    multicast address whose scop field contains the reserved value F; if
--    such a packet is sent or received, it must be treated the same as
--    packets destined to a global (scop E) multicast address.
--
-- 2.7.1.  Pre-Defined Multicast Addresses
--
--    The following well-known multicast addresses are pre-defined.  The
--    group IDs defined in this section are defined for explicit scope
--    values.
--
--    Use of these group IDs for any other scope values, with the T flag
--    equal to 0, is not allowed.
--
--       Reserved Multicast Addresses:   FF00:0:0:0:0:0:0:0
--                                       FF01:0:0:0:0:0:0:0
--                                       FF02:0:0:0:0:0:0:0
--                                       FF03:0:0:0:0:0:0:0
--                                       FF04:0:0:0:0:0:0:0
--                                       FF05:0:0:0:0:0:0:0
--                                       FF06:0:0:0:0:0:0:0
--                                       FF07:0:0:0:0:0:0:0
--                                       FF08:0:0:0:0:0:0:0
--                                       FF09:0:0:0:0:0:0:0
--                                       FF0A:0:0:0:0:0:0:0
--                                       FF0B:0:0:0:0:0:0:0
--                                       FF0C:0:0:0:0:0:0:0
--                                       FF0D:0:0:0:0:0:0:0
--                                       FF0E:0:0:0:0:0:0:0
--                                       FF0F:0:0:0:0:0:0:0
--
--    The above multicast addresses are reserved and shall never be
--    assigned to any multicast group.
--
--       All Nodes Addresses:    FF01:0:0:0:0:0:0:1
--                               FF02:0:0:0:0:0:0:1
--
--    The above multicast addresses identify the group of all IPv6 nodes,
--    within scope 1 (interface-local) or 2 (link-local).
--
--       All Routers Addresses:   FF01:0:0:0:0:0:0:2
--                                FF02:0:0:0:0:0:0:2
--                                FF05:0:0:0:0:0:0:2
--
--    The above multicast addresses identify the group of all IPv6 routers,
--    within scope 1 (interface-local), 2 (link-local), or 5 (site-local).
--
--       Solicited-Node Address:  FF02:0:0:0:0:1:FFXX:XXXX
--
--    Solicited-Node multicast address are computed as a function of a
--    node's unicast and anycast addresses.  A Solicited-Node multicast
--    address is formed by taking the low-order 24 bits of an address
--    (unicast or anycast) and appending those bits to the prefix
--    FF02:0:0:0:0:1:FF00::/104 resulting in a multicast address in the
--    range
--
--          FF02:0:0:0:0:1:FF00:0000
--
--    to
--
--          FF02:0:0:0:0:1:FFFF:FFFF
--
--    For example, the Solicited-Node multicast address corresponding to
--    the IPv6 address 4037::01:800:200E:8C6C is FF02::1:FF0E:8C6C.  IPv6
--    addresses that differ only in the high-order bits (e.g., due to
--    multiple high-order prefixes associated with different aggregations)
--    will map to the same Solicited-Node address, thereby reducing the
--    number of multicast addresses a node must join.
--
--    A node is required to compute and join (on the appropriate interface)
--    the associated Solicited-Node multicast addresses for all unicast and
--    anycast addresses that have been configured for the node's interfaces
--    (manually or automatically).
--



/-- An IPv6 address. -/
abbrev Ip6 := Vector UInt8 16

/-- The sixteen octets at index `i`. -/
def ip6At (b : Bytes) (i : Nat) : Ip6 := Vector.ofFn fun j => b.getD (i + j.val) 0

-- RFC 4291 sections 2.5.2 and 2.5.3, verbatim:
--
-- 2.5.2.  The Unspecified Address
--
--    The address 0:0:0:0:0:0:0:0 is called the unspecified address.  It
--    must never be assigned to any node.  It indicates the absence of an
--    address.  One example of its use is in the Source Address field of
--    any IPv6 packets sent by an initializing host before it has learned
--    its own address.
--
--    The unspecified address must not be used as the destination address
--    of IPv6 packets or in IPv6 Routing headers.  An IPv6 packet with a
--    source address of unspecified must never be forwarded by an IPv6
--    router.
--
-- 2.5.3.  The Loopback Address
--
--    The unicast address 0:0:0:0:0:0:0:1 is called the loopback address.
--    It may be used by a node to send an IPv6 packet to itself.  It must
--    not be assigned to any physical interface.  It is treated as having
--    Link-Local scope, and may be thought of as the Link-Local unicast
--    address of a virtual interface (typically called the "loopback
--    interface") to an imaginary link that goes nowhere.
--
--    The loopback address must not be used as the source address in IPv6
--    packets that are sent outside of a single node.  An IPv6 packet with
--    a destination address of loopback must never be sent outside of a
--    single node and must never be forwarded by an IPv6 router.  A packet
--    received on an interface with a destination address of loopback must
--    be dropped.

/-- The unspecified address :: (RFC 4291 section 2.5.2). -/
def isUnspecified (a : Ip6) : Bool := a.toList.all (· == 0)

/-- The loopback address ::1 (RFC 4291 section 2.5.3). -/
def loopback : Ip6 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Whether `a` is the loopback address ::1 (RFC 4291 section 2.5.3). -/
def isLoopback (a : Ip6) : Bool := a == loopback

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

-- RFC 4861 sections 4.6 to 4.6.4, verbatim:
--
-- 4.6.  Option Formats
--
--    Neighbor Discovery messages include zero or more options, some of
--    which may appear multiple times in the same message.  Options should
--    be padded when necessary to ensure that they end on their natural
--    64-bit boundaries.  All options are of the form:
--
--         0                   1                   2                   3
--         0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
--        +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--        |     Type      |    Length     |              ...              |
--        +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--        ~                              ...                              ~
--        +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--
--    Fields:
--
--       Type           8-bit identifier of the type of option.  The
--                      options defined in this document are:
--
--                            Option Name                             Type
--
--                         Source Link-Layer Address                    1
--                         Target Link-Layer Address                    2
--                         Prefix Information                           3
--                         Redirected Header                            4
--                         MTU                                          5
--
--       Length         8-bit unsigned integer.  The length of the option
--                      (including the type and length fields) in units of
--                      8 octets.  The value 0 is invalid.  Nodes MUST
--                      silently discard an ND packet that contains an
--                      option with length zero.
--
-- 4.6.1.  Source/Target Link-layer Address
--
--       0                   1                   2                   3
--       0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--      |     Type      |    Length     |    Link-Layer Address ...
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--
--    Fields:
--
--       Type
--                      1 for Source Link-layer Address
--                      2 for Target Link-layer Address
--
--       Length         The length of the option (including the type and
--                      length fields) in units of 8 octets.  For example,
--                      the length for IEEE 802 addresses is 1
--                      [IPv6-ETHER].
--
--       Link-Layer Address
--                      The variable length link-layer address.
--
--                      The content and format of this field (including
--                      byte and bit ordering) is expected to be specified
--                      in specific documents that describe how IPv6
--                      operates over different link layers.  For instance,
--                      [IPv6-ETHER].
--
--    Description
--                      The Source Link-Layer Address option contains the
--                      link-layer address of the sender of the packet.  It
--                      is used in the Neighbor Solicitation, Router
--                      Solicitation, and Router Advertisement packets.
--
--                      The Target Link-Layer Address option contains the
--                      link-layer address of the target.  It is used in
--                      Neighbor Advertisement and Redirect packets.
--
--                      These options MUST be silently ignored for other
--                      Neighbor Discovery messages.
--
-- 4.6.2.  Prefix Information
--
--        0                   1                   2                   3
--        0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |     Type      |    Length     | Prefix Length |L|A| Reserved1 |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |                         Valid Lifetime                        |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |                       Preferred Lifetime                      |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |                           Reserved2                           |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |                                                               |
--       +                                                               +
--       |                                                               |
--       +                            Prefix                             +
--       |                                                               |
--       +                                                               +
--       |                                                               |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--
--    Fields:
--
--       Type           3
--
--       Length         4
--
--       Prefix Length  8-bit unsigned integer.  The number of leading bits
--                      in the Prefix that are valid.  The value ranges
--                      from 0 to 128.  The prefix length field provides
--                      necessary information for on-link determination
--                      (when combined with the L flag in the prefix
--                      information option).  It also assists with address
--                      autoconfiguration as specified in [ADDRCONF], for
--                      which there may be more restrictions on the prefix
--                      length.
--
--       L              1-bit on-link flag.  When set, indicates that this
--                      prefix can be used for on-link determination.  When
--                      not set the advertisement makes no statement about
--                      on-link or off-link properties of the prefix.  In
--                      other words, if the L flag is not set a host MUST
--                      NOT conclude that an address derived from the
--                      prefix is off-link.  That is, it MUST NOT update a
--                      previous indication that the address is on-link.
--
--       A              1-bit autonomous address-configuration flag.  When
--                      set indicates that this prefix can be used for
--                      stateless address configuration as specified in
--                      [ADDRCONF].
--
--       Reserved1      6-bit unused field.  It MUST be initialized to zero
--                      by the sender and MUST be ignored by the receiver.
--
--       Valid Lifetime
--                      32-bit unsigned integer.  The length of time in
--                      seconds (relative to the time the packet is sent)
--                      that the prefix is valid for the purpose of on-link
--                      determination.  A value of all one bits
--                      (0xffffffff) represents infinity.  The Valid
--                      Lifetime is also used by [ADDRCONF].
--
--       Preferred Lifetime
--                      32-bit unsigned integer.  The length of time in
--                      seconds (relative to the time the packet is sent)
--                      that addresses generated from the prefix via
--                      stateless address autoconfiguration remain
--                      preferred [ADDRCONF].  A value of all one bits
--                      (0xffffffff) represents infinity.  See [ADDRCONF].
--
--                      Note that the value of this field MUST NOT exceed
--                      the Valid Lifetime field to avoid preferring
--                      addresses that are no longer valid.
--
--       Reserved2      This field is unused.  It MUST be initialized to
--                      zero by the sender and MUST be ignored by the
--                      receiver.
--
--       Prefix         An IP address or a prefix of an IP address.  The
--                      Prefix Length field contains the number of valid
--                      leading bits in the prefix.  The bits in the prefix
--                      after the prefix length are reserved and MUST be
--                      initialized to zero by the sender and ignored by
--                      the receiver.  A router SHOULD NOT send a prefix
--                      option for the link-local prefix and a host SHOULD
--                      ignore such a prefix option.
--
--    Description
--                      The Prefix Information option provide hosts with
--                      on-link prefixes and prefixes for Address
--                      Autoconfiguration.  The Prefix Information option
--                      appears in Router Advertisement packets and MUST be
--                      silently ignored for other messages.
--
-- 4.6.3.  Redirected Header
--
--        0                   1                   2                   3
--        0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |     Type      |    Length     |            Reserved           |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |                           Reserved                            |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |                                                               |
--       ~                       IP header + data                        ~
--       |                                                               |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--
--    Fields:
--
--       Type           4
--
--       Length         The length of the option in units of 8 octets.
--
--       Reserved       These fields are unused.  They MUST be initialized
--                      to zero by the sender and MUST be ignored by the
--                      receiver.
--
--       IP header + data
--                      The original packet truncated to ensure that the
--                      size of the redirect message does not exceed the
--                      minimum MTU required to support IPv6 as specified
--                      in [IPv6].
--
--    Description
--                      The Redirected Header option is used in Redirect
--                      messages and contains all or part of the packet
--                      that is being redirected.
--
--                      This option MUST be silently ignored for other
--                      Neighbor Discovery messages.
--
-- 4.6.4.  MTU
--
--        0                   1                   2                   3
--        0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |     Type      |    Length     |           Reserved            |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |                              MTU                              |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--
--    Fields:
--
--       Type           5
--
--       Length         1
--
--       Reserved       This field is unused.  It MUST be initialized to
--                      zero by the sender and MUST be ignored by the
--                      receiver.
--
--       MTU            32-bit unsigned integer.  The recommended MTU for
--                      the link.
--
--    Description
--                      The MTU option is used in Router Advertisement
--                      messages to ensure that all nodes on a link use the
--                      same MTU value in those cases where the link MTU is
--                      not well known.
--
--                      This option MUST be silently ignored for other
--                      Neighbor Discovery messages.
--
--                      In configurations in which heterogeneous
--                      technologies are bridged together, the maximum
--                      supported MTU may differ from one segment to
--                      another.  If the bridges do not generate ICMP
--                      Packet Too Big messages, communicating nodes will
--                      be unable to use Path MTU to dynamically determine
--                      the appropriate MTU on a per-neighbor basis.  In
--                      such cases, routers can be configured to use the
--                      MTU option to specify the maximum MTU value that is
--                      supported by all segments.
--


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
This is a traversal measure of this scanner. -/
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

-- RFC 4861 sections 4 to 4.5, verbatim:
--
-- 4.  Message Formats
--
--    This section introduces message formats for all messages used in this
--    specification.
--
-- 4.1.  Router Solicitation Message Format
--
--    Hosts send Router Solicitations in order to prompt routers to
--    generate Router Advertisements quickly.
--
--       0                   1                   2                   3
--       0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--      |     Type      |     Code      |          Checksum             |
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--      |                            Reserved                           |
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--      |   Options ...
--      +-+-+-+-+-+-+-+-+-+-+-+-
--
--    IP Fields:
--
--       Source Address
--                      An IP address assigned to the sending interface, or
--                      the unspecified address if no address is assigned
--                      to the sending interface.
--
--       Destination Address
--                      Typically the all-routers multicast address.
--
--       Hop Limit      255
--
--    ICMP Fields:
--
--       Type           133
--
--       Code           0
--
--       Checksum       The ICMP checksum.  See [ICMPv6].
--
--       Reserved       This field is unused.  It MUST be initialized to
--                      zero by the sender and MUST be ignored by the
--                      receiver.
--    Valid Options:
--
--       Source link-layer address The link-layer address of the sender, if
--                      known.  MUST NOT be included if the Source Address
--                      is the unspecified address.  Otherwise, it SHOULD
--                      be included on link layers that have addresses.
--
--       Future versions of this protocol may define new option types.
--       Receivers MUST silently ignore any options they do not recognize
--       and continue processing the message.
--
-- 4.2.  Router Advertisement Message Format
--
--    Routers send out Router Advertisement messages periodically, or in
--    response to Router Solicitations.
--
--       0                   1                   2                   3
--       0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--      |     Type      |     Code      |          Checksum             |
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--      | Cur Hop Limit |M|O|  Reserved |       Router Lifetime         |
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--      |                         Reachable Time                        |
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--      |                          Retrans Timer                        |
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--      |   Options ...
--      +-+-+-+-+-+-+-+-+-+-+-+-
--
--    IP Fields:
--
--       Source Address
--                      MUST be the link-local address assigned to the
--                      interface from which this message is sent.
--
--       Destination Address
--                      Typically the Source Address of an invoking Router
--                      Solicitation or the all-nodes multicast address.
--
--       Hop Limit      255
--
--    ICMP Fields:
--
--       Type           134
--
--       Code           0
--
--       Checksum       The ICMP checksum.  See [ICMPv6].
--
--       Cur Hop Limit  8-bit unsigned integer.  The default value that
--                      should be placed in the Hop Count field of the IP
--                      header for outgoing IP packets.  A value of zero
--                      means unspecified (by this router).
--
--       M              1-bit "Managed address configuration" flag.  When
--                      set, it indicates that addresses are available via
--                      Dynamic Host Configuration Protocol [DHCPv6].
--
--                      If the M flag is set, the O flag is redundant and
--                      can be ignored because DHCPv6 will return all
--                      available configuration information.
--
--       O              1-bit "Other configuration" flag.  When set, it
--                      indicates that other configuration information is
--                      available via DHCPv6.  Examples of such information
--                      are DNS-related information or information on other
--                      servers within the network.
--
--         Note: If neither M nor O flags are set, this indicates that no
--         information is available via DHCPv6.
--
--       Reserved       A 6-bit unused field.  It MUST be initialized to
--                      zero by the sender and MUST be ignored by the
--                      receiver.
--
--       Router Lifetime
--                      16-bit unsigned integer.  The lifetime associated
--                      with the default router in units of seconds.  The
--                      field can contain values up to 65535 and receivers
--                      should handle any value, while the sending rules in
--                      Section 6 limit the lifetime to 9000 seconds.  A
--                      Lifetime of 0 indicates that the router is not a
--                      default router and SHOULD NOT appear on the default
--
--                      router list.  The Router Lifetime applies only to
--                      the router's usefulness as a default router; it
--                      does not apply to information contained in other
--                      message fields or options.  Options that need time
--                      limits for their information include their own
--                      lifetime fields.
--
--       Reachable Time 32-bit unsigned integer.  The time, in
--                      milliseconds, that a node assumes a neighbor is
--                      reachable after having received a reachability
--                      confirmation.  Used by the Neighbor Unreachability
--                      Detection algorithm (see Section 7.3).  A value of
--                      zero means unspecified (by this router).
--
--       Retrans Timer  32-bit unsigned integer.  The time, in
--                      milliseconds, between retransmitted Neighbor
--                      Solicitation messages.  Used by address resolution
--                      and the Neighbor Unreachability Detection algorithm
--                      (see Sections 7.2 and 7.3).  A value of zero means
--                      unspecified (by this router).
--
--    Possible options:
--
--       Source link-layer address
--                      The link-layer address of the interface from which
--                      the Router Advertisement is sent.  Only used on
--                      link layers that have addresses.  A router MAY omit
--                      this option in order to enable inbound load sharing
--                      across multiple link-layer addresses.
--
--       MTU            SHOULD be sent on links that have a variable MTU
--                      (as specified in the document that describes how to
--                      run IP over the particular link type).  MAY be sent
--                      on other links.
--
--       Prefix Information
--                      These options specify the prefixes that are on-link
--                      and/or are used for stateless address
--                      autoconfiguration.  A router SHOULD include all its
--                      on-link prefixes (except the link-local prefix) so
--                      that multihomed hosts have complete prefix
--                      information about on-link destinations for the
--                      links to which they attach.  If complete
--                      information is lacking, a host with multiple
--                      interfaces may not be able to choose the correct
--                      outgoing interface when sending traffic to its
--                      neighbors.
--
--       Future versions of this protocol may define new option types.
--       Receivers MUST silently ignore any options they do not recognize
--       and continue processing the message.
--
-- 4.3.  Neighbor Solicitation Message Format
--
--    Nodes send Neighbor Solicitations to request the link-layer address
--    of a target node while also providing their own link-layer address to
--    the target.  Neighbor Solicitations are multicast when the node needs
--    to resolve an address and unicast when the node seeks to verify the
--    reachability of a neighbor.
--
--       0                   1                   2                   3
--       0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--      |     Type      |     Code      |          Checksum             |
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--      |                           Reserved                            |
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--      |                                                               |
--      +                                                               +
--      |                                                               |
--      +                       Target Address                          +
--      |                                                               |
--      +                                                               +
--      |                                                               |
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--      |   Options ...
--      +-+-+-+-+-+-+-+-+-+-+-+-
--
--     IP Fields:
--
--       Source Address
--                      Either an address assigned to the interface from
--                      which this message is sent or (if Duplicate Address
--                      Detection is in progress [ADDRCONF]) the
--                      unspecified address.
--       Destination Address
--                      Either the solicited-node multicast address
--                      corresponding to the target address, or the target
--                      address.
--       Hop Limit      255
--
--    ICMP Fields:
--
--       Type           135
--
--       Code           0
--
--       Checksum       The ICMP checksum.  See [ICMPv6].
--
--       Reserved       This field is unused.  It MUST be initialized to
--                      zero by the sender and MUST be ignored by the
--                      receiver.
--
--       Target Address The IP address of the target of the solicitation.
--                      It MUST NOT be a multicast address.
--
--    Possible options:
--
--       Source link-layer address
--                      The link-layer address for the sender.  MUST NOT be
--                      included when the source IP address is the
--                      unspecified address.  Otherwise, on link layers
--                      that have addresses this option MUST be included in
--                      multicast solicitations and SHOULD be included in
--                      unicast solicitations.
--
--       Future versions of this protocol may define new option types.
--       Receivers MUST silently ignore any options they do not recognize
--       and continue processing the message.
--
-- 4.4.  Neighbor Advertisement Message Format
--
--    A node sends Neighbor Advertisements in response to Neighbor
--    Solicitations and sends unsolicited Neighbor Advertisements in order
--    to (unreliably) propagate new information quickly.
--
--        0                   1                   2                   3
--        0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |     Type      |     Code      |          Checksum             |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |R|S|O|                     Reserved                            |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |                                                               |
--       +                                                               +
--       |                                                               |
--       +                       Target Address                          +
--       |                                                               |
--       +                                                               +
--       |                                                               |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |   Options ...
--       +-+-+-+-+-+-+-+-+-+-+-+-
--
--    IP Fields:
--
--       Source Address
--                      An address assigned to the interface from which the
--                      advertisement is sent.
--       Destination Address
--                      For solicited advertisements, the Source Address of
--                      an invoking Neighbor Solicitation or, if the
--                      solicitation's Source Address is the unspecified
--                      address, the all-nodes multicast address.
--
--                      For unsolicited advertisements typically the all-
--                      nodes multicast address.
--
--       Hop Limit      255
--
--    ICMP Fields:
--
--       Type           136
--
--       Code           0
--
--       Checksum       The ICMP checksum.  See [ICMPv6].
--
--       R              Router flag.  When set, the R-bit indicates that
--                      the sender is a router.  The R-bit is used by
--                      Neighbor Unreachability Detection to detect a
--                      router that changes to a host.
--
--       S              Solicited flag.  When set, the S-bit indicates that
--                      the advertisement was sent in response to a
--                      Neighbor Solicitation from the Destination address.
--                      The S-bit is used as a reachability confirmation
--                      for Neighbor Unreachability Detection.  It MUST NOT
--                      be set in multicast advertisements or in
--                      unsolicited unicast advertisements.
--
--       O              Override flag.  When set, the O-bit indicates that
--                      the advertisement should override an existing cache
--                      entry and update the cached link-layer address.
--                      When it is not set the advertisement will not
--                      update a cached link-layer address though it will
--                      update an existing Neighbor Cache entry for which
--                      no link-layer address is known.  It SHOULD NOT be
--                      set in solicited advertisements for anycast
--                      addresses and in solicited proxy advertisements.
--                      It SHOULD be set in other solicited advertisements
--                      and in unsolicited advertisements.
--
--       Reserved       29-bit unused field.  It MUST be initialized to
--                      zero by the sender and MUST be ignored by the
--                      receiver.
--
--       Target Address
--                      For solicited advertisements, the Target Address
--                      field in the Neighbor Solicitation message that
--                      prompted this advertisement.  For an unsolicited
--                      advertisement, the address whose link-layer address
--                      has changed.  The Target Address MUST NOT be a
--                      multicast address.
--
--    Possible options:
--
--       Target link-layer address
--                      The link-layer address for the target, i.e., the
--                      sender of the advertisement.  This option MUST be
--                      included on link layers that have addresses when
--                      responding to multicast solicitations.  When
--                      responding to a unicast Neighbor Solicitation this
--                      option SHOULD be included.
--
--                      The option MUST be included for multicast
--                      solicitations in order to avoid infinite Neighbor
--                      Solicitation "recursion" when the peer node does
--                      not have a cache entry to return a Neighbor
--                      Advertisements message.  When responding to unicast
--                      solicitations, the option can be omitted since the
--                      sender of the solicitation has the correct link-
--                      layer address; otherwise, it would not be able to
--                      send the unicast solicitation in the first place.
--                      However, including the link-layer address in this
--                      case adds little overhead and eliminates a
--                      potential race condition where the sender deletes
--                      the cached link-layer address prior to receiving a
--                      response to a previous solicitation.
--
--       Future versions of this protocol may define new option types.
--       Receivers MUST silently ignore any options they do not recognize
--       and continue processing the message.
--
-- 4.5.  Redirect Message Format
--
--    Routers send Redirect packets to inform a host of a better first-hop
--    node on the path to a destination.  Hosts can be redirected to a
--    better first-hop router but can also be informed by a redirect that
--    the destination is in fact a neighbor.  The latter is accomplished by
--    setting the ICMP Target Address equal to the ICMP Destination
--    Address.
--
--        0                   1                   2                   3
--        0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |     Type      |     Code      |          Checksum             |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |                           Reserved                            |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |                                                               |
--       +                                                               +
--       |                                                               |
--       +                       Target Address                          +
--       |                                                               |
--       +                                                               +
--       |                                                               |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |                                                               |
--       +                                                               +
--       |                                                               |
--       +                     Destination Address                       +
--       |                                                               |
--       +                                                               +
--       |                                                               |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |   Options ...
--       +-+-+-+-+-+-+-+-+-+-+-+-
--
--    IP Fields:
--
--       Source Address
--                      MUST be the link-local address assigned to the
--                      interface from which this message is sent.
--
--      Destination Address
--                      The Source Address of the packet that triggered the
--                      redirect.
--
--       Hop Limit      255
--
--    ICMP Fields:
--
--       Type           137
--
--       Code           0
--
--       Checksum       The ICMP checksum.  See [ICMPv6].
--
--       Reserved       This field is unused.  It MUST be initialized to
--                      zero by the sender and MUST be ignored by the
--                      receiver.
--
--       Target Address
--                      An IP address that is a better first hop to use for
--                      the ICMP Destination Address.  When the target is
--                      the actual endpoint of communication, i.e., the
--                      destination is a neighbor, the Target Address field
--                      MUST contain the same value as the ICMP Destination
--                      Address field.  Otherwise, the target is a better
--                      first-hop router and the Target Address MUST be the
--                      router's link-local address so that hosts can
--                      uniquely identify routers.
--
--       Destination Address
--                      The IP address of the destination that is
--                      redirected to the target.
--
--    Possible options:
--
--       Target link-layer address
--                      The link-layer address for the target.  It SHOULD
--                      be included (if known).  Note that on NBMA links,
--                      hosts may rely on the presence of the Target Link-
--                      Layer Address option in Redirect messages as the
--                      means for determining the link-layer addresses of
--                      neighbors.  In such cases, the option MUST be
--                      included in Redirect messages.
--
--       Redirected Header
--                      As much as possible of the IP packet that triggered
--                      the sending of the Redirect without making the
--                      redirect packet exceed the minimum MTU specified in
--                      [IPv6].
--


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

-- RFC 4443 section 2.3, verbatim:
--
-- 2.3.  Message Checksum Calculation
--
--    The checksum is the 16-bit one's complement of the one's complement
--    sum of the entire ICMPv6 message, starting with the ICMPv6 message
--    type field, and prepended with a "pseudo-header" of IPv6 header
--    fields, as specified in [IPv6, Section 8.1].  The Next Header value
--    used in the pseudo-header is 58.  (The inclusion of a pseudo-header
--    in the ICMPv6 checksum is a change from IPv4; see [IPv6] for the
--    rationale for this change.)
--
--    For computing the checksum, the checksum field is first set to zero.
--

-- RFC 8200 section 8.1, verbatim:
--
-- 8.1.  Upper-Layer Checksums
--
--    Any transport or other upper-layer protocol that includes the
--    addresses from the IP header in its checksum computation must be
--    modified for use over IPv6, to include the 128-bit IPv6 addresses
--    instead of 32-bit IPv4 addresses.  In particular, the following
--    illustration shows the TCP and UDP "pseudo-header" for IPv6:
--
--    +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--    |                                                               |
--    +                                                               +
--    |                                                               |
--    +                         Source Address                        +
--    |                                                               |
--    +                                                               +
--    |                                                               |
--    +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--    |                                                               |
--    +                                                               +
--    |                                                               |
--    +                      Destination Address                      +
--    |                                                               |
--    +                                                               +
--    |                                                               |
--    +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--    |                   Upper-Layer Packet Length                   |
--    +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--    |                      zero                     |  Next Header  |
--    +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--
--       o  If the IPv6 packet contains a Routing header, the Destination
--          Address used in the pseudo-header is that of the final
--          destination.  At the originating node, that address will be in
--          the last element of the Routing header; at the recipient(s),
--          that address will be in the Destination Address field of the
--          IPv6 header.
--
--       o  The Next Header value in the pseudo-header identifies the
--          upper-layer protocol (e.g., 6 for TCP or 17 for UDP).  It will
--          differ from the Next Header value in the IPv6 header if there
--          are extension headers between the IPv6 header and the upper-
--          layer header.
--
--       o  The Upper-Layer Packet Length in the pseudo-header is the
--          length of the upper-layer header and data (e.g., TCP header
--          plus TCP data).  Some upper-layer protocols carry their own
--          length information (e.g., the Length field in the UDP header);
--          for such protocols, that is the length used in the pseudo-
--          header.  Other protocols (such as TCP) do not carry their own
--          length information, in which case the length used in the
--          pseudo-header is the Payload Length from the IPv6 header, minus
--          the length of any extension headers present between the IPv6
--          header and the upper-layer header.
--
--       o  Unlike IPv4, the default behavior when UDP packets are
--          originated by an IPv6 node is that the UDP checksum is not
--          optional.  That is, whenever originating a UDP packet, an IPv6
--          node must compute a UDP checksum over the packet and the
--          pseudo-header, and, if that computation yields a result of
--          zero, it must be changed to hex FFFF for placement in the UDP
--          header.  IPv6 receivers must discard UDP packets containing a
--          zero checksum and should log the error.
--
--       o  As an exception to the default behavior, protocols that use UDP
--          as a tunnel encapsulation may enable zero-checksum mode for a
--          specific port (or set of ports) for sending and/or receiving.
--          Any node implementing zero-checksum mode must follow the
--          requirements specified in "Applicability Statement for the Use
--          of IPv6 UDP Datagrams with Zero Checksums" [RFC6936].
--
--    The IPv6 version of ICMP [RFC4443] includes the above pseudo-header
--    in its checksum computation; this is a change from the IPv4 version
--    of ICMP, which does not include a pseudo-header in its checksum.  The
--    reason for the change is to protect ICMP from misdelivery or
--    corruption of those fields of the IPv6 header on which it depends,
--    which, unlike IPv4, are not covered by an internet-layer checksum.
--    The Next Header field in the pseudo-header for ICMP contains the
--    value 58, which identifies the IPv6 version of ICMP.
--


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

-- RFC 8200 sections 4 and 4.1, verbatim:
--
-- 4.  IPv6 Extension Headers
--
--    In IPv6, optional internet-layer information is encoded in separate
--    headers that may be placed between the IPv6 header and the upper-
--    layer header in a packet.  There is a small number of such extension
--    headers, each one identified by a distinct Next Header value.
--
--    Extension headers are numbered from IANA IP Protocol Numbers
--    [IANA-PN], the same values used for IPv4 and IPv6.  When processing a
--    sequence of Next Header values in a packet, the first one that is not
--    an extension header [IANA-EH] indicates that the next item in the
--    packet is the corresponding upper-layer header.  A special "No Next
--    Header" value is used if there is no upper-layer header.
--
--    As illustrated in these examples, an IPv6 packet may carry zero, one,
--    or more extension headers, each identified by the Next Header field
--    of the preceding header:
--
--    +---------------+------------------------
--    |  IPv6 header  | TCP header + data
--    |               |
--    | Next Header = |
--    |      TCP      |
--    +---------------+------------------------
--
--    +---------------+----------------+------------------------
--    |  IPv6 header  | Routing header | TCP header + data
--    |               |                |
--    | Next Header = |  Next Header = |
--    |    Routing    |      TCP       |
--    +---------------+----------------+------------------------
--
--    +---------------+----------------+-----------------+-----------------
--    |  IPv6 header  | Routing header | Fragment header | fragment of TCP
--    |               |                |                 |  header + data
--    | Next Header = |  Next Header = |  Next Header =  |
--    |    Routing    |    Fragment    |       TCP       |
--    +---------------+----------------+-----------------+-----------------
--
--    Extension headers (except for the Hop-by-Hop Options header) are not
--    processed, inserted, or deleted by any node along a packet's delivery
--    path, until the packet reaches the node (or each of the set of nodes,
--    in the case of multicast) identified in the Destination Address field
--    of the IPv6 header.
--
--    The Hop-by-Hop Options header is not inserted or deleted, but may be
--    examined or processed by any node along a packet's delivery path,
--    until the packet reaches the node (or each of the set of nodes, in
--    the case of multicast) identified in the Destination Address field of
--    the IPv6 header.  The Hop-by-Hop Options header, when present, must
--    immediately follow the IPv6 header.  Its presence is indicated by the
--    value zero in the Next Header field of the IPv6 header.
--
--    NOTE: While [RFC2460] required that all nodes must examine and
--    process the Hop-by-Hop Options header, it is now expected that nodes
--    along a packet's delivery path only examine and process the
--    Hop-by-Hop Options header if explicitly configured to do so.
--
--    At the destination node, normal demultiplexing on the Next Header
--    field of the IPv6 header invokes the module to process the first
--    extension header, or the upper-layer header if no extension header is
--    present.  The contents and semantics of each extension header
--    determine whether or not to proceed to the next header.  Therefore,
--    extension headers must be processed strictly in the order they appear
--    in the packet; a receiver must not, for example, scan through a
--    packet looking for a particular kind of extension header and process
--    that header prior to processing all preceding ones.
--
--    If, as a result of processing a header, the destination node is
--    required to proceed to the next header but the Next Header value in
--    the current header is unrecognized by the node, it should discard the
--    packet and send an ICMP Parameter Problem message to the source of
--    the packet, with an ICMP Code value of 1 ("unrecognized Next Header
--    type encountered") and the ICMP Pointer field containing the offset
--    of the unrecognized value within the original packet.  The same
--    action should be taken if a node encounters a Next Header value of
--    zero in any header other than an IPv6 header.
--
--    Each extension header is an integer multiple of 8 octets long, in
--    order to retain 8-octet alignment for subsequent headers.  Multi-
--    octet fields within each extension header are aligned on their
--    natural boundaries, i.e., fields of width n octets are placed at an
--    integer multiple of n octets from the start of the header, for n = 1,
--    2, 4, or 8.
--
--    A full implementation of IPv6 includes implementation of the
--    following extension headers:
--
--       Hop-by-Hop Options
--       Fragment
--       Destination Options
--       Routing
--       Authentication
--       Encapsulating Security Payload
--
--    The first four are specified in this document; the last two are
--    specified in [RFC4302] and [RFC4303], respectively.  The current list
--    of IPv6 extension headers can be found at [IANA-EH].
--
-- 4.1.  Extension Header Order
--
--    When more than one extension header is used in the same packet, it is
--    recommended that those headers appear in the following order:
--
--       IPv6 header
--       Hop-by-Hop Options header
--       Destination Options header (note 1)
--       Routing header
--       Fragment header
--       Authentication header (note 2)
--       Encapsulating Security Payload header (note 2)
--       Destination Options header (note 3)
--       Upper-Layer header
--
--       note 1: for options to be processed by the first destination that
--               appears in the IPv6 Destination Address field plus
--               subsequent destinations listed in the Routing header.
--
--       note 2: additional recommendations regarding the relative order of
--               the Authentication and Encapsulating Security Payload
--               headers are given in [RFC4303].
--
--       note 3: for options to be processed only by the final destination
--               of the packet.
--
--    Each extension header should occur at most once, except for the
--    Destination Options header, which should occur at most twice (once
--    before a Routing header and once before the upper-layer header).
--
--    If the upper-layer header is another IPv6 header (in the case of IPv6
--    being tunneled over or encapsulated in IPv6), it may be followed by
--    its own extension headers, which are separately subject to the same
--    ordering recommendations.
--
--    If and when other extension headers are defined, their ordering
--    constraints relative to the above listed headers must be specified.
--
--    IPv6 nodes must accept and attempt to process extension headers in
--    any order and occurring any number of times in the same packet,
--    except for the Hop-by-Hop Options header, which is restricted to
--    appear immediately after an IPv6 header only.  Nonetheless, it is
--    strongly advised that sources of IPv6 packets adhere to the above
--    recommended order until and unless subsequent specifications revise
--    that recommendation.
--

-- RFC 8200 section 4.4, verbatim:
--
-- 4.4.  Routing Header
--
--    The Routing header is used by an IPv6 source to list one or more
--    intermediate nodes to be "visited" on the way to a packet's
--    destination.  This function is very similar to IPv4's Loose Source
--    and Record Route option.  The Routing header is identified by a Next
--    Header value of 43 in the immediately preceding header and has the
--    following format:
--
--     +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--     |  Next Header  |  Hdr Ext Len  |  Routing Type | Segments Left |
--     +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--     |                                                               |
--     .                                                               .
--     .                       type-specific data                      .
--     .                                                               .
--     |                                                               |
--     +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--
--       Next Header         8-bit selector.  Identifies the type of header
--                           immediately following the Routing header.
--                           Uses the same values as the IPv4 Protocol
--                           field [IANA-PN].
--
--       Hdr Ext Len         8-bit unsigned integer.  Length of the Routing
--                           header in 8-octet units, not including the
--                           first 8 octets.
--
--       Routing Type        8-bit identifier of a particular Routing
--                           header variant.
--
--       Segments Left       8-bit unsigned integer.  Number of route
--                           segments remaining, i.e., number of explicitly
--                           listed intermediate nodes still to be visited
--                           before reaching the final destination.
--
--       type-specific data  Variable-length field, of format determined by
--                           the Routing Type, and of length such that the
--                           complete Routing header is an integer multiple
--                           of 8 octets long.
--
--    If, while processing a received packet, a node encounters a Routing
--    header with an unrecognized Routing Type value, the required behavior
--    of the node depends on the value of the Segments Left field, as
--    follows:
--
--       If Segments Left is zero, the node must ignore the Routing header
--       and proceed to process the next header in the packet, whose type
--       is identified by the Next Header field in the Routing header.
--
--       If Segments Left is non-zero, the node must discard the packet and
--       send an ICMP Parameter Problem, Code 0, message to the packet's
--       Source Address, pointing to the unrecognized Routing Type.
--
--    If, after processing a Routing header of a received packet, an
--    intermediate node determines that the packet is to be forwarded onto
--    a link whose link MTU is less than the size of the packet, the node
--    must discard the packet and send an ICMP Packet Too Big message to
--    the packet's Source Address.
--
--    The currently defined IPv6 Routing Headers and their status can be
--    found at [IANA-RH].  Allocation guidelines for IPv6 Routing Headers
--    can be found in [RFC5871].
--

-- RFC 8200 section 4.7, verbatim:
--
-- 4.7.  No Next Header
--
--    The value 59 in the Next Header field of an IPv6 header or any
--    extension header indicates that there is nothing following that
--    header.  If the Payload Length field of the IPv6 header indicates the
--    presence of octets past the end of a header whose Next Header field
--    contains 59, those octets must be ignored and passed on unchanged if
--    the packet is forwarded.
--

-- RFC 6980 section 5, verbatim:
--
-- 5.  Specification
--
--    Nodes MUST NOT employ IPv6 fragmentation for sending any of the
--    following Neighbor Discovery and SEcure Neighbor Discovery messages:
--
--    o  Neighbor Solicitation
--
--    o  Neighbor Advertisement
--
--    o  Router Solicitation
--
--    o  Router Advertisement
--
--    o  Redirect
--
--    o  Certification Path Solicitation
--
--    Nodes SHOULD NOT employ IPv6 fragmentation for sending the following
--    messages (see Section 6.4.2 of [RFC3971]):
--
--    o  Certification Path Advertisement
--
--    Nodes MUST silently ignore the following Neighbor Discovery and
--    SEcure Neighbor Discovery messages if the packets carrying them
--    include an IPv6 Fragmentation Header:
--
--    o  Neighbor Solicitation
--
--    o  Neighbor Advertisement
--
--    o  Router Solicitation
--
--    o  Router Advertisement
--
--    o  Redirect
--
--    o  Certification Path Solicitation
--
--    Nodes SHOULD normally process the following messages when the packets
--    carrying them include an IPv6 Fragmentation Header:
--
--    o  Certification Path Advertisement
--
--    SEND nodes SHOULD NOT employ keys that would result in fragmented CPA
--    messages.
--

-- RFC 5095 section 3, verbatim:
--
-- 3.  Deprecation of RH0
--
--    An IPv6 node that receives a packet with a destination address
--    assigned to it and that contains an RH0 extension header MUST NOT
--    execute the algorithm specified in the latter part of Section 4.4 of
--    [RFC2460] for RH0.  Instead, such packets MUST be processed according
--    to the behaviour specified in Section 4.4 of [RFC2460] for a datagram
--    that includes an unrecognised Routing Type value, namely:
--
--       If Segments Left is zero, the node must ignore the Routing header
--       and proceed to process the next header in the packet, whose type
--       is identified by the Next Header field in the Routing header.
--
--       If Segments Left is non-zero, the node must discard the packet and
--       send an ICMP Parameter Problem, Code 0, message to the packet's
--       Source Address, pointing to the unrecognized Routing Type.
--
--    IPv6 implementations are no longer required to implement RH0 in any
--    way.
--

-- RFC 4302 section 3.4.4, verbatim:
--
-- 3.4.4.  Integrity Check Value Verification
--
--    The receiver computes the ICV over the appropriate fields of the
--    packet, using the specified integrity algorithm, and verifies that it
--    is the same as the ICV included in the ICV field of the packet.
--    Details of the computation are provided below.
--
--    If the computed and received ICVs match, then the datagram is valid,
--    and it is accepted.  If the test fails, then the receiver MUST
--    discard the received IP datagram as invalid.  This is an auditable
--    event.  The audit log entry SHOULD include the SPI value, date/time
--    received, Source Address, Destination Address, and (in IPv6) the Flow
--    ID.
--
--    Implementation Note:
--
--       Implementations can use any set of steps that results in the same
--       result as the following set of steps.  Begin by saving the ICV
--       value and replacing it (but not any ICV field padding) with zero.
--       Zero all other fields that may have been modified during transit.
--       (See Section 3.3.3.1, "Handling Mutable Fields", for a discussion
--       of which fields are zeroed before performing the ICV calculation.)
--
--       If the ESN option is elected for this SA, append the high-order 32
--       bits of the ESN after the end of the packet.  Check the overall
--       length of the packet (as described above), and if it requires
--       implicit padding based on the requirements of the integrity
--       algorithm, append zero-filled bytes to the end of the packet
--       (after the ESN if present) as required.  Perform the ICV
--       computation and compare the result with the saved value, using the
--       comparison rules defined by the algorithm specification.  (For
--       example, if a digital signature and one-way hash are used for the
--       ICV computation, the matching process is more complex.)
--

-- RFC 4303 section 3.4.4, verbatim:
--
-- 3.4.4.  Integrity Check Value Verification
--
--    As with outbound processing, there are several options for inbound
--    processing, based on features of the algorithms employed.
--
-- 3.4.4.1.  Separate Confidentiality and Integrity Algorithms
--
--    If separate confidentiality and integrity algorithms are employed
--    processing proceeds as follows:
--
--          1. If integrity has been selected, the receiver computes the
--             ICV over the ESP packet minus the ICV, using the specified
--             integrity algorithm and verifies that it is the same as the
--             ICV carried in the packet.  Details of the computation are
--             provided below.
--
--             If the computed and received ICVs match, then the datagram
--             is valid, and it is accepted.  If the test fails, then the
--             receiver MUST discard the received IP datagram as invalid;
--             this is an auditable event.  The log data SHOULD include the
--             SPI value, date/time received, Source Address, Destination
--             Address, the Sequence Number, and (for IPv6) the cleartext
--             Flow ID.
--
--             Implementation Note:
--
--             Implementations can use any set of steps that results in the
--             same result as the following set of steps.  Begin by
--             removing and saving the ICV field.  Next check the overall
--             length of the ESP packet minus the ICV field.  If implicit
--             padding is required, based on the block size of the
--             integrity algorithm, append zero-filled bytes to the end of
--             the ESP packet directly after the Next Header field, or
--             after the high-order 32 bits of the sequence number if ESN
--             is selected.  Perform the ICV computation and compare the
--             result with the saved value, using the comparison rules
--             defined by the algorithm specification.
--
--          2. The receiver decrypts the ESP Payload Data, Padding, Pad
--             Length, and Next Header using the key, encryption algorithm,
--             algorithm mode, and cryptographic synchronization data (if
--             any), indicated by the SA.  As in Section 3.3.2, we speak
--             here in terms of encryption always being applied because of
--
--             the formatting implications.  This is done with the
--             understanding that "no confidentiality" is offered by using
--             the NULL encryption algorithm (RFC 2410).
--
--                  - If explicit cryptographic synchronization data, e.g.,
--                    an IV, is indicated, it is taken from the Payload
--                    field and input to the decryption algorithm as per
--                    the algorithm specification.
--
--                  - If implicit cryptographic synchronization data is
--                    indicated, a local version of the IV is constructed
--                    and input to the decryption algorithm as per the
--                    algorithm specification.
--
--          3. The receiver processes any Padding as specified in the
--             encryption algorithm specification.  If the default padding
--             scheme (see Section 2.4) has been employed, the receiver
--             SHOULD inspect the Padding field before removing the padding
--             prior to passing the decrypted data to the next layer.
--
--          4. The receiver checks the Next Header field.  If the value is
--             "59" (no next header), the (dummy) packet is discarded
--             without further processing.
--
--          5. The receiver reconstructs the original IP datagram from:
--
--                  - for transport mode -- outer IP header plus the
--                    original next layer protocol information in the ESP
--                    Payload field
--                  - for tunnel mode -- the entire IP datagram in the ESP
--                    Payload field.
--
--             The exact steps for reconstructing the original datagram
--             depend on the mode (transport or tunnel) and are described
--             in the Security Architecture document.  At a minimum, in an
--             IPv6 context, the receiver SHOULD ensure that the decrypted
--             data is 8-byte aligned, to facilitate processing by the
--             protocol identified in the Next Header field.  This
--             processing "discards" any (optional) TFC padding that has
--             been added for traffic flow confidentiality.  (If present,
--             this will have been inserted after the IP datagram (or
--             transport-layer frame) and before the Padding field (see
--             Section 2.4).)
--
--    If integrity checking and encryption are performed in parallel,
--    integrity checking MUST be completed before the decrypted packet is
--    passed on for further processing.  This order of processing
--    facilitates rapid detection and rejection of replayed or bogus
--
--    packets by the receiver, prior to decrypting the packet, hence
--    potentially reducing the impact of denial of service attacks.
--
--    Note: If the receiver performs decryption in parallel with integrity
--    checking, care must be taken to avoid possible race conditions with
--    regard to packet access and extraction of the decrypted packet.
--
-- 3.4.4.2.  Combined Confidentiality and Integrity Algorithms
--
--    If a combined confidentiality and integrity algorithm is employed,
--    then the receiver proceeds as follows:
--
--          1. Decrypts and integrity checks the ESP Payload Data, Padding,
--             Pad Length, and Next Header, using the key, algorithm,
--             algorithm mode, and cryptographic synchronization data (if
--             any), indicated by the SA.  The SPI from the ESP header, and
--             the (receiver) packet counter value (adjusted as required
--             from the processing described in Section 3.4.3) are inputs
--             to this algorithm, as they are required for the integrity
--             check.
--
--                  - If explicit cryptographic synchronization data, e.g.,
--                    an IV, is indicated, it is taken from the Payload
--                    field and input to the decryption algorithm as per
--                    the algorithm specification.
--
--                  - If implicit cryptographic synchronization data, e.g.,
--                    an IV, is indicated, a local version of the IV is
--                    constructed and input to the decryption algorithm as
--                    per the algorithm specification.
--
--          2. If the integrity check performed by the combined mode
--             algorithm fails, the receiver MUST discard the received IP
--             datagram as invalid; this is an auditable event.  The log
--             data SHOULD include the SPI value, date/time received,
--             Source Address, Destination Address, the Sequence Number,
--             and (in IPv6) the cleartext Flow ID.
--
--          3. Process any Padding as specified in the encryption algorithm
--             specification, if the algorithm has not already done so.
--
--          4. The receiver checks the Next Header field.  If the value is
--             "59" (no next header), the (dummy) packet is discarded
--             without further processing.
--
--          5. Extract the original IP datagram (tunnel mode) or
--             transport-layer frame (transport mode) from the ESP Payload
--             Data field.  This implicitly discards any (optional) padding
--
--             that has been added for traffic flow confidentiality.  (If
--             present, the TFC padding will have been inserted after the
--             IP payload and before the Padding field (see Section 2.4).)
--

-- RFC 4861 section 11.2, verbatim:
--
-- 11.2.  Securing Neighbor Discovery Messages
--
--    The protocol reduces the exposure to the above threats in the absence
--    of authentication by ignoring ND packets received from off-link
--    senders.  The Hop Limit field of all received packets is verified to
--    contain 255, the maximum legal value.  Because routers decrement the
--    Hop Limit on all packets they forward, received packets containing a
--    Hop Limit of 255 must have originated from a neighbor.
--
--    Cryptographic security mechanisms for Neighbor Discovery are outside
--    the scope of this document and are defined in [SEND].  Alternatively,
--    IPsec can be used for IP layer authentication [IPv6-SA].  The use of
--    the Internet Key Exchange (IKE) is not suited for creating dynamic
--    security associations that can be used to secure address resolution
--    or neighbor solicitation messages as documented in [ICMPIKE].
--
--    In some cases, it may be acceptable to use statically configured
--    security associations with either [IPv6-AUTH] or [IPv6-ESP] to secure
--    Neighbor Discovery messages.  However, it is important to note that
--    statically configured security associations are not scalable
--    (especially when considering multicast links) and are therefore
--    limited to small networks with known hosts.  In any case, if either
--    [IPv6-AUTH] or [IPv6-ESP] is used, ND packets MUST be verified for
--    the purpose of authentication.  Packets that fail authentication
--    checks MUST be silently discarded.
--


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
-- RFC 8200 section 4.4, verbatim:
--
--       Segments Left       8-bit unsigned integer.  Number of route
--                           segments remaining, i.e., number of explicitly
--                           listed intermediate nodes still to be visited
--                           before reaching the final destination.
--
  | routing (first : Bool) (h rest headers : Bytes) (extra : Nat)
      (route here : Option Ip6)
      (size : h.length = 8 * (byteAt h 1 + 1))
      (rcvZero : sending = false → byteAt h 3 = 0)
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

-- RFC 4861 sections 6.1.1 and 6.1.2, verbatim:
--
-- 6.1.1.  Validation of Router Solicitation Messages
--
--    Hosts MUST silently discard any received Router Solicitation
--    Messages.
--
--    A router MUST silently discard any received Router Solicitation
--    messages that do not satisfy all of the following validity checks:
--
--       - The IP Hop Limit field has a value of 255, i.e., the packet
--         could not possibly have been forwarded by a router.
--
--       - ICMP Checksum is valid.
--
--       - ICMP Code is 0.
--
--       - ICMP length (derived from the IP length) is 8 or more octets.
--
--       - All included options have a length that is greater than zero.
--
--       - If the IP source address is the unspecified address, there is no
--         source link-layer address option in the message.
--
--    The contents of the Reserved field, and of any unrecognized options,
--    MUST be ignored.  Future, backward-compatible changes to the protocol
--    may specify the contents of the Reserved field or add new options;
--    backward-incompatible changes may use different Code values.
--
--    The contents of any defined options that are not specified to be used
--    with Router Solicitation messages MUST be ignored and the packet
--    processed as normal.  The only defined option that may appear is the
--    Source Link-Layer Address option.
--
--    A solicitation that passes the validity checks is called a "valid
--    solicitation".
--
-- 6.1.2.  Validation of Router Advertisement Messages
--
--    A node MUST silently discard any received Router Advertisement
--    messages that do not satisfy all of the following validity checks:
--
--       - IP Source Address is a link-local address.  Routers must use
--         their link-local address as the source for Router Advertisement
--         and Redirect messages so that hosts can uniquely identify
--         routers.
--
--       - The IP Hop Limit field has a value of 255, i.e., the packet
--         could not possibly have been forwarded by a router.
--
--       - ICMP Checksum is valid.
--
--       - ICMP Code is 0.
--
--       - ICMP length (derived from the IP length) is 16 or more octets.
--
--       - All included options have a length that is greater than zero.
--
--    The contents of the Reserved field, and of any unrecognized options,
--    MUST be ignored.  Future, backward-compatible changes to the protocol
--    may specify the contents of the Reserved field or add new options;
--    backward-incompatible changes may use different Code values.
--
--    The contents of any defined options that are not specified to be used
--    with Router Advertisement messages MUST be ignored and the packet
--    processed as normal.  The only defined options that may appear are
--    the Source Link-Layer Address, Prefix Information and MTU options.
--
--    An advertisement that passes the validity checks is called a "valid
--    advertisement".
--
-- 6.2.  Router Specification
--

-- RFC 4861 sections 7 and 7.1, verbatim:
--
-- 7.  Address Resolution and Neighbor Unreachability Detection
--
--    This section describes the functions related to Neighbor Solicitation
--    and Neighbor Advertisement messages and includes descriptions of
--    address resolution and the Neighbor Unreachability Detection
--    algorithm.
--
--    Neighbor Solicitation and Advertisement messages are also used for
--    Duplicate Address Detection as specified by [ADDRCONF].  In
--    particular, Duplicate Address Detection sends Neighbor Solicitation
--    messages with an unspecified source address targeting its own
--    "tentative" address.  Such messages trigger nodes already using the
--    address to respond with a multicast Neighbor Advertisement indicating
--    that the address is in use.
--
-- 7.1.  Message Validation
--
-- 7.1.1.  Validation of Neighbor Solicitations
--
--    A node MUST silently discard any received Neighbor Solicitation
--    messages that do not satisfy all of the following validity checks:
--
--       - The IP Hop Limit field has a value of 255, i.e., the packet
--         could not possibly have been forwarded by a router.
--
--       - ICMP Checksum is valid.
--
--       - ICMP Code is 0.
--
--       - ICMP length (derived from the IP length) is 24 or more octets.
--
--       - Target Address is not a multicast address.
--
--       - All included options have a length that is greater than zero.
--
--       - If the IP source address is the unspecified address, the IP
--         destination address is a solicited-node multicast address.
--
--       - If the IP source address is the unspecified address, there is no
--         source link-layer address option in the message.
--
--    The contents of the Reserved field, and of any unrecognized options,
--    MUST be ignored.  Future, backward-compatible changes to the protocol
--    may specify the contents of the Reserved field or add new options;
--    backward-incompatible changes may use different Code values.
--
--    The contents of any defined options that are not specified to be used
--    with Neighbor Solicitation messages MUST be ignored and the packet
--    processed as normal.  The only defined option that may appear is the
--    Source Link-Layer Address option.
--
--    A Neighbor Solicitation that passes the validity checks is called a
--    "valid solicitation".
--
-- 7.1.2.  Validation of Neighbor Advertisements
--
--    A node MUST silently discard any received Neighbor Advertisement
--    messages that do not satisfy all of the following validity checks:
--
--       - The IP Hop Limit field has a value of 255, i.e., the packet
--         could not possibly have been forwarded by a router.
--
--       - ICMP Checksum is valid.
--
--       - ICMP Code is 0.
--
--       - ICMP length (derived from the IP length) is 24 or more octets.
--
--       - Target Address is not a multicast address.
--
--       - If the IP Destination Address is a multicast address the
--         Solicited flag is zero.
--
--       - All included options have a length that is greater than zero.
--
--    The contents of the Reserved field, and of any unrecognized options,
--    MUST be ignored.  Future, backward-compatible changes to the protocol
--    may specify the contents of the Reserved field or add new options;
--    backward-incompatible changes may use different Code values.
--
--    The contents of any defined options that are not specified to be used
--    with Neighbor Advertisement messages MUST be ignored and the packet
--    processed as normal.  The only defined option that may appear is the
--    Target Link-Layer Address option.
--
--    A Neighbor Advertisements that passes the validity checks is called a
--    "valid advertisement".
--

-- RFC 4861 section 7.2.3, verbatim:
--
-- 7.2.3.  Receipt of Neighbor Solicitations
--
--    A valid Neighbor Solicitation that does not meet any of the following
--    requirements MUST be silently discarded:
--
--     - The Target Address is a "valid" unicast or anycast address
--       assigned to the receiving interface [ADDRCONF],
--
--     - The Target Address is a unicast or anycast address for which the
--       node is offering proxy service, or
--

-- RFC 4861 section 8.1, verbatim:
--
-- 8.1.  Validation of Redirect Messages
--
--    A host MUST silently discard any received Redirect message that does
--    not satisfy all of the following validity checks:
--
--       - IP Source Address is a link-local address.  Routers must use
--         their link-local address as the source for Router Advertisement
--         and Redirect messages so that hosts can uniquely identify
--         routers.
--
--       - The IP Hop Limit field has a value of 255, i.e., the packet
--         could not possibly have been forwarded by a router.
--
--       - ICMP Checksum is valid.
--
--       - ICMP Code is 0.
--
--       - ICMP length (derived from the IP length) is 40 or more octets.
--
--       - The IP source address of the Redirect is the same as the current
--         first-hop router for the specified ICMP Destination Address.
--
--       - The ICMP Destination Address field in the redirect message does
--         not contain a multicast address.
--
--       - The ICMP Target Address is either a link-local address (when
--         redirected to a router) or the same as the ICMP Destination
--         Address (when redirected to the on-link destination).
--
--       - All included options have a length that is greater than zero.
--
--    The contents of the Reserved field, and of any unrecognized options,
--    MUST be ignored.  Future, backward-compatible changes to the protocol
--    may specify the contents of the Reserved field or add new options;
--    backward-incompatible changes may use different Code values.
--
--    The contents of any defined options that are not specified to be used
--    with Redirect messages MUST be ignored and the packet processed as
--    normal.  The only defined options that may appear are the Target
--    Link-Layer Address option and the Redirected Header option.
--
--    A host MUST NOT consider a redirect invalid just because the Target
--    Address of the redirect is not covered under one of the link's
--    prefixes.  Part of the semantics of the Redirect message is that the
--    Target Address is on-link.
--
--    A redirect that passes the validity checks is called a "valid
--    redirect".
--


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
  [ADDRCONF]", which `LinkNdHost` states (`Nd.Host.dadOnNs`). -/
  tentative : Ip6 → Bool
  /-- The manually configured MTU of the receiving Ethernet interface, if
  one is set (RFC 2464 section 2: an MTU option "larger than a manually
  configured value ... must be otherwise ignored"). -/
  configuredMtu : Option Nat

/-- Consistency of the receiver's actual interface view (RFC 4861 section
7.2.3; RFC 4291 sections 2.5.2, 2.5.3 and 2.7; RFC 4862 section 2). Unspecified,
loopback and multicast addresses cannot be valid, tentative or proxied unicast or
anycast addresses on a physical interface. A tentative address is not yet valid.
These constrain the environment, not the contents of an incoming packet. -/
def Receiver.WellFormed (rx : Receiver) : Prop :=
  (∀ a, rx.valid a || rx.proxied a || rx.tentative a →
    isUnspecified a = false ∧ isLoopback a = false ∧ isMulticast a = false)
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

-- RFC 4861 section 4.5, verbatim:
--
--    ICMP Fields:
--
--       Type           137
--
--       Code           0
--
--       Checksum       The ICMP checksum.  See [ICMPv6].
--
--       Reserved       This field is unused.  It MUST be initialized to
--                      zero by the sender and MUST be ignored by the
--                      receiver.

/-- Every applicable validation rule a received message of kind `k`
breaks. Hosts discard Router Solicitations (6.1.1). The Redirect address
checks of 8.1 apply to hosts; routers may inspect a Redirect but cannot
update routing tables (8.2). The general packet, fixed-format and option
checks remain (4.5, 4.6, 11.2; RFC 4443 section 2.3). -/
def broken (rx : Receiver) (k : Kind) (ip : IpFields) (icmp : Bytes) : List Error :=
  if rx.role = .host ∧ k = .routerSolicitation then [.hostReceivedRs] else
  if rx.role = .router ∧ k = .redirect then
    -- Section 8.1's host address checks do not apply to routers; universal
    -- ND hop, checksum, ICMP code, fixed length and option-framing checks
    -- still apply (4.5, 4.6, 11.2; RFC 4443 section 2.3).
    (commonBroken k ip icmp false).filter fun e =>
      e == .hopLimit || e == .checksum || e == .code || e == .tooShort ||
      e == .zeroLengthOption || e == .truncatedOption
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

-- RFC 4861 sections 6.2.1 to 6.2.8, verbatim:
--
-- 6.2.1.  Router Configuration Variables
--
--    A router MUST allow for the following conceptual variables to be
--    configured by system management.  The specific variable names are
--    used for demonstration purposes only, and an implementation is not
--    required to have them, so long as its external behavior is consistent
--    with that described in this document.  Default values are specified
--    to simplify configuration in common cases.
--
--    The default values for some of the variables listed below may be
--    overridden by specific documents that describe how IPv6 operates over
--    different link layers.  This rule simplifies the configuration of
--    Neighbor Discovery over link types with widely differing performance
--    characteristics.
--
--    For each interface:
--
--       IsRouter       A flag indicating whether routing is enabled on
--                      this interface.  Enabling routing on the interface
--                      would imply that a router can forward packets to or
--                      from the interface.
--
--                      Default: FALSE
--
--       AdvSendAdvertisements
--                      A flag indicating whether or not the router sends
--                      periodic Router Advertisements and responds to
--                      Router Solicitations.
--
--                      Default: FALSE
--
--                      Note that AdvSendAdvertisements MUST be FALSE by
--                      default so that a node will not accidentally start
--                      acting as a router unless it is explicitly
--                      configured by system management to send Router
--                      Advertisements.
--
--       MaxRtrAdvInterval
--                      The maximum time allowed between sending
--                      unsolicited multicast Router Advertisements from
--                      the interface, in seconds.  MUST be no less than 4
--                      seconds and no greater than 1800 seconds.
--
--                      Default: 600 seconds
--
--       MinRtrAdvInterval
--                      The minimum time allowed between sending
--                      unsolicited multicast Router Advertisements from
--                      the interface, in seconds.  MUST be no less than 3
--                      seconds and no greater than .75 *
--                      MaxRtrAdvInterval.
--
--                      Default: 0.33 * MaxRtrAdvInterval If
--                      MaxRtrAdvInterval >= 9 seconds; otherwise, the
--                      Default is MaxRtrAdvInterval.
--
--       AdvManagedFlag
--                      The TRUE/FALSE value to be placed in the "Managed
--                      address configuration" flag field in the Router
--                      Advertisement.  See [ADDRCONF].
--
--                      Default: FALSE
--
--       AdvOtherConfigFlag
--                      The TRUE/FALSE value to be placed in the "Other
--                      configuration" flag field in the Router
--                      Advertisement.  See [ADDRCONF].
--
--                      Default: FALSE
--
--       AdvLinkMTU     The value to be placed in MTU options sent by the
--                      router.  A value of zero indicates that no MTU
--                      options are sent.
--
--                      Default: 0
--
--       AdvReachableTime
--                      The value to be placed in the Reachable Time field
--                      in the Router Advertisement messages sent by the
--                      router.  The value zero means unspecified (by this
--                      router).  MUST be no greater than 3,600,000
--                      milliseconds (1 hour).
--
--                      Default: 0
--
--       AdvRetransTimer The value to be placed in the Retrans Timer field
--                      in the Router Advertisement messages sent by the
--                      router.  The value zero means unspecified (by this
--                      router).
--
--                      Default: 0
--
--       AdvCurHopLimit
--                      The default value to be placed in the Cur Hop Limit
--                      field in the Router Advertisement messages sent by
--                      the router.  The value should be set to the current
--                      diameter of the Internet.  The value zero means
--                      unspecified (by this router).
--
--                      Default:  The value specified in the "Assigned
--                      Numbers" [ASSIGNED] that was in effect at the time
--                      of implementation.
--
--       AdvDefaultLifetime
--                      The value to be placed in the Router Lifetime field
--                      of Router Advertisements sent from the interface,
--                      in seconds.  MUST be either zero or between
--                      MaxRtrAdvInterval and 9000 seconds.  A value of
--                      zero indicates that the router is not to be used as
--                      a default router.  These limits may be overridden
--                      by specific documents that describe how IPv6
--                      operates over different link layers.  For instance,
--                      in a point-to-point link the peers may have enough
--                      information about the number and status of devices
--                      at the other end so that advertisements are needed
--                      less frequently.
--
--                      Default: 3 * MaxRtrAdvInterval
--
--       AdvPrefixList
--                      A list of prefixes to be placed in Prefix
--                      Information options in Router Advertisement
--                      messages sent from the interface.
--
--                      Default: all prefixes that the router advertises
--                      via routing protocols as being on-link for the
--                      interface from which the advertisement is sent.
--                      The link-local prefix SHOULD NOT be included in the
--                      list of advertised prefixes.
--
--                      Each prefix has an associated:
--
--                         AdvValidLifetime
--                              The value to be placed in the Valid
--                              Lifetime in the Prefix Information option,
--                              in seconds.  The designated value of all
--                              1's (0xffffffff) represents infinity.
--                              Implementations MAY allow AdvValidLifetime
--                              to be specified in two ways:
--
--                                - a time that decrements in real time,
--                                  that is, one that will result in a
--                                  Lifetime of zero at the specified time
--                                  in the future, or
--
--                                - a fixed time that stays the same in
--                                  consecutive advertisements.
--
--                              Default: 2592000 seconds (30 days), fixed
--                              (i.e., stays the same in consecutive
--                              advertisements).
--
--                         AdvOnLinkFlag
--                              The value to be placed in the on-link flag
--                              ("L-bit") field in the Prefix Information
--                              option.
--
--                              Default: TRUE
--
--                    Stateless address configuration [ADDRCONF] defines
--                    additional information associated with each of the
--                    prefixes:
--
--                         AdvPreferredLifetime
--                              The value to be placed in the Preferred
--                              Lifetime in the Prefix Information option,
--                              in seconds.  The designated value of all
--                              1's (0xffffffff) represents infinity.  See
--                              [ADDRCONF] for details on how this value is
--                              used.  Implementations MAY allow
--                              AdvPreferredLifetime to be specified in two
--                              ways:
--
--                                - a time that decrements in real time,
--                                  that is, one that will result in a
--                                  Lifetime of zero at a specified time in
--                                  the future, or
--
--                                - a fixed time that stays the same in
--                                  consecutive advertisements.
--
--                              Default: 604800 seconds (7 days), fixed
--                              (i.e., stays the same in consecutive
--                              advertisements).  This value MUST NOT be
--                              larger than AdvValidLifetime.
--
--                         AdvAutonomousFlag
--                              The value to be placed in the Autonomous
--                              Flag field in the Prefix Information
--                              option.  See [ADDRCONF].
--
--                              Default: TRUE
--
--    The above variables contain information that is placed in outgoing
--    Router Advertisement messages.  Hosts use the received information to
--    initialize a set of analogous variables that control their external
--    behavior (see Section 6.3.2).  Some of these host variables (e.g.,
--    CurHopLimit, RetransTimer, and ReachableTime) apply to all nodes
--    including routers.  In practice, these variables may not actually be
--    present on routers, since their contents can be derived from the
--
--    variables described above.  However, external router behavior MUST be
--    the same as host behavior with respect to these variables.  In
--    particular, this includes the occasional randomization of the
--    ReachableTime value as described in Section 6.3.2.
--
--    Protocol constants are defined in Section 10.
--
-- 6.2.2.  Becoming an Advertising Interface
--
--    The term "advertising interface" refers to any functioning and
--    enabled interface that has at least one unicast IP address assigned
--    to it and whose corresponding AdvSendAdvertisements flag is TRUE.  A
--    router MUST NOT send Router Advertisements out any interface that is
--    not an advertising interface.
--
--    An interface may become an advertising interface at times other than
--    system startup.  For example:
--
--       - changing the AdvSendAdvertisements flag on an enabled interface
--         from FALSE to TRUE, or
--
--       - administratively enabling the interface, if it had been
--         administratively disabled, and its AdvSendAdvertisements flag is
--         TRUE, or
--
--       - enabling IP forwarding capability (i.e., changing the system
--         from being a host to being a router), when the interface's
--         AdvSendAdvertisements flag is TRUE.
--
--    A router MUST join the all-routers multicast address on an
--    advertising interface.  Routers respond to Router Solicitations sent
--    to the all-routers address and verify the consistency of Router
--    Advertisements sent by neighboring routers.
--
-- 6.2.3.  Router Advertisement Message Content
--
--    A router sends periodic as well as solicited Router Advertisements
--    out its advertising interfaces.  Outgoing Router Advertisements are
--    filled with the following values consistent with the message format
--    given in Section 4.2:
--
--       - In the Router Lifetime field: the interface's configured
--         AdvDefaultLifetime.
--
--       - In the M and O flags: the interface's configured AdvManagedFlag
--         and AdvOtherConfigFlag, respectively.
--
--       - In the Cur Hop Limit field: the interface's configured
--         CurHopLimit.
--
--       - In the Reachable Time field: the interface's configured
--         AdvReachableTime.
--
--       - In the Retrans Timer field: the interface's configured
--         AdvRetransTimer.
--
--       - In the options:
--
--            o Source Link-Layer Address option: link-layer address of the
--              sending interface.  This option MAY be omitted to
--              facilitate in-bound load balancing over replicated
--              interfaces.
--
--            o MTU option: the interface's configured AdvLinkMTU value if
--              the value is non-zero.  If AdvLinkMTU is zero, the MTU
--              option is not sent.
--
--            o Prefix Information options: one Prefix Information option
--              for each prefix listed in AdvPrefixList with the option
--              fields set from the information in the AdvPrefixList entry
--              as follows:
--
--                 - In the "on-link" flag: the entry's AdvOnLinkFlag.
--
--                 - In the Valid Lifetime field: the entry's
--                   AdvValidLifetime.
--
--                 - In the "Autonomous address configuration" flag: the
--                   entry's AdvAutonomousFlag.
--
--                 - In the Preferred Lifetime field: the entry's
--                   AdvPreferredLifetime.
--
--    A router might want to send Router Advertisements without advertising
--    itself as a default router.  For instance, a router might advertise
--    prefixes for stateless address autoconfiguration while not wishing to
--    forward packets.  Such a router sets the Router Lifetime field in
--    outgoing advertisements to zero.
--
--    A router MAY choose not to include some or all options when sending
--    unsolicited Router Advertisements.  For example, if prefix lifetimes
--    are much longer than AdvDefaultLifetime, including them every few
--    advertisements may be sufficient.  However, when responding to a
--    Router Solicitation or while sending the first few initial
--
--    unsolicited advertisements, a router SHOULD include all options so
--    that all information (e.g., prefixes) is propagated quickly during
--    system initialization.
--
--    If including all options causes the size of an advertisement to
--    exceed the link MTU, multiple advertisements can be sent, each
--    containing a subset of the options.
--
-- 6.2.4.  Sending Unsolicited Router Advertisements
--
--    A host MUST NOT send Router Advertisement messages at any time.
--
--    Unsolicited Router Advertisements are not strictly periodic: the
--    interval between subsequent transmissions is randomized to reduce the
--    probability of synchronization with the advertisements from other
--    routers on the same link [SYNC].  Each advertising interface has its
--    own timer.  Whenever a multicast advertisement is sent from an
--    interface, the timer is reset to a uniformly distributed random value
--    between the interface's configured MinRtrAdvInterval and
--    MaxRtrAdvInterval; expiration of the timer causes the next
--    advertisement to be sent and a new random value to be chosen.
--
--    For the first few advertisements (up to
--    MAX_INITIAL_RTR_ADVERTISEMENTS) sent from an interface when it
--    becomes an advertising interface, if the randomly chosen interval is
--    greater than MAX_INITIAL_RTR_ADVERT_INTERVAL, the timer SHOULD be set
--    to MAX_INITIAL_RTR_ADVERT_INTERVAL instead.  Using a smaller interval
--    for the initial advertisements increases the likelihood of a router
--    being discovered quickly when it first becomes available, in the
--    presence of possible packet loss.
--
--    The information contained in Router Advertisements may change through
--    actions of system management.  For instance, the lifetime of
--    advertised prefixes may change, new prefixes could be added, a router
--    could cease to be a router (i.e., switch from being a router to being
--    a host), etc.  In such cases, the router MAY transmit up to
--    MAX_INITIAL_RTR_ADVERTISEMENTS unsolicited advertisements, using the
--    same rules as when an interface becomes an advertising interface.
--
-- 6.2.5.  Ceasing To Be an Advertising Interface
--
--    An interface may cease to be an advertising interface, through
--    actions of system management such as:
--
--       - changing the AdvSendAdvertisements flag of an enabled interface
--         from TRUE to FALSE, or
--
--       - administratively disabling the interface, or
--
--       - shutting down the system.
--
--    In such cases, the router SHOULD transmit one or more (but not more
--    than MAX_FINAL_RTR_ADVERTISEMENTS) final multicast Router
--    Advertisements on the interface with a Router Lifetime field of zero.
--    In the case of a router becoming a host, the system SHOULD also
--    depart from the all-routers IP multicast group on all interfaces on
--    which the router supports IP multicast (whether or not they had been
--    advertising interfaces).  In addition, the host MUST ensure that
--    subsequent Neighbor Advertisement messages sent from the interface
--    have the Router flag set to zero.
--
--    Note that system management may disable a router's IP forwarding
--    capability (i.e., changing the system from being a router to being a
--    host), a step that does not necessarily imply that the router's
--    interfaces stop being advertising interfaces.  In such cases,
--    subsequent Router Advertisements MUST set the Router Lifetime field
--    to zero.
--
-- 6.2.6.  Processing Router Solicitations
--
--    A host MUST silently discard any received Router Solicitation
--    messages.
--
--    In addition to sending periodic, unsolicited advertisements, a router
--    sends advertisements in response to valid solicitations received on
--    an advertising interface.  A router MAY choose to unicast the
--    response directly to the soliciting host's address (if the
--    solicitation's source address is not the unspecified address), but
--    the usual case is to multicast the response to the all-nodes group.
--    In the latter case, the interface's interval timer is reset to a new
--    random value, as if an unsolicited advertisement had just been sent
--    (see Section 6.2.4).
--
--    In all cases, Router Advertisements sent in response to a Router
--    Solicitation MUST be delayed by a random time between 0 and
--    MAX_RA_DELAY_TIME seconds. (If a single advertisement is sent in
--    response to multiple solicitations, the delay is relative to the
--    first solicitation.)  In addition, consecutive Router Advertisements
--    sent to the all-nodes multicast address MUST be rate limited to no
--    more than one advertisement every MIN_DELAY_BETWEEN_RAS seconds.
--
--    A router might process Router Solicitations as follows:
--
--     - Upon receipt of a Router Solicitation, compute a random delay
--       within the range 0 through MAX_RA_DELAY_TIME.  If the computed
--       value corresponds to a time later than the time the next multicast
--       Router Advertisement is scheduled to be sent, ignore the random
--       delay and send the advertisement at the already-scheduled time.
--
--     - If the router sent a multicast Router Advertisement (solicited or
--       unsolicited) within the last MIN_DELAY_BETWEEN_RAS seconds,
--       schedule the advertisement to be sent at a time corresponding to
--       MIN_DELAY_BETWEEN_RAS plus the random value after the previous
--       advertisement was sent.  This ensures that the multicast Router
--       Advertisements are rate limited.
--
--     - Otherwise, schedule the sending of a Router Advertisement at the
--       time given by the random value.
--
--    Note that a router is permitted to send multicast Router
--    Advertisements more frequently than indicated by the
--    MinRtrAdvInterval configuration variable so long as the more frequent
--    advertisements are responses to Router Solicitations.  In all cases,
--    however, unsolicited multicast advertisements MUST NOT be sent more
--    frequently than indicated by MinRtrAdvInterval.
--
--    Router Solicitations in which the Source Address is the unspecified
--    address MUST NOT update the router's Neighbor Cache; solicitations
--    with a proper source address update the Neighbor Cache as follows.
--    If the router already has a Neighbor Cache entry for the
--    solicitation's sender, the solicitation contains a Source Link-Layer
--    Address option, and the received link-layer address differs from that
--    already in the cache, then the link-layer address SHOULD be updated
--    in the appropriate Neighbor Cache entry, and its reachability state
--    MUST also be set to STALE.  If there is no existing Neighbor Cache
--    entry for the solicitation's sender, the router creates one, installs
--    the link- layer address and sets its reachability state to STALE as
--    specified in Section 7.3.3.  If there is no existing Neighbor Cache
--    entry and no Source Link-Layer Address option was present in the
--    solicitation, the router may respond with either a multicast or a
--    unicast router advertisement.  Whether or not a Source Link-Layer
--    Address option is provided, if a Neighbor Cache entry for the
--    solicitation's sender exists (or is created) the entry's IsRouter
--    flag MUST be set to FALSE.
--
-- 6.2.7.  Router Advertisement Consistency
--
--    Routers SHOULD inspect valid Router Advertisements sent by other
--    routers and verify that the routers are advertising consistent
--    information on a link.  Detected inconsistencies indicate that one or
--    more routers might be misconfigured and SHOULD be logged to system or
--    network management.  The minimum set of information to check
--    includes:
--
--     - Cur Hop Limit values (except for the unspecified value of zero
--       other inconsistencies SHOULD be logged to system network
--       management).
--
--     - Values of the M or O flags.
--
--     - Reachable Time values (except for the unspecified value of zero).
--
--     - Retrans Timer values (except for the unspecified value of zero).
--
--     - Values in the MTU options.
--
--     - Preferred and Valid Lifetimes for the same prefix.  If
--       AdvPreferredLifetime and/or AdvValidLifetime decrement in real
--       time as specified in Section 6.2.1 then the comparison of the
--       lifetimes cannot compare the content of the fields in the Router
--       Advertisement, but must instead compare the time at which the
--       prefix will become deprecated and invalidated, respectively.  Due
--       to link propagation delays and potentially poorly synchronized
--       clocks between the routers such comparison SHOULD allow some time
--       skew.
--
--    Note that it is not an error for different routers to advertise
--    different sets of prefixes.  Also, some routers might leave some
--    fields as unspecified, i.e., with the value zero, while other routers
--    specify values.  The logging of errors SHOULD be restricted to
--    conflicting information that causes hosts to switch from one value to
--    another with each received advertisement.
--
--    Any other action on reception of Router Advertisement messages by a
--    router is beyond the scope of this document.
--
-- 6.2.8.  Link-local Address Change
--
--    The link-local address on a router should rarely change, if ever.
--    Nodes receiving Neighbor Discovery messages use the source address to
--    identify the sender.  If multiple packets from the same router
--    contain different source addresses, nodes will assume they come from
--    different routers, leading to undesirable behavior.  For example, a
--
--    node will ignore Redirect messages that are believed to have been
--    sent by a router other than the current first-hop router.  Thus, the
--    source address used in Router Advertisements sent by a particular
--    router must be identical to the target address in a Redirect message
--    when redirecting to that router.
--
--    Using the link-local address to uniquely identify routers on the link
--    has the benefit that the address a router is known by should not
--    change when a site renumbers.
--
--    If a router changes the link-local address for one of its interfaces,
--    it SHOULD inform hosts of this change.  The router SHOULD multicast a
--    few Router Advertisements from the old link-local address with the
--    Router Lifetime field set to zero and also multicast a few Router
--    Advertisements from the new link-local address.  The overall effect
--    should be the same as if one interface ceases being an advertising
--    interface, and a different one starts being an advertising interface.
--

-- RFC 8319 sections 3 and 4, verbatim:
--
-- 3.  Relationship between AdvDefaultLifetime and MaxRtrAdvInterval
--
--    MaxRtrAdvInterval is an upper bound on the time between which two
--    successive Router Advertisement messages are sent.  Therefore, one
--    might reason about the relationship between these two values in terms
--    of a ratio K = AdvDefaultLifetime / MaxRtrAdvInterval, which
--    expresses how many Router Advertisements are guaranteed to be sent
--    before the router lifetime expires.
--
--    Assuming unicast Solicited Router Advertisements or a perfectly
--    stable network, on a theoretically perfect link with no losses, it
--    would be sufficient to have K just above 1, so that the sent Router
--    Advertisement refreshes the router entry just before it expires.  On
--    the real links that allow for some loss, one would need to use K > 2
--    in order to minimize the chances of a single Router Advertisement
--    loss causing a loss of the router entry.
--
--    The exact calculation will depend on the packet loss probability.  An
--    example: if we take a ballpark value of 1% probability of a packet
--    loss, then K = 2 will give 0.01% chance of an outage due to a packet
--    loss, K = 3 will give 0.0001% chance of an outage, and so forth.  To
--    reverse the numbers, with these parameters, K ~= 1 gives 99%
--    reliability, K ~= 2 gives 99.99% reliability, and K ~= 3 gives
--    99.9999% reliability -- which should be good enough for a lot of
--    scenarios.
--
--    In a network with higher packet loss probabilities or if higher
--    reliability is desired, the K might be chosen to be even higher.  On
--    the other hand, some of the data link layers provide reliable
--    delivery at Layer 2, so there one might even consider using the
--    "theoretical" value of K just above 1.  Since the choice of these two
--    parameters does not impact interoperability per se, this document
--    does not impose any specific constraints on their values other than
--    providing the guidelines in this section.  Therefore, each individual
--    link can optimize according to its use case.
--
--    Also, AdvDefaultLifetime MUST be set to a value greater than or equal
--    to the selected MaxRtrAdvInterval.  Otherwise, a router lifetime is
--    guaranteed to expire before the new Router Advertisement has a chance
--    to be sent, thereby creating an outage.
--
-- 4.  Updates to RFC 4861
--
--    This document updates Sections 4.2 and 6.2.1 of [RFC4861] to change
--    the following router configuration variables.
--
--    In Section 4.2, inside the paragraph that defines Router Lifetime,
--    change 9000 to 65535 seconds.
--
--    In Section 6.2.1, inside the paragraph that defines
--    MaxRtrAdvInterval, change 1800 to 65535 seconds.
--
--    In Section 6.2.1, inside the paragraph that defines
--    AdvDefaultLifetime, change 9000 to 65535 seconds.
--
--    As explained in Section 3, the probability of packet loss must be
--    considered when choosing the relationship between MaxRtrAdvInterval
--    and AdvDefaultLifetime.
--
-- 5.  Host Behavior
--
--    Legacy hosts on a link with updated routers may have issues with a
--    Router Lifetime of more than 9000 seconds.  In the few
--    implementations we have tested with general-purpose operating
--    systems, there does not seem to be any issue with setting this field
--    to more than 9000, but there might be implementations that
--    incorrectly reject such RAs (since RFC 4861 requires receivers to
--    handle any value).
--

-- RFC 4861 section 7.2.4, verbatim:
--
-- 7.2.4.  Sending Solicited Neighbor Advertisements
--
--    A node sends a Neighbor Advertisement in response to a valid Neighbor
--    Solicitation targeting one of the node's assigned addresses.  The
--    Target Address of the advertisement is copied from the Target Address
--    of the solicitation.  If the solicitation's IP Destination Address is
--    not a multicast address, the Target Link-Layer Address option MAY be
--    omitted; the neighboring node's cached value must already be current
--    in order for the solicitation to have been received.  If the
--    solicitation's IP Destination Address is a multicast address, the
--    Target Link-Layer option MUST be included in the advertisement.
--    Furthermore, if the node is a router, it MUST set the Router flag to
--    one; otherwise, it MUST set the flag to zero.
--
--    If the Target Address is either an anycast address or a unicast
--    address for which the node is providing proxy service, or the Target
--    Link-Layer Address option is not included, the Override flag SHOULD
--    be set to zero.  Otherwise, the Override flag SHOULD be set to one.
--    Proper setting of the Override flag ensures that nodes give
--    preference to non-proxy advertisements, even when received after
--    proxy advertisements, and also ensures that the first advertisement
--    for an anycast address "wins".
--
--    If the source of the solicitation is the unspecified address, the
--    node MUST set the Solicited flag to zero and multicast the
--    advertisement to the all-nodes address.  Otherwise, the node MUST set
--    the Solicited flag to one and unicast the advertisement to the Source
--    Address of the solicitation.
--
--    If the Target Address is an anycast address, the sender SHOULD delay
--    sending a response for a random time between 0 and
--    MAX_ANYCAST_DELAY_TIME seconds.
--
--    Because unicast Neighbor Solicitations are not required to include a
--    Source Link-Layer Address, it is possible that a node sending a
--    solicited Neighbor Advertisement does not have a corresponding link-
--    layer address for its neighbor in its Neighbor Cache.  In such
--    situations, a node will first have to use Neighbor Discovery to
--    determine the link-layer address of its neighbor (i.e., send out a
--    multicast Neighbor Solicitation).
--

-- RFC 4861 sections 7.2.6 to 7.2.8, verbatim:
--
-- 7.2.6.  Sending Unsolicited Neighbor Advertisements
--
--    In some cases, a node may be able to determine that its link-layer
--    address has changed (e.g., hot-swap of an interface card) and may
--    wish to inform its neighbors of the new link-layer address quickly.
--    In such cases, a node MAY send up to MAX_NEIGHBOR_ADVERTISEMENT
--    unsolicited Neighbor Advertisement messages to the all-nodes
--    multicast address.  These advertisements MUST be separated by at
--    least RetransTimer seconds.
--
--    The Target Address field in the unsolicited advertisement is set to
--    an IP address of the interface, and the Target Link-Layer Address
--    option is filled with the new link-layer address.  The Solicited flag
--    MUST be set to zero, in order to avoid confusing the Neighbor
--    Unreachability Detection algorithm.  If the node is a router, it MUST
--    set the Router flag to one; otherwise, it MUST set it to zero.  The
--    Override flag MAY be set to either zero or one.  In either case,
--    neighboring nodes will immediately change the state of their Neighbor
--    Cache entries for the Target Address to STALE, prompting them to
--    verify the path for reachability.  If the Override flag is set to
--    one, neighboring nodes will install the new link-layer address in
--    their caches.  Otherwise, they will ignore the new link-layer
--    address, choosing instead to probe the cached address.
--
--    A node that has multiple IP addresses assigned to an interface MAY
--    multicast a separate Neighbor Advertisement for each address.  In
--    such a case, the node SHOULD introduce a small delay between the
--    sending of each advertisement to reduce the probability of the
--    advertisements being lost due to congestion.
--
--    A proxy MAY multicast Neighbor Advertisements when its link-layer
--    address changes or when it is configured (by system management or
--    other mechanisms) to proxy for an address.  If there are multiple
--    nodes that are providing proxy services for the same set of
--    addresses, the proxies should provide a mechanism that prevents
--    multiple proxies from multicasting advertisements for any one
--    address, in order to reduce the risk of excessive multicast traffic.
--    This is a requirement on other protocols that need to use proxies for
--    Neighbor Advertisements.  An example of a node that performs proxy
--    advertisements is the Home Agent specified in [MIPv6].
--
--    Also, a node belonging to an anycast address MAY multicast
--    unsolicited Neighbor Advertisements for the anycast address when the
--    node's link-layer address changes.
--
--    Note that because unsolicited Neighbor Advertisements do not reliably
--    update caches in all nodes (the advertisements might not be received
--    by all nodes), they should only be viewed as a performance
--    optimization to quickly update the caches in most neighbors.  The
--    Neighbor Unreachability Detection algorithm ensures that all nodes
--    obtain a reachable link-layer address, though the delay may be
--    slightly longer.
--
-- 7.2.7.  Anycast Neighbor Advertisements
--
--    From the perspective of Neighbor Discovery, anycast addresses are
--    treated just like unicast addresses in most cases.  Because an
--    anycast address is syntactically the same as a unicast address, nodes
--    performing address resolution or Neighbor Unreachability Detection on
--    an anycast address treat it as if it were a unicast address.  No
--    special processing takes place.
--
--    Nodes that have an anycast address assigned to an interface treat
--    them exactly the same as if they were unicast addresses with two
--    exceptions.  First, Neighbor Advertisements sent in response to a
--    Neighbor Solicitation SHOULD be delayed by a random time between 0
--    and MAX_ANYCAST_DELAY_TIME to reduce the probability of network
--    congestion.  Second, the Override flag in Neighbor Advertisements
--    SHOULD be set to 0, so that when multiple advertisements are
--    received, the first received advertisement is used rather than the
--    most recently received advertisement.
--
--    As with unicast addresses, Neighbor Unreachability Detection ensures
--    that a node quickly detects when the current binding for an anycast
--    address becomes invalid.
--
-- 7.2.8.  Proxy Neighbor Advertisements
--
--    Under limited circumstances, a router MAY proxy for one or more other
--    nodes, that is, through Neighbor Advertisements indicate that it is
--    willing to accept packets not explicitly addressed to itself.  For
--    example, a router might accept packets on behalf of a mobile node
--    that has moved off-link.  The mechanisms used by proxy are
--    essentially the same as the mechanisms used with anycast addresses.
--
--    A proxy MUST join the solicited-node multicast address(es) that
--    correspond to the IP address(es) assigned to the node for which it is
--    proxying.  This SHOULD be done using a multicast listener discovery
--    protocol such as [MLD] or [MLDv2].
--
--    All solicited proxy Neighbor Advertisement messages MUST have the
--    Override flag set to zero.  This ensures that if the node itself is
--    present on the link, its Neighbor Advertisement (with the Override
--    flag set to one) will take precedence of any advertisement received
--    from a proxy.  A proxy MAY send unsolicited advertisements with the
--    Override flag set to one as specified in Section 7.2.6, but doing so
--    may cause the proxy advertisement to override a valid entry created
--    by the node itself.
--
--    Finally, when sending a proxy advertisement in response to a Neighbor
--    Solicitation, the sender should delay its response by a random time
--    between 0 and MAX_ANYCAST_DELAY_TIME seconds to avoid collisions due
--    to multiple responses sent by several proxies.  However, in some
--    cases (e.g., Mobile IPv6) where only one proxy is present, such delay
--    is not necessary.
--

-- RFC 4861 sections 8.2, 8.3 and 9, verbatim:
--
-- 8.2.  Router Specification
--
--    A router SHOULD send a redirect message, subject to rate limiting,
--    whenever it forwards a packet that is not explicitly addressed to
--    itself (i.e., a packet that is not source routed through the router)
--    in which:
--
--       - the Source Address field of the packet identifies a neighbor,
--         and
--
--       - the router determines (by means outside the scope of this
--         specification) that a better first-hop node resides on the same
--         link as the sending node for the Destination Address of the
--         packet being forwarded, and
--
--       - the Destination Address of the packet is not a multicast
--         address.
--
--    The transmitted redirect packet contains, consistent with the message
--    format given in Section 4.5:
--
--       - In the Target Address field: the address to which subsequent
--         packets for the destination should be sent.  If the target is a
--         router, that router's link-local address MUST be used.  If the
--         target is a host, the target address field MUST be set to the
--         same value as the Destination Address field.
--
--       - In the Destination Address field: the destination address of the
--         invoking IP packet.
--
--       - In the options:
--
--            o Target Link-Layer Address option: link-layer address of the
--              target, if known.
--
--            o Redirected Header: as much of the forwarded packet as can
--              fit without the redirect packet exceeding the minimum MTU
--              required to support IPv6 as specified in [IPv6].
--
--    A router MUST limit the rate at which Redirect messages are sent, in
--    order to limit the bandwidth and processing costs incurred by the
--    Redirect messages when the source does not correctly respond to the
--    Redirects, or the source chooses to ignore unauthenticated Redirect
--    messages.  More details on the rate-limiting of ICMP error messages
--    can be found in [ICMPv6].
--
--    A router MUST NOT update its routing tables upon receipt of a
--    Redirect.
--
-- 8.3.  Host Specification
--
--    A host receiving a valid redirect SHOULD update its Destination Cache
--    accordingly so that subsequent traffic goes to the specified target.
--    If no Destination Cache entry exists for the destination, an
--    implementation SHOULD create such an entry.
--
--    If the redirect contains a Target Link-Layer Address option, the host
--    either creates or updates the Neighbor Cache entry for the target.
--    In both cases, the cached link-layer address is copied from the
--    Target Link-Layer Address option.  If a Neighbor Cache entry is
--    created for the target, its reachability state MUST be set to STALE
--    as specified in Section 7.3.3.  If a cache entry already existed and
--    it is updated with a different link-layer address, its reachability
--    state MUST also be set to STALE.  If the link-layer address is the
--    same as that already in the cache, the cache entry's state remains
--    unchanged.
--
--    If the Target and Destination Addresses are the same, the host MUST
--    treat the Target as on-link.  If the Target Address is not the same
--    as the Destination Address, the host MUST set IsRouter to TRUE for
--    the target.  If the Target and Destination Addresses are the same,
--    however, one cannot reliably determine whether the Target Address is
--    a router.  Consequently, newly created Neighbor Cache entries should
--    set the IsRouter flag to FALSE, while existing cache entries should
--    leave the flag unchanged.  If the Target is a router, subsequent
--    Neighbor Advertisement or Router Advertisement messages will update
--    IsRouter accordingly.
--
--    Redirect messages apply to all flows that are being sent to a given
--    destination.  That is, upon receipt of a Redirect for a Destination
--    Address, all Destination Cache entries to that address should be
--    updated to use the specified next-hop, regardless of the contents of
--    the Flow Label field that appears in the Redirected Header option.
--
--    A host MUST NOT send Redirect messages.
--
-- 9.  Extensibility - Option Processing
--
--    Options provide a mechanism for encoding variable length fields,
--    fields that may appear multiple times in the same packet, or
--    information that may not appear in all packets.  Options can also be
--    used to add additional functionality to future versions of ND.
--
--    In order to ensure that future extensions properly coexist with
--    current implementations, all nodes MUST silently ignore any options
--    they do not recognize in received ND packets and continue processing
--    the packet.  All options specified in this document MUST be
--
--    recognized.  A node MUST NOT ignore valid options just because the ND
--    message contains unrecognized ones.
--
--    The current set of options is defined in such a way that receivers
--    can process multiple options in the same packet independently of each
--    other.  In order to maintain these properties, future options SHOULD
--    follow the simple rule:
--
--       The option MUST NOT depend on the presence or absence of any other
--       options.  The semantics of an option should depend only on the
--       information in the fixed part of the ND packet and on the
--       information contained in the option itself.
--
--    Adhering to the above rule has the following benefits:
--
--      1) Receivers can process options independently of one another.  For
--         example, an implementation can choose to process the Prefix
--         Information option contained in a Router Advertisement message
--         in a user-space process while the link-layer address option in
--         the same message is processed by routines in the kernel.
--
--      2) Should the number of options cause a packet to exceed a link's
--         MTU, multiple packets can carry subsets of the options without
--         any change in semantics.
--
--      3) Senders MAY send a subset of options in different packets.  For
--         instance, if a prefix's Valid and Preferred Lifetime are high
--         enough, it might not be necessary to include the Prefix
--         Information option in every Router Advertisement.  In addition,
--         different routers might send different sets of options.  Thus, a
--         receiver MUST NOT associate any action with the absence of an
--         option in a particular packet.  This protocol specifies that
--         receivers should only act on the expiration of timers and on the
--         information that is received in the packets.
--
--    Options in Neighbor Discovery packets can appear in any order;
--    receivers MUST be prepared to process them independently of their
--    order.  There can also be multiple instances of the same option in a
--    message (e.g., Prefix Information options).
--
--    If the number of included options in a Router Advertisement causes
--    the advertisement's size to exceed the link MTU, the router can send
--    multiple separate advertisements, each containing a subset of the
--    options.
--
--    The amount of data to include in the Redirected Header option MUST be
--    limited so that the entire redirect packet does not exceed the
--    minimum MTU required to support IPv6 as specified in [IPv6].
--
--    All options are a multiple of 8 octets of length, ensuring
--    appropriate alignment without any "pad" options.  The fields in the
--    options (as well as the fields in ND packets) are defined to align on
--    their natural boundaries (e.g., a 16-bit field is aligned on a 16-bit
--    boundary) with the exception of the 128-bit IP addresses/prefixes,
--    which are aligned on a 64-bit boundary.  The link-layer address field
--    contains an uninterpreted octet string; it is aligned on an 8-bit
--    boundary.
--
--    The size of an ND packet including the IP header is limited to the
--    link MTU.  When adding options to an ND packet, a node MUST NOT
--    exceed the link MTU.
--
--    Future versions of this protocol may define new option types.
--    Receivers MUST silently ignore any options they do not recognize and
--    continue processing the message.
--


/-! ### Sending (sections 4.1 to 4.6, 6.2.1, 6.2.4, 9; RFC 2464 section 6) -/

/-- The interface's actual advertisement state (RFC 4861 sections 6.2.2
and 6.2.5). A former router may continue advertising after forwarding is
disabled, but only with Router Lifetime zero. This state comes from the
interface's configuration and its forwarding transition. -/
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
anycast addresses exclude unspecified, loopback and multicast addresses
(RFC 4291 sections 2.5.2, 2.5.3, 2.6 and 2.7). The interface responds to
an individual MAC address (IEEE 802.3 clause 3.2.3; RFC 2464 section 6). -/
def Sender.WellFormed (s : Sender) : Prop :=
  minLinkMtu ≤ s.linkMtu ∧ s.linkMtu ≤ maxEthernetMtu
  ∧ Eth.isGroup s.mac = false
  ∧ (∀ a, s.assigned a ∨ s.proxied a ∨ s.dadInProgress a →
      isUnspecified a = false ∧ isLoopback a = false ∧ isMulticast a = false)
  ∧ (∀ a, s.dadInProgress a → ¬ s.assigned a)

/-- The better first hop a Redirect names (4.5, 8.2). -/
inductive RedirectHop where
  /-- "the destination is a neighbor" (4.5); "the target is a host" (8.2). -/
  | destination
  /-- "the target is a better first-hop router" (4.5), with that router's
  link-local address. -/
  | router (linkLocal : Ip6)
deriving DecidableEq, Repr

/-- The actual event that causes a message (RFC 4861 sections 6.2.6, 7.2.4
and 8.2). The caller must establish its occurrence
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
(RFC 4861 section 4.6.1): the interface's MAC address (RFC 2464 section 6).
Target Link-Layer Address "contains the link-layer address of the target"
(RFC 4861 section 4.6.1): in an NA that is "the sender of the advertisement"
(RFC 4861 section 4.4), and in a Redirect it is the target's address
("The link-layer address for the target", RFC 4861 section 4.5;
"link-layer address of the target, if known", RFC 4861 section 8.2), so it
appears only when the router knows it. 4.6.1 defines no target for RS, RA
or NS, where the option is ignored; there only its format is fixed. -/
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
  -- "The unspecified address must not be used as the destination address
  -- of IPv6 packets" (RFC 4291 section 2.5.2); "The loopback address must
  -- not be used as the source address in IPv6 packets that are sent
  -- outside of a single node. An IPv6 packet with a destination address of
  -- loopback must never be sent outside of a single node" (RFC 4291
  -- section 2.5.3; both sections quoted verbatim above).
  ∧ isUnspecified ip.dst = false
  ∧ isLoopback ip.dst = false
  ∧ isLoopback ip.src = false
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
      -- than 1800 seconds" (RFC 4861 section 6.2.1). With RFC 8319 section 4:
      -- "change 1800 to 65535 seconds".
      ∧ 4 ≤ s.maxRtrAdvInterval ∧ s.maxRtrAdvInterval ≤ 65535
      -- MinRtrAdvInterval "MUST be no less than 3 seconds and no greater
      -- than .75 * MaxRtrAdvInterval" (6.2.1).
      ∧ 3 ≤ s.minRtrAdvInterval ∧ 4 * s.minRtrAdvInterval ≤ 3 * s.maxRtrAdvInterval
      -- AdvDefaultLifetime "MUST be either zero or between
      -- MaxRtrAdvInterval and 9000 seconds" (RFC 4861 section 6.2.1). With
      -- RFC 8319 section 4: "change 9000 to 65535 seconds".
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
      -- Target "MUST NOT be a multicast address" (RFC 4861 section 4.3).
      -- Neither the unspecified address nor the loopback address may be
      -- sent or targeted on the wire (RFC 4291 sections 2.5.2 and 2.5.3,
      -- quoted verbatim above).
      ∧ isMulticast target = false
      ∧ isUnspecified target = false
      ∧ isLoopback target = false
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

-- RFC 2464 sections 2 to 7, verbatim:
--
-- 2.  Maximum Transmission Unit
--
--    The default MTU size for IPv6 [IPV6] packets on an Ethernet is 1500
--    octets.  This size may be reduced by a Router Advertisement [DISC]
--    containing an MTU option which specifies a smaller MTU, or by manual
--    configuration of each node.  If a Router Advertisement received on an
--    Ethernet interface has an MTU option specifying an MTU larger than
--    1500, or larger than a manually configured value, that MTU option may
--    be logged to system management but must be otherwise ignored.
--
--    For purposes of this document, information received from DHCP is
--    considered "manually configured" and the term Ethernet includes
--    CSMA/CD and full-duplex subnetworks based on ISO/IEC 8802-3, with
--    various data rates.
--
-- 3.  Frame Format
--
--    IPv6 packets are transmitted in standard Ethernet frames.  The
--    Ethernet header contains the Destination and Source Ethernet
--    addresses and the Ethernet type code, which must contain the value
--    86DD hexadecimal.  The data field contains the IPv6 header followed
--    immediately by the payload, and possibly padding octets to meet the
--    minimum frame size for the Ethernet link.
--
--                      0                   1
--                      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5
--                     +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--                     |          Destination          |
--                     +-                             -+
--                     |            Ethernet           |
--                     +-                             -+
--                     |            Address            |
--                     +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--                     |             Source            |
--                     +-                             -+
--                     |            Ethernet           |
--                     +-                             -+
--                     |            Address            |
--                     +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--                     |1 0 0 0 0 1 1 0 1 1 0 1 1 1 0 1|
--                     +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--                     |             IPv6              |
--                     +-                             -+
--                     |            header             |
--                     +-                             -+
--                     |             and               |
--                     +-                             -+
--                     /            payload ...        /
--                     +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--
--                     (Each tic mark represents one bit.)
--
-- 4.  Stateless Autoconfiguration
--
--    The Interface Identifier [AARCH] for an Ethernet interface is based
--    on the EUI-64 identifier [EUI64] derived from the interface's built-
--    in 48-bit IEEE 802 address.  The EUI-64 is formed as follows.
--    (Canonical bit order is assumed throughout.)
--
--    The OUI of the Ethernet address (the first three octets) becomes the
--    company_id of the EUI-64 (the first three octets).  The fourth and
--    fifth octets of the EUI are set to the fixed value FFFE hexadecimal.
--    The last three octets of the Ethernet address become the last three
--    octets of the EUI-64.
--
--    The Interface Identifier is then formed from the EUI-64 by
--    complementing the "Universal/Local" (U/L) bit, which is the next-to-
--    lowest order bit of the first octet of the EUI-64.  Complementing
--    this bit will generally change a 0 value to a 1, since an interface's
--    built-in address is expected to be from a universally administered
--    address space and hence have a globally unique value.  A universally
--    administered IEEE 802 address or an EUI-64 is signified by a 0 in the
--    U/L bit position, while a globally unique IPv6 Interface Identifier
--    is signified by a 1 in the corresponding position.  For further
--    discussion on this point, see [AARCH].
--
--    For example, the Interface Identifier for an Ethernet interface whose
--    built-in address is, in hexadecimal,
--
--                              34-56-78-9A-BC-DE
--
--    would be
--
--                          36-56-78-FF-FE-9A-BC-DE.
--
--    A different MAC address set manually or by software should not be
--    used to derive the Interface Identifier.  If such a MAC address must
--    be used, its global uniqueness property should be reflected in the
--    value of the U/L bit.
--
--    An IPv6 address prefix used for stateless autoconfiguration [ACONF]
--    of an Ethernet interface must have a length of 64 bits.
--
-- 5.  Link-Local Addresses
--
--    The IPv6 link-local address [AARCH] for an Ethernet interface is
--    formed by appending the Interface Identifier, as defined above, to
--    the prefix FE80::/64.
--
--        10 bits            54 bits                  64 bits
--      +----------+-----------------------+----------------------------+
--      |1111111010|         (zeros)       |    Interface Identifier    |
--      +----------+-----------------------+----------------------------+
--
-- 6.  Address Mapping -- Unicast
--
--    The procedure for mapping IPv6 unicast addresses into Ethernet link-
--    layer addresses is described in [DISC].  The Source/Target Link-layer
--    Address option has the following form when the link layer is
--    Ethernet.
--
--                     0                   1
--                     0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5
--                    +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--                    |     Type      |    Length     |
--                    +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--                    |                               |
--                    +-          Ethernet           -+
--                    |                               |
--                    +-           Address           -+
--                    |                               |
--                    +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--
--    Option fields:
--
--    Type        1 for Source Link-layer address.
--                2 for Target Link-layer address.
--
--    Length      1 (in units of 8 octets).
--
--    Ethernet Address
--                The 48 bit Ethernet IEEE 802 address, in canonical bit
--                order.  This is the address the interface currently
--                responds to, and may be different from the built-in
--                address used to derive the Interface Identifier.
--
-- 7.  Address Mapping -- Multicast
--
--    An IPv6 packet with a multicast destination address DST, consisting
--    of the sixteen octets DST[1] through DST[16], is transmitted to the
--    Ethernet multicast address whose first two octets are the value 3333
--    hexadecimal and whose last four octets are the last four octets of
--    DST.
--
--                   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--                   |0 0 1 1 0 0 1 1|0 0 1 1 0 0 1 1|
--                   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--                   |   DST[13]     |   DST[14]     |
--                   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--                   |   DST[15]     |   DST[16]     |
--                   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--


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
for IPv6 [IPV6] packets on an Ethernet is 1500 octets.  This size may be
reduced by a Router Advertisement [DISC] containing an MTU option which
specifies a smaller MTU, or by manual configuration of each node." (RFC
2464 section 2). The link MTU is therefore at most 1500, and no packet
longer than it is sent (RFC 8200 section 5). "The data field contains the
IPv6 header followed immediately by the payload, and possibly padding octets
to meet the minimum frame size" (RFC 2464 section 3). -/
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

/-- RFC 2464 section 5: "The IPv6 link-local address [AARCH] for an Ethernet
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

/-- Positive witness of `Arp.EthFrameFor`'s tag rule: Y's reply to X, in an
untagged frame to X's hardware address. -/
theorem ethFrameFor_reply_untagged :
    Arp.EthFrameFor yMac.toList arpReply (some xMac.toList)
      ⟨xMac, yMac, none, .typed Eth.etherTypeArp (Arp.bytes arpReply)⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Negative witness: the same reply on VLAN 7 (R4-L14) is not one RFC 826
allows the station to send. -/
theorem ethFrameFor_reply_tagged_refused :
    ¬ Arp.EthFrameFor yMac.toList arpReply (some xMac.toList)
      ⟨xMac, yMac, some ⟨0, false, 7⟩, .typed Eth.etherTypeArp (Arp.bytes arpReply)⟩ := by
  rintro ⟨-, -, -, h⟩
  cases h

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
    by decide +kernel, by simp, rfl, by decide, by decide, by decide, by decide, ?_⟩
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
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dest⟩ := h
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
    by decide, by decide, by decide, by decide, ?_⟩
  exact ⟨Or.inl ⟨rfl, rfl⟩, by decide, rfl, by decide, by decide, by decide, by decide,
    Or.inr ⟨by decide, by decide⟩, by simp, by simp, rfl⟩

set_option maxRecDepth 8192 in
/-- RFC 8319 section 4: 65535 seconds is allowed for both. -/
example : Nd.Encodes (advertiser 65535) .none (.ra (some 64) false false 65535 none none) []
    raIp raLongest := by
  refine ⟨advertiser_wellFormed _, by decide, by decide, by decide, by decide, by decide,
    by simp only [Nd.fixedReservedZero, Nd.Body.kind]; decide, by decide +kernel, by simp, rfl,
    by decide, by decide, by decide, by decide, ?_⟩
  exact ⟨Or.inl ⟨rfl, rfl⟩, by decide, rfl, by decide, by decide, by decide, by decide,
    Or.inr ⟨by decide, by decide⟩, by simp, by simp, rfl⟩

/-- RFC 8319 section 4: no advertisement has a MaxRtrAdvInterval or a
nonzero Router Lifetime above 65535 seconds. -/
theorem ra_ceilings {s : Nd.Sender} {cause : Nd.Cause} {hop : Option Nat}
    {managed other : Bool} {lifetime : Nat} {reachable retrans : Option Nat}
    {opts : List Nd.RawOption} {ip : Nd.IpFields} {icmp : Bytes}
    (h : Nd.Encodes s cause (.ra hop managed other lifetime reachable retrans) opts ip icmp) :
    4 ≤ s.maxRtrAdvInterval ∧ s.maxRtrAdvInterval ≤ 65535 ∧ lifetime ≤ 65535 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, low, high, -, -, life, -⟩ := h
  exact ⟨low, high, by omega⟩

/-- RFC 4861 section 6.2.1: MinRtrAdvInterval "MUST be no less than 3
seconds and no greater than .75 * MaxRtrAdvInterval" for every interface
that sends a Router Advertisement. -/
theorem ra_min_interval {s : Nd.Sender} {cause : Nd.Cause} {hop : Option Nat}
    {managed other : Bool} {lifetime : Nat} {reachable retrans : Option Nat}
    {opts : List Nd.RawOption} {ip : Nd.IpFields} {icmp : Bytes}
    (h : Nd.Encodes s cause (.ra hop managed other lifetime reachable retrans) opts ip icmp) :
    3 ≤ s.minRtrAdvInterval ∧ 4 * s.minRtrAdvInterval ≤ 3 * s.maxRtrAdvInterval := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, low, high, -⟩ := h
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

/-! ## Every frame and every ND message has a permitted result

The receive relations of Parts 1 and 3 leave no input without an allowed
result. The choices they leave open stay open: the frame capacity and
maximum-size enforcement on receive (`Eth.Receives`), and the options a host
may ignore (`Nd.mayIgnore`). -/

/-- Every frame has a permitted receive result: the envelope capacity with
the maximum enforced is one choice (IEEE 802.3 clauses 3.2.7, 4.2.4.2.1). -/
theorem eth_receives_total (b : Bytes) : ∃ out, Eth.Receives b out :=
  ⟨_, .envelope, true, rfl⟩

/-- Every ICMPv6 message has a permitted ND outcome for a well-formed
receiver. -/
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

end Link

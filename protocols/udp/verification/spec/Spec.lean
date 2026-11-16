/-
UDP wire specification, written from the RFC text alone.

Sources:
* RFC 768, User Datagram Protocol: header format, fields, Length,
  checksum, the IPv4 pseudo-header, the zero checksum, protocol 17.
* RFC 8200, section 8.1, Upper-Layer Checksums: the IPv6 pseudo-header,
  the Routing header destination, the length used, the mandatory IPv6
  UDP checksum and the discard of zero checksums.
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
  SHOULD to log a discarded zero IPv6 checksum (`ReceiveRecommended`),
* exactly which byte strings a sender may produce (`Encodes`).

Left out, with the reason for each:
* IPv6 jumbograms (RFC 2675: UDP Length zero with a Jumbo Payload
  option). RFC 2675 is not one of the RFCs this spec covers; under
  RFC 768 a Length below eight is invalid, and that is what is stated.
* IPv6 zero-checksum mode (RFC 8200 8.1, last bullet). It exists only
  for "protocols that use UDP as a tunnel encapsulation", and "Any node
  implementing zero-checksum mode must follow the requirements specified
  in ... [RFC6936]". A stock UDP stack carries no tunnel encapsulation,
  so the mode is not part of this scope at all. Without it, RFC 8200 8.1
  applies with no exception: an IPv6 sender always computes the checksum,
  and an IPv6 receiver always discards a zero checksum.
* ICMP Port Unreachable on a datagram to a closed port (RFC 1122
  4.1.3.1, a SHOULD) and the passing of ICMP errors and IP options to
  the application (RFC 1122 4.1.3.2, 4.1.3.3). These are behavior of
  the port table and the ICMP module, not the UDP wire format.
* The classification of source addresses as invalid (broadcast,
  multicast; RFC 1122 4.1.3.6 by way of 3.2.1.3) and the rule that a
  sender's source address is one of its own (RFC 1122 4.1.3.6). The
  classification belongs to the IP address rules, and RFC 1122 lets the
  IP layer enforce it. The spec takes the classification as an input
  (`RecvCtx.sourceInvalid`) and states the UDP rule: such a datagram is
  not delivered.
* The choice of the final destination when an IPv6 Routing header is
  present (RFC 8200 8.1, first bullet). The IP layer supplies the
  address; `IpAddrs.dst` is documented to be the final destination.
-/

namespace Udp

/-! ## Octets and big-endian integers -/

/-- An octet string on the wire. -/
abbrev Bytes := List UInt8

/-- A 16-bit field read in network byte order (most significant octet
first), the order of the RFC 768 header diagram. -/
def be16 (hi lo : UInt8) : Nat := hi.toNat * 256 + lo.toNat

/-- The two octets of a 16-bit value in network byte order. Only used
on values below 65536. -/
def u16be (n : Nat) : Bytes := [UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)]

/-- The four octets of a 32-bit value in network byte order (RFC 8200
8.1: the IPv6 pseudo-header's 32-bit Upper-Layer Packet Length). -/
def u32be (n : Nat) : Bytes :=
  [UInt8.ofNat (n / 16777216 % 256), UInt8.ofNat (n / 65536 % 256),
   UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)]

/-! ## IP context -/

/-- UDP's protocol number in IPv4 and its Next Header value in IPv6
(RFC 768, "Protocol Number": "This is protocol 17"; RFC 8200 8.1:
"17 for UDP"). -/
def protocolNumber : UInt8 := 17

/-- The addresses the UDP module learns from the IP header (RFC 768,
"IP Interface"). For IPv6, `dst` is the final destination: at the
originating node the last element of any Routing header, at the
recipient the Destination Address of the IPv6 header (RFC 8200 8.1). -/
inductive IpAddrs where
  /-- IPv4: 32-bit source and destination addresses (RFC 768). -/
  | v4 (src dst : Bytes) (hs : src.length = 4) (hd : dst.length = 4)
  /-- IPv6: 128-bit source and destination addresses (RFC 8200 8.1). -/
  | v6 (src dst : Bytes) (hs : src.length = 16) (hd : dst.length = 16)

/-- Whether the datagram travels over IPv6. -/
def IpAddrs.isV6 : IpAddrs → Bool
  | .v4 .. => false
  | .v6 .. => true

/-- The destination address. -/
def IpAddrs.dst : IpAddrs → Bytes
  | .v4 _ d _ _ => d
  | .v6 _ d _ _ => d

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
  | .v4 s d _ _, len => s ++ d ++ [0, protocolNumber] ++ u16be len
  | .v6 s d _ _, len => s ++ d ++ u32be len ++ [0, 0, 0, protocolNumber]

/-! ## The checksum (RFC 768 "Fields", RFC 9293 3.1) -/

/-- The 16-bit words of an octet string, padded with a zero octet at the
end if necessary "to make a multiple of two octets" (RFC 768). -/
def words : Bytes → List Nat
  | [] => []
  | [a] => [be16 a 0]
  | a :: b :: rest => be16 a b :: words rest

/-- One's complement addition of two 16-bit values: add, and fold the
carry out of bit 15 back into bit 0 (end-around carry). -/
def onesAdd (a b : Nat) : Nat :=
  let s := a + b
  if s ≥ 65536 then s - 65535 else s

/-- The one's complement sum of a list of 16-bit words. -/
def onesSum (ws : List Nat) : Nat := ws.foldl onesAdd 0

/-- The 16-bit one's complement of a 16-bit value. -/
def onesComplement (x : Nat) : Nat := 65535 - x

/-- Replace the checksum field (octets 6 and 7) with zeros, as done
while computing the checksum (RFC 9293 3.1, which RFC 768 adopts:
"This checksum procedure is the same as is used in TCP"). -/
def zeroChecksumField (dg : Bytes) : Bytes := dg.take 6 ++ [0, 0] ++ dg.drop 8

/-- The checksum of a datagram `dg` (header and data, exactly Length
octets): "the 16-bit one's complement of the one's complement sum of a
pseudo header of information from the IP header, the UDP header, and
the data, padded with zero octets at the end (if necessary)" (RFC 768),
with the checksum field taken as zero (RFC 9293 3.1). The pseudo-header
length is `dg.length`, which equals the Length field of a valid
datagram. -/
def computedChecksum (addrs : IpAddrs) (dg : Bytes) : Nat :=
  onesComplement (onesSum (words (pseudoHeader addrs dg.length ++ zeroChecksumField dg)))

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

/-- The four 16-bit fields of the 8-octet UDP header, in wire order. -/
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

/-- Read the header from the first eight octets. `none` exactly when
fewer than eight octets are present. -/
def parseHeader : Bytes → Option Header
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
    some { srcPort := be16 b0 b1, dstPort := be16 b2 b3,
           length := be16 b4 b5, checksum := be16 b6 b7 }
  | _ => none

/-- The datagram proper: "Length is the length in octets of this user
datagram including this header and the data" (RFC 768). Octets of the
IP payload past Length are not part of the datagram. -/
def datagramBytes (b : Bytes) (h : Header) : Bytes := b.take h.length

/-- The data octets: everything in the datagram after the header. -/
def datagramData (b : Bytes) (h : Header) : Bytes := (datagramBytes b h).drop headerLen

/-! ## Meaning of a datagram -/

/-- The meaning of the Source Port field: "an optional field, when
meaningful, it indicates the port of the sending process, and may be
assumed to be the port to which a reply should be addressed in the
absence of any other information. If not used, a value of zero is
inserted" (RFC 768). -/
def replyPort (srcPort : Nat) : Option Nat := if srcPort = 0 then none else some srcPort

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

/-! ## Receiving -/

/-- What the receiver knows besides the octets. -/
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
  refuseNoChecksum : Bool

/-- Why a receiver discards an input. UDP defines no error codes on the
wire: every rejection is a silent discard (RFC 1122 4.1.3.4 for
checksums). These name the rule that applies. -/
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
  /-- Zero checksum over IPv6: "IPv6 receivers must discard UDP packets
  containing a zero checksum" (RFC 8200 8.1). -/
  | zeroChecksumIPv6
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

/-- The outcome of receiving one IP payload. A rejection records whether
the receiver logged it (RFC 8200 8.1: "should log the error" for a zero
IPv6 checksum). -/
inductive Outcome where
  | accept (d : Delivered)
  | reject (e : RecvError) (logged : Bool)

/-- Length is consistent with the octets present: at least the header
size and at most the octets IP delivered (RFC 768). -/
def LengthOk (b : Bytes) (h : Header) : Prop :=
  headerLen ≤ h.length ∧ h.length ≤ b.length

/-- Zero checksums are permitted over IPv4 only (RFC 768: "An all zero
transmitted checksum value means that the transmitter generated no
checksum"), never over IPv6 (RFC 8200 8.1: "IPv6 receivers must discard
UDP packets containing a zero checksum"). -/
def ZeroChecksumPermitted (ctx : RecvCtx) : Prop :=
  ctx.addrs.isV6 = false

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
        ctx.addrs.isV6 = true
  | .noChecksumRefused =>
      ∃ h, parseHeader b = some h ∧ h.checksum = noChecksum ∧ ZeroChecksumPermitted ctx ∧
        ctx.refuseNoChecksum = true
  | .invalidSource => ctx.sourceInvalid = true

/-- Accepting `b` as `d` is allowed exactly when the header is present,
Length is consistent, the source is valid, the checksum is either
present and correct or absent where absence is permitted and the
application has not asked to discard such datagrams, and `d` is the
datagram's meaning. Octets IP delivered past Length are not part of the
datagram ("Length is the length in octets of this user datagram
including this header and the data", RFC 768): they are ignored, and no
rule allows discarding a datagram because of them. -/
def AcceptAllowed (ctx : RecvCtx) (b : Bytes) (d : Delivered) : Prop :=
  ∃ h, parseHeader b = some h ∧ LengthOk b h ∧ ctx.sourceInvalid = false ∧
    ((h.checksum ≠ noChecksum ∧ ChecksumMatches ctx b h ∧ d.checksummed = true) ∨
     (h.checksum = noChecksum ∧ ZeroChecksumPermitted ctx ∧ ctx.refuseNoChecksum = false ∧
       d.checksummed = false)) ∧
    d.srcPort = replyPort h.srcPort ∧ d.dstPort = h.dstPort ∧ d.data = datagramData b h ∧
    d.addrs = ctx.addrs

/-- The receive rule: outcome `o` for IP payload `b` is allowed by the
RFCs. Every input has at least one allowed outcome (`receive_total`). -/
def Receive (ctx : RecvCtx) (b : Bytes) : Outcome → Prop
  | .accept d => AcceptAllowed ctx b d
  | .reject e _ => RejectAllowed ctx b e

/-- The receive rule with its SHOULD added: an allowed outcome, and a
discard for a zero checksum over IPv6 is logged. "IPv6 receivers must
discard UDP packets containing a zero checksum and should log the
error" (RFC 8200 8.1). Being a SHOULD, `Receive` alone permits either
choice; this is the recommended behavior. No other UDP rejection
carries a logging rule in these RFCs, so logging there is free. -/
def ReceiveRecommended (ctx : RecvCtx) (b : Bytes) (o : Outcome) : Prop :=
  Receive ctx b o ∧ o ≠ .reject .zeroChecksumIPv6 false

/-! ## Sending -/

/-- A datagram an application asks to send (RFC 768, "User Interface":
"specifying the data, source and destination ports and addresses"). -/
structure Datagram where
  /-- Zero when not used (RFC 768). -/
  srcPort : Nat
  dstPort : Nat
  data : Bytes

/-- What the sender knows besides the datagram. -/
structure SendCtx where
  /-- Source and final destination addresses (RFC 8200 8.1). -/
  addrs : IpAddrs
  /-- The application turned checksums off. "An application MAY
  optionally be able to control whether a UDP checksum will be
  generated, but it MUST default to checksumming on" (RFC 1122
  4.1.3.4), so the default is `false`. Over IPv6 it has no effect:
  "whenever originating a UDP packet, an IPv6 node must compute a UDP
  checksum" (RFC 8200 8.1). -/
  checksumOff : Bool

/-- The sender may place zero in the Checksum field only over IPv4 and
only when the application turned checksums off (RFC 1122 4.1.3.4,
RFC 768). Never over IPv6: "whenever originating a UDP packet, an IPv6
node must compute a UDP checksum" (RFC 8200 8.1). -/
def MayOmitChecksum (ctx : SendCtx) : Prop :=
  ctx.addrs.isV6 = false ∧ ctx.checksumOff = true

/-- The header and data with a given Checksum field value. -/
def layout (d : Datagram) (checksum : Nat) : Bytes :=
  u16be d.srcPort ++ u16be d.dstPort ++ u16be (headerLen + d.data.length) ++
    u16be checksum ++ d.data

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
    (x = transmittedChecksum (computedChecksum ctx.addrs (layout d 0)) ∨
     (x = noChecksum ∧ MayOmitChecksum ctx))

/-! ## Facts about the spec itself -/

/-- Every input has an allowed outcome, so the receive rule never
leaves an input without an answer. -/
theorem receive_total (ctx : RecvCtx) (b : Bytes) : ∃ o, Receive ctx b o := by
  cases hs : ctx.sourceInvalid
  · cases hp : parseHeader b with
    | none => exact ⟨.reject .truncatedHeader true, hp⟩
    | some h =>
      by_cases hmin : h.length < headerLen
      · exact ⟨.reject .lengthBelowMinimum true, h, hp, hmin⟩
      by_cases hmax : b.length < h.length
      · exact ⟨.reject .lengthExceedsPayload true, h, hp, hmax⟩
      have hl : LengthOk b h := ⟨by omega, by omega⟩
      by_cases hz : h.checksum = noChecksum
      · by_cases hperm : ZeroChecksumPermitted ctx
        · cases hr : ctx.refuseNoChecksum
          · exact ⟨.accept (Delivered.mk (replyPort h.srcPort) h.dstPort (datagramData b h) ctx.addrs false),
              h, hp, hl, hs, Or.inr ⟨hz, hperm, hr, rfl⟩, rfl, rfl, rfl, rfl⟩
          · exact ⟨.reject .noChecksumRefused true, h, hp, hz, hperm, hr⟩
        · refine ⟨.reject .zeroChecksumIPv6 true, h, hp, hz, ?_⟩
          cases h6 : ctx.addrs.isV6
          · exact absurd h6 hperm
          · rfl
      · by_cases hm : ChecksumMatches ctx b h
        · exact ⟨.accept (Delivered.mk (replyPort h.srcPort) h.dstPort (datagramData b h) ctx.addrs true),
            h, hp, hl, hs, Or.inl ⟨hz, hm, rfl⟩, rfl, rfl, rfl, rfl⟩
        · exact ⟨.reject .checksumMismatch true, h, hp, hl, hz, hm⟩
  · exact ⟨.reject .invalidSource true, hs⟩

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
  RecvCtx.mk exAddrs false refuse
private def exDatagram : Datagram := { srcPort := 1234, dstPort := 53, data := [97, 98, 99] }

example : computedChecksum exAddrs (layout exDatagram 0) = 0x4A37 := by decide

example : Encodes { addrs := exAddrs, checksumOff := false }
    exDatagram (layout exDatagram 0x4A37) :=
  ⟨by decide, by decide, by decide, 0x4A37, rfl, Or.inl (by decide)⟩

/-- The receiver accepts the example datagram with its data, and the
same octets with one data octet changed are a checksum mismatch. -/
example : Receive (exRecvCtx false)
    (layout exDatagram 0x4A37)
    (.accept (Delivered.mk (some 1234) 53 [97, 98, 99] exAddrs true)) :=
  ⟨⟨1234, 53, 11, 0x4A37⟩, by decide, ⟨by decide, by decide⟩, rfl,
    Or.inl ⟨by decide, by decide, rfl⟩, rfl, rfl, by decide, rfl⟩

example : Receive (exRecvCtx false)
    (layout { exDatagram with data := [97, 98, 100] } 0x4A37) (.reject .checksumMismatch false) :=
  ⟨⟨1234, 53, 11, 0x4A37⟩, by decide, ⟨by decide, by decide⟩, by decide, by decide⟩

/-- Over IPv4 with the default setting, the same datagram sent without a
checksum is accepted, unchecked, and discarding it for its missing
checksum is not allowed; with `refuseNoChecksum` set it may be. -/
example : Receive (exRecvCtx false)
    (layout exDatagram 0)
    (.accept (Delivered.mk (some 1234) 53 [97, 98, 99] exAddrs false)) :=
  ⟨⟨1234, 53, 11, 0⟩, by decide, ⟨by decide, by decide⟩, rfl,
    Or.inr ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, by decide, rfl⟩

example : ¬ Receive (exRecvCtx false)
    (layout exDatagram 0) (.reject .noChecksumRefused false) := by
  rintro ⟨_, _, _, _, h⟩
  exact Bool.false_ne_true h

example : Receive (exRecvCtx true)
    (layout exDatagram 0) (.reject .noChecksumRefused false) :=
  ⟨⟨1234, 53, 11, 0⟩, by decide, rfl, rfl, rfl⟩

/-- A zero Source Port is delivered as no reply port, never as port 0. -/
example : Receive (exRecvCtx false)
    (layout { exDatagram with srcPort := 0 } 0)
    (.accept (Delivered.mk none 53 [97, 98, 99] exAddrs false)) :=
  ⟨⟨0, 53, 11, 0⟩, by decide, ⟨by decide, by decide⟩, rfl,
    Or.inr ⟨rfl, rfl, rfl, rfl⟩, by decide, rfl, by decide, rfl⟩

example : ¬ Receive (exRecvCtx false)
    (layout { exDatagram with srcPort := 0 } 0)
    (.accept (Delivered.mk (some 0) 53 [97, 98, 99] exAddrs false)) := by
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
    (.accept (Delivered.mk (some 1234) 53 [97, 98, 99] exAddrs true)) :=
  ⟨⟨1234, 53, 11, 0x4A37⟩, by decide, ⟨by decide, by decide⟩, rfl,
    Or.inl ⟨by decide, by decide, rfl⟩, rfl, rfl, by decide, rfl⟩

example (e : RecvError) : ¬ RejectAllowed (exRecvCtx false) (layout exDatagram 0x4A37 ++ [1, 2]) e := by
  have hp : parseHeader (layout exDatagram 0x4A37 ++ [1, 2]) = some ⟨1234, 53, 11, 0x4A37⟩ := by
    decide
  cases e
  · simp [RejectAllowed, hp]
  · simp [RejectAllowed, hp, headerLen]
  · simp [RejectAllowed, hp]; decide
  · rintro ⟨h, hh, _, _, hm⟩
    rw [hp] at hh; cases hh; exact hm (by decide)
  · rintro ⟨_, _, _, h6⟩; cases h6
  · rintro ⟨_, _, _, _, hr⟩; cases hr
  · intro h; cases h

private def exAddrs6 : IpAddrs :=
  .v6 (List.replicate 15 0 ++ [1]) (List.replicate 15 0 ++ [2]) rfl rfl

/-- Over IPv6 a zero checksum is never accepted, and a sender never
omits the checksum, whatever the application asked. -/
example (d : Delivered) (refuse : Bool) :
    ¬ Receive (RecvCtx.mk exAddrs6 false refuse) (layout exDatagram 0) (.accept d) := by
  rintro ⟨h, hp, _, _, (⟨hz, _⟩ | ⟨_, h6, _⟩), _⟩
  · have e : parseHeader (layout exDatagram 0) = some ⟨1234, 53, 11, 0⟩ := by decide
    rw [e] at hp; cases hp; exact hz rfl
  · cases h6

example (off : Bool) : ¬ MayOmitChecksum { addrs := exAddrs6, checksumOff := off } := by
  rintro ⟨h6, _⟩; cases h6

end Udp

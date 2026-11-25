import IpWireSpec

/-!
# IPv4 and IPv6 optional extensions: ESP plaintext and RFC 4884 encodings

The wire encodings of two optional extensions that the Fictionet stack does
not implement yet. They are kept, not deleted: the stack is meant to cover
them later.

* RFC 4303 sections 2.4 to 2.6, the ESP plaintext: Payload Data, Padding, Pad
  Length and Next Header, the octets a sender encrypts (`EspPlaintextEncodes`).
  The stack has no ESP transform. Its IPv6 encoder checks only the ESP
  header it sends after the extension chain, which is a rule of the core wire
  spec (`EspEncodes` in `IpWireSpec`), and its IP layer treats ESP as a Next
  Header value.
* RFC 4884, multi-part ICMP messages: what a sender emits when it appends an
  ICMP Extension Structure to an ICMPv4 or ICMPv6 error
  (`IcmpExtensionEncodes`, `Icmp4ExtendedEncodes`, `Icmp6ExtendedEncodes`).
  The stack sends no extensions. Receiving them is core: routers send ICMP
  errors with extensions, so the receive-side reading of the length attribute
  and of the structure (`icmpMultipart`, `icmpExtensionMeaning`) stays in
  `IpWireSpec`.

The rules of the core wire format are in `IpWireSpec`; the host, router and
layer rules in `IpProtoSpec`, which imports this module.
-/

namespace FictionetSpec.Ip

/- RFC text (verbatim):
RFC 4303 2.4:
  o If an encryption algorithm is employed that requires the
    plaintext to be a multiple of some number of bytes, e.g.,
    the block size of a block cipher, the Padding field is used
    to fill the plaintext (consisting of the Payload Data,
    Padding, Pad Length, and Next Header fields) to the size
    required by the algorithm.
-/
/-- The encryption transform specifies any algorithm-specific padding. Without
such a convention RFC 4303 section 2.4 requires 1,2,...,Pad Length. Block
alignment excludes IV; ICV alignment includes it (section 2.4). The next-layer
header is aligned to four/eight octets for IPv4/IPv6 (section 2.3). -/
def EspPlaintextEncodes (ipv6 : Bool) (ivLength blockSize : Nat) (defaultPadding : Bool)
    (p : EspPlaintext) (b : Bytes) : Prop :=
  espPlaintextMeaning b = some p ∧ p.padding.length ≤ 255 ∧ blockSize > 0 ∧
  b.length % blockSize = 0 ∧ (ivLength + b.length) % 4 = 0 ∧
  (8 + ivLength) % (if ipv6 then 8 else 4) = 0 ∧
  (defaultPadding = true →
    p.padding = (List.range p.padding.length).map (fun i => UInt8.ofNat (i + 1))) ∧
  b = p.payload ++ p.padding ++ [UInt8.ofNat p.padding.length, UInt8.ofNat p.nextHeader.toNat]

/- RFC text (verbatim):
RFC 4884 7:
  Checksum: 16 bits

  The one's complement of the one's complement sum of the data
  structure, with the checksum field replaced by zero for the
  purpose of computing the checksum.  An all-zero value means that
  no checksum was transmitted.  See Section 5.2 for a description of
  how this field is used.
-/
/-- `e` is what a sender appends for the structure `x`. It has at least one
object, each a whole number of 32-bit words whose length fits the 16-bit
field. The checksum is "The one's complement of the one's complement sum of
the data structure, with the checksum field replaced by zero for the purpose
of computing the checksum. An all-zero value means that no checksum was
transmitted", so the field holds that sum or zero. -/
def IcmpExtensionEncodes (x : IcmpExtension) (e : Bytes) : Prop :=
  x.objects ≠ [] ∧
  (∀ o ∈ x.objects, o.payload.length % 4 = 0 ∧ 4 + o.payload.length ≤ 65535) ∧
  (e = withChecksum x.body 2 ∨ e = x.body)

/- RFC text (verbatim):
RFC 4884 Abstract:
  This document further redefines the above mentioned ICMP messages by
  specifying a length attribute.  All of the currently defined ICMP
  messages to which an extension structure can be appended include an
  "original datagram" field.  The "original datagram" field contains
  the initial octets of the datagram that elicited the ICMP error
  message.  Although the original datagram field is of variable length,
  the ICMP message does not include a field that specifies its length.
  Therefore, in order to facilitate message parsing, this document
  allocates eight previously reserved bits to reflect the length of the
  "original datagram" field.

RFC 4884 4.1:
  Figure 1: ICMPv4 Destination Unreachable

  The syntax and semantics of all fields are unchanged from RFC 792.
  However, a length attribute is added to the second word.  The length
  attribute represents length of the padded "original datagram" field,
  measured in 32-bit words.
-/
/- RFC text (verbatim):
RFC 1812 4.3.2.3:
  Therefore, the ICMP datagram SHOULD contain as much of the original
  datagram as possible without the length of the ICMP datagram
  exceeding 576 bytes.
-/
/-- `m` is what a sender emits for the ICMPv4 message `x` with the extension
structure `ext` appended (RFC 4884 3, 4, 4.1-4.3, 4.6, 7), carried inside an
IPv4 header of `ipHeaderLen` octets (at least 20). `base` is the message
without it (`Icmp4Encodes`), of a type that takes extensions. `m` is `base`'s
8-octet header with the length attribute written in its sixth octet, the padded
"original datagram" field, and the structure; "The syntax and semantics of all
fields are unchanged from RFC 792", so nothing else differs and the ICMP
checksum covers the whole message. "the total length of the ICMP message,
including extensions, MUST NOT exceed the minimum reassembly buffer size"
(RFC 4884 7), 576 octets for the whole IPv4 datagram (RFC 1812 4.3.2.3, RFC 4884 4, 7). -/
def Icmp4ExtendedEncodes (x : Icmp4Message) (ext : IcmpExtension) (m : Bytes)
    (ipHeaderLen : Nat := 20) : Prop :=
  20 ≤ ipHeaderLen ∧
  ∃ base e, Icmp4Encodes x base ∧ icmp4Extensible (icmpType base) = true ∧
    IcmpExtensionEncodes ext e ∧
    let padded := icmpPaddedOriginal false (base.drop 8)
    padded.length / 4 ≤ 255 ∧
    m = withChecksum
      (overwrite (base.take 8) 5 [UInt8.ofNat (padded.length / 4)] ++ padded ++ e) 2 ∧
    ipHeaderLen + m.length ≤ 576

/- RFC text (verbatim):
RFC 4884 4:
  - ICMPv6 Parameter Problem (type = 4)

  These messages contain an "original datagram" field which represents
  the leading octets of the datagram to which the ICMP message is a
  response.  RFC 792 defines the "original datagram" field for ICMPv4
  messages.  In RFC 792, the "original datagram" field includes the IP
  header plus the next eight octets of the original datagram.
  [RFC1812] extends the "original datagram" field to contain as many
  octets as possible without causing the ICMP message to exceed the
  minimum IPv4 reassembly buffer size (i.e., 576 octets).  RFC 4443
  defines the "original datagram" field for ICMPv6 messages.  In RFC
  4443, the "original datagram" field always contained as many octets
  as possible without causing the ICMP message to exceed the minimum
  IPv6 MTU (i.e., 1280 octets).

RFC 4884 7:
  As stated above, the total length of the ICMP message, including
  extensions, MUST NOT exceed the minimum reassembly buffer size.
  Figure 6 depicts the ICMP Extension Header.

RFC 4884 3:
  When the ICMP Extension Structure is appended to an ICMPv6 message
  and that ICMPv6 message contains an "original datagram" field, the
  "original datagram" field MUST be zero padded to the nearest
  64-bit boundary.
-/
/- RFC text (verbatim):
RFC 4443 2.4:
  (c) Every ICMPv6 error message (type < 128) MUST include as much of
      the IPv6 offending (invoking) packet (the packet that caused the
      error) as possible without making the error message packet exceed
      the minimum IPv6 MTU [IPv6].
-/
/-- `m` is what an originator sends from `src` to `dst` for the ICMPv6 message
`x` with the extension structure `ext` appended (RFC 4884 3, 4, 4.4, 4.5, 4.6,
7), carried behind an IPv6 header and extension headers of `ipHeaderLen` octets
(at least 40): as `Icmp4ExtendedEncodes`, with the length attribute in the fifth
octet counting 64-bit words, the ICMPv6 pseudo-header checksum, and 1280 octets
as the minimum IPv6 MTU for the whole IPv6 packet (RFC 4443 2.4 (c), RFC 4884 4,
7). -/
def Icmp6ExtendedEncodes (src dst : BitVec 128) (x : Icmp6Message) (ext : IcmpExtension)
    (m : Bytes) (ipHeaderLen : Nat := 40) : Prop :=
  40 ≤ ipHeaderLen ∧
  ∃ base e, Icmp6Encodes src dst x base ∧ icmp6Extensible (icmpType base) = true ∧
    IcmpExtensionEncodes ext e ∧
    let padded := icmpPaddedOriginal true (base.drop 8)
    let body := overwrite (base.take 8) 4 [UInt8.ofNat (padded.length / 8)] ++ padded ++ e
    padded.length / 8 ≤ 255 ∧
    pseudoHeader6 src dst body.length nhIcmpv6 ++ m =
      withChecksum (pseudoHeader6 src dst body.length nhIcmpv6 ++ body) 42 ∧
    ipHeaderLen + m.length ≤ 1280

/-! ## RFC examples and rejection checks

The RFC diagrams leave addresses, payload octets and checksum values open.
These fixtures choose documentation addresses, zero TOS and explicit data.
Declared lengths, identifiers, TTLs, offsets and option boundaries come from
the diagrams. The checks use the spec's interpretation and error predicates.
-/

namespace RfcExamples

set_option maxRecDepth 4096

/-- RFC 4303 section 2.6: a dummy can carry opaque payload bytes while
retaining the ESP fixed header and plaintext trailer. The tag bytes here are
opaque; cryptographic validity belongs to the SA provider. -/
example :
    EspPlaintextEncodes false 0 4 true ⟨[42, 43], [], 59⟩ [42, 43, 0, 59] ∧
    EspEncodes ⟨256, 1, [42, 43, 0, 59, 0, 0, 0, 0]⟩
      [0, 0, 1, 0, 0, 0, 0, 1, 42, 43, 0, 59, 0, 0, 0, 0] := by
  unfold EspPlaintextEncodes EspEncodes
  decide +kernel

end RfcExamples

end FictionetSpec.Ip


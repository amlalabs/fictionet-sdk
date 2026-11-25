import IpWireSpec

/-!
# Receiving ICMP errors that carry an RFC 4884 extension structure

Routers append RFC 4884 extension structures to ICMP errors, and receivers
that know nothing about extensions must still understand those errors (RFC
4884 section 5, backwards compatibility): the original datagram field still
starts with the invoking packet's header and first octets, and a receiver
that ignores the length attribute still finds them there.

These witnesses take one ICMPv4 Time Exceeded and one ICMPv6 Time Exceeded
as a router sends them with an extension structure: the length attribute set
(ICMPv4 octet 5 = 32 words of 32 bits, ICMPv6 octet 4 = 16 words of 64 bits,
both 128 octets), the original datagram (an IPv4 or IPv6 header and the UDP
header from port 1234 to port 53) zero padded to 128 octets, then an
extension structure (version 2, a transmitted checksum, one 8-octet object),
and the message checksum over all of it. The wire spec accepts each one with
no receive error, reads it as a Time Exceeded whose quote starts with the
original datagram, finds protocol 17 in the quote, and, read the RFC 4884
way (`icmpMultipart`), separates the 128-octet original datagram from an
extension structure that parses. The negative witnesses: a length attribute
that runs past the message is an improperly specified length (RFC 4884 9),
and a changed extension octet breaks the message checksum, which covers the
whole message, the structure included.
-/

namespace FictionetSpec.Ip
namespace IcmpExtRecv

/-- The UDP header of the invoking IPv4 datagram: port 1234 to port 53,
Length 8, its checksum over the IPv4 pseudo-header. -/
def udpHeader4 : Bytes := [4, 210, 0, 53, 0, 8, 14, 160]

/-- The UDP header of the invoking IPv6 packet: port 1234 to port 53, Length 8,
its checksum over the IPv6 pseudo-header (RFC 8200 8.1: never zero). -/
def udpHeader6 : Bytes := [4, 210, 0, 53, 0, 8, 159, 98]

/-- The invoking IPv4 datagram: 192.0.2.1 to 198.51.100.2, TTL 1, UDP, with
its header checksum. -/
def original4 : Bytes :=
  [69, 0, 0, 28, 0, 1, 0, 0, 1, 17, 205, 153, 192, 0, 2, 1, 198, 51, 100, 2] ++ udpHeader4

/-- The invoking IPv6 packet: 2001:db8::1 to 2001:db8::2, Hop Limit 1, UDP. -/
def original6 : Bytes :=
  [96, 0, 0, 0, 0, 8, 17, 1,
   32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
   32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] ++ udpHeader6

/-- An extension structure (RFC 4884 7, 8): version 2, Reserved zero, its
checksum, and one object of Length 8, Class-Num 1, C-Type 1, four octets of
payload. -/
def extensionStructure : Bytes := [32, 0, 65, 89, 0, 8, 1, 1, 222, 173, 190, 239]

/-- ICMPv4 Time Exceeded, code 0, length attribute 32, the original datagram
padded to 128 octets, then the extension structure. -/
def timeExceeded4 : Bytes :=
  [11, 0, 225, 48, 0, 32, 0, 0] ++ original4 ++ List.replicate 100 0 ++ extensionStructure

/-- The error router 2001:db8::ff and the error's destination 2001:db8::1. -/
def router6 : BitVec 128 := 0x20010db80000000000000000000000ff
def host6 : BitVec 128 := 0x20010db8000000000000000000000001

/-- ICMPv6 Time Exceeded, code 0, length attribute 16, the original packet
padded to 128 octets, then the extension structure; checksum over the
pseudo-header from `router6` to `host6`. -/
def timeExceeded6 : Bytes :=
  [3, 0, 30, 207, 16, 0, 0, 0] ++ original6 ++ List.replicate 80 0 ++ extensionStructure

/-- The structure the extension octets carry. -/
def extension : IcmpExtension := ⟨[⟨1, 1, [222, 173, 190, 239]⟩]⟩

/-- RFC 792, RFC 1122 3.2.2 and RFC 4884 5: the ICMPv4 Time Exceeded with an
extension structure breaks no receive rule. -/
theorem timeExceeded4_accepted : ∀ e, ¬ Icmp4HasError timeExceeded4 e := by
  intro e
  cases e <;> simp only [Icmp4HasError, ChecksumVerifies] <;> decide +kernel

/-- It reads as a Time Exceeded whose quote is everything after the header:
the original datagram first, so its header and first eight data octets are
where RFC 792 puts them. -/
theorem timeExceeded4_meaning :
    icmp4Meaning timeExceeded4 =
      some (.timeExceeded 0 (original4 ++ List.replicate 100 0 ++ extensionStructure)) := by
  decide +kernel

/-- RFC 1122 3.2.2: the protocol taken from the quoted header is UDP. -/
theorem timeExceeded4_protocol : quotedProtocol (timeExceeded4.drop 8) = some 17 := by
  decide +kernel

/-- RFC 4884 5.4, 7, 9: the length attribute delimits exactly the 128-octet
original datagram field, and the rest is an extension structure that parses,
its checksum verifying. -/
theorem timeExceeded4_multipart :
    icmpMultipart false timeExceeded4 =
      some ⟨original4 ++ List.replicate 100 0, some extensionStructure⟩ ∧
    icmpExtensionMeaning extensionStructure = some extension := by
  decide +kernel

/-- RFC 4884 9, negative: with length attribute 38 (152 octets, more than the
140 after the header) the length is improperly specified and the message
has no reading as original datagram plus extension. -/
theorem timeExceeded4_length_past_end :
    icmpMultipart false ([11, 0, 225, 48, 0, 38, 0, 0] ++ original4 ++ List.replicate 100 0 ++
      extensionStructure) = none := by
  decide +kernel

/-- RFC 792 negative: the checksum covers the extension
structure too, so changing one of its octets makes the message one a
receiver must reject. -/
theorem timeExceeded4_extension_corrupt :
    Icmp4HasError ([11, 0, 225, 48, 0, 32, 0, 0] ++ original4 ++ List.replicate 100 0 ++
      [32, 0, 65, 89, 0, 8, 1, 1, 222, 173, 190, 238]) .badChecksum := by
  simp only [Icmp4HasError, ChecksumVerifies]
  decide +kernel

/-- RFC 4443 2.3, 2.4 and RFC 4884 5: the ICMPv6 Time Exceeded with an
extension structure breaks no receive rule. -/
theorem timeExceeded6_accepted : ∀ e, ¬ Icmp6HasError router6 host6 timeExceeded6 e := by
  intro e
  cases e <;> simp only [Icmp6HasError, Icmp6ChecksumVerifies, ChecksumVerifies] <;> decide +kernel

/-- It reads as a Time Exceeded whose invoking packet is everything after the
header, the original packet first. -/
theorem timeExceeded6_meaning :
    icmp6Meaning timeExceeded6 =
      some (.timeExceeded 0 (original6 ++ List.replicate 80 0 ++ extensionStructure)) := by
  decide +kernel

/-- RFC 4443 2.4 (d): the upper-layer protocol taken from the invoking packet
is UDP. -/
theorem timeExceeded6_protocol : invokingProtocol (timeExceeded6.drop 8) = some 17 := by
  decide +kernel

/-- RFC 4884 5.4, 7, 9 for ICMPv6. -/
theorem timeExceeded6_multipart :
    icmpMultipart true timeExceeded6 =
      some ⟨original6 ++ List.replicate 80 0, some extensionStructure⟩ := by
  decide +kernel

/-- RFC 4884 9, negative: length attribute 18 (144 octets, more than the 140
after the header) is improperly specified. -/
theorem timeExceeded6_length_past_end :
    icmpMultipart true ([3, 0, 30, 207, 18, 0, 0, 0] ++ original6 ++ List.replicate 80 0 ++
      extensionStructure) = none := by
  decide +kernel

/-- RFC 4443 2.3 negative: a changed extension octet breaks the checksum over
the pseudo-header and the whole message. -/
theorem timeExceeded6_extension_corrupt :
    Icmp6HasError router6 host6 ([3, 0, 30, 207, 16, 0, 0, 0] ++ original6 ++
      List.replicate 80 0 ++ [32, 0, 65, 89, 0, 8, 1, 1, 222, 173, 190, 238]) .badChecksum := by
  simp only [Icmp6HasError, Icmp6ChecksumVerifies, ChecksumVerifies]
  decide +kernel

end IcmpExtRecv
end FictionetSpec.Ip

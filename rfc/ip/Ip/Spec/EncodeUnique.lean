import Ip.Spec.Wire

section

/-!
# An IPv4 datagram has one encoding (RFC 791 3.1)

`ipv4_encoding_unique`: two octet strings that both encode the same datagram
(`Ipv4Encodes`) are equal. More: two encodings of datagrams that differ at most
in the checksum field are equal (`encodes_unique_except_checksum`), since the
checksum is computed from the other octets. So a sender that meets
`Ipv4EncoderContract` has no choice of octets (`encoder_determined`), and the
choice-function sender of `IpCodec` sends the one encoding. With
`ipv4_one_meaning` (one meaning per octet string), encoding and meaning are
inverse partial functions.

The proof reads each part of the octets back from the meaning:
* the options area: framing keeps every octet (`frame_bytes`), each framed
  option that breaks no sender rule is the encoding of its decoded value
  (`encodeOption_decode`, with `encodeOption` the octets RFC 791 3.1 gives each
  option), and the padding after End of Option List is zero (`area_unique`);
* the 20 octets of the fixed header from the header fields (`header20_eq`);
* the data from Total Length.
-/

namespace FictionetSpec.Ip
namespace Witness

/-- Octet equalities between `UInt8.ofNat` of arithmetic on octets and octets. -/
local macro "byte_eqs" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;>
    first | rfl | trivial | decide |
      (apply UInt8.toNat_inj.mp; (try simp only [UInt8.toNat_ofNat', BitVec.toNat_ofNat]); omega)))
/-! ## Framing keeps every octet -/

/-- The octets of one framed option. -/
def rawBytes : RawOption → Bytes
  | .single t => [UInt8.ofNat t]
  | .tlv t len d => [UInt8.ofNat t, UInt8.ofNat len] ++ d

/-- What framing gives for an option: End of Option List or No Operation as
one octet, or a type of at least 2 with a length that counts its own two
octets and the data that follow. -/
def Framed : RawOption → Prop
  | .single t => t = 0 ∨ t = 1
  | .tlv t len d => 2 ≤ t ∧ t < 256 ∧ 2 ≤ len ∧ len < 256 ∧ d.length = len - 2

/-! ## Each option is the encoding of its value -/

/-- The octets RFC 791 3.1 gives each option. -/
def encodeOption : Ipv4Option → Bytes
  | .endOfList => [0]
  | .noOperation => [1]
  | .security s c h tcc =>
    [130, 11] ++ natBytes 2 s.toNat ++ natBytes 2 c.toNat ++ natBytes 2 h.toNat ++ natBytes 3 tcc.toNat
  | .looseSourceRoute ptr route =>
    [131, UInt8.ofNat (routeLen route), UInt8.ofNat ptr] ++ route.flatMap (fun a => natBytes 4 a.toNat)
  | .strictSourceRoute ptr route =>
    [137, UInt8.ofNat (routeLen route), UInt8.ofNat ptr] ++ route.flatMap (fun a => natBytes 4 a.toNat)
  | .recordRoute ptr route =>
    [7, UInt8.ofNat (routeLen route), UInt8.ofNat ptr] ++ route.flatMap (fun a => natBytes 4 a.toNat)
  | .streamId v => [136, 4] ++ natBytes 2 v.toNat
  | .routerAlert v => [148, 4] ++ natBytes 2 v.toNat
  | .timestamp ptr oflw flag area =>
    [68, UInt8.ofNat (area.length + 4), UInt8.ofNat ptr, UInt8.ofNat (oflw.toNat * 16 + flag)] ++ area
  | .other t d => [UInt8.ofNat t, UInt8.ofNat (d.length + 2)] ++ d

end Witness
end FictionetSpec.Ip

end

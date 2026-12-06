import Aeneas
import Dns.Facts.ProtoSpec

/-! # The header the spec reads from an ID and a flag word

`header_of`: the header `Dns.decodeHeader` reads from the four octets of an
ID and a flag word, field by field (RFC 1035 4.1.1). -/

namespace DnsResponderError

/-- The header the spec reads from `id` and `F` (RFC 1035 4.1.1). -/
structure HeaderOf (id F : Nat) : Prop where
  id_val : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)).id.val = id
  qr : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)).qr = (F / 2 ^ 15 % 2 ^ 1 == 1)
  opcode_val : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)).opcode.val = F / 2 ^ 11 % 2 ^ 4
  aa : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)).aa = (F / 2 ^ 10 % 2 ^ 1 == 1)
  tc : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)).tc = (F / 2 ^ 9 % 2 ^ 1 == 1)
  rd : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)).rd = (F / 2 ^ 8 % 2 ^ 1 == 1)
  ra : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)).ra = (F / 2 ^ 7 % 2 ^ 1 == 1)
  z_val : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)).z.val = F / 2 ^ 4 % 2 ^ 3
  rcode_val : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)).rcode.val = F % 2 ^ 4

theorem header_of (id F : Nat) (hid : id < 2 ^ 16) (hF : F < 2 ^ 16) :
    HeaderOf id F := by
  refine {
    id_val := ?_, qr := ?_, opcode_val := ?_, aa := ?_, tc := ?_, rd := ?_, ra := ?_, z_val := ?_, rcode_val := ?_ }
  all_goals
    simp only [Dns.decodeHeader, Dns.beBytes, Dns.octet, Dns.be16, Dns.slice, Dns.beNat, Dns.bits,
      List.nil_append, List.cons_append]
    simp [Nat.toUInt8]
    try omega

end DnsResponderError

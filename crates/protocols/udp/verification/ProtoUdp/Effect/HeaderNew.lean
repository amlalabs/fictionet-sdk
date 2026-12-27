module

public import FictionetProtoUdp.Groups.udp_Header_new
public import FictionetProtoUdp.Groups.udp_HEADER_LEN
public import FictionetProtoUdpPz
import PzProofs
import all FictionetProtoUdp.Groups.udp_Header
import all FictionetProtoUdp.Groups.udp_Header_new
import all FictionetProtoUdp.Groups.udp_HEADER_LEN

/-! # `udp::Header::new` and header wire-view equations

`Header::new` packs four 16-bit host-order fields into big-endian wire fields.

`header_new_eq` gives its exact answer as `headerNewValue`. This file also
exposes the field, byte-order, and check equations of `FictionetProtoUdpPz`'s
generated header helpers (`ofBytes`, `bytes`, `check`) so callers outside
`Effect/` never unfold them. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- The header value `udp::Header::new` builds from four 16-bit fields. -/
def headerNewValue (source destination length checksum : Std.U16) : udp.Header :=
  udp.Header.mk
    (core.num.U16.to_be_bytes source)
    (core.num.U16.to_be_bytes destination)
    (core.num.U16.to_be_bytes length)
    (core.num.U16.to_be_bytes checksum)

/-- `udp::Header::new` stores the four numbers in big-endian byte order. -/
theorem header_new_eq (source destination length checksum : Std.U16) :
    udp.Header.new source destination length checksum =
      ok (headerNewValue source destination length checksum) := by
  unfold udp.Header.new headerNewValue
  simp only [Pz.u16_new, bind_ok]

theorem header_ofBytes_source (a : Std.Array U8 8#usize) :
    (udp.Header.ofBytes a).source = Std.Array.make 2#usize [a.val[0]!, a.val[1]!] := rfl

theorem header_ofBytes_destination (a : Std.Array U8 8#usize) :
    (udp.Header.ofBytes a).destination = Std.Array.make 2#usize [a.val[2]!, a.val[3]!] := rfl

theorem header_ofBytes_length (a : Std.Array U8 8#usize) :
    (udp.Header.ofBytes a).length = Std.Array.make 2#usize [a.val[4]!, a.val[5]!] := rfl

theorem header_ofBytes_checksum (a : Std.Array U8 8#usize) :
    (udp.Header.ofBytes a).checksum = Std.Array.make 2#usize [a.val[6]!, a.val[7]!] := rfl

theorem header_ofBytes_eq_of_val {a b : Std.Array U8 8#usize}
    (h : ∀ k < 8, a.val[k]! = b.val[k]!) :
    udp.Header.ofBytes a = udp.Header.ofBytes b := by
  unfold udp.Header.ofBytes
  simp only [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

theorem header_bytes_eq (v : udp.Header) :
    udp.Header.bytes v = v.source.val ++ v.destination.val ++ v.length.val ++ v.checksum.val := by
  simp only [udp.Header.bytes, List.append_assoc]

theorem header_check_eq (v : udp.Header) :
    udp.Header.check v =
      if core.num.U16.from_be_bytes v.length < 8#u16 then .Err .Length else .Ok () := rfl

theorem header_len_eq : udp.HEADER_LEN = 8#usize := by simp [udp.HEADER_LEN]

end ProtoUdpEffect

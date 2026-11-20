import CodecMeaning.Command
import FictionetProtoUdp
import UdpProtoSpec

/-! # The UDP header

`layout_record` proves from `layout!`'s field list (`protocols/udp/src/udp.rs`) what
the parser, `Layout::read` and the emitter do; the rest joins that to the wire spec
(RFC 768, Format and Fields). -/

open Aeneas Aeneas.Std Result fictionet_codec fictionet_proto_udp CodecInputProofs Wire CodecMeaning

namespace UdpHeader

/-- The big-endian 16-bit field at octet `k`. -/
def field16 (l : Bytes) (k : Nat) : U16 := uintOf .U16 (beNat ((l.drop k).take 2))

/-- The header in the first 8 octets: four big-endian 16-bit fields. -/
def headerValue (l : Bytes) : udp.Header :=
  { source := field16 l 0, destination := field16 l 2, length := field16 l 4,
    checksum := field16 l 6 }

/-- After 6 octets a Length below 8 is refused; else 8 octets are the header. On fewer it
wants more, and ending there refuses with `Cut` unless no octet came. -/
def headerReads (l : Bytes) : Verdict udp.Header udp.Error :=
  if 6 ≤ l.length ∧ beNat ((l.drop 4).take 2) < 8 then .refuse .Length 6
  else if 8 ≤ l.length then .last (headerValue l) 8
  else .short (if l = [] then .nothing else .refuse (.Shape .Cut))

layout_record header : udp.Header else udp.Error (udp.Error.Shape) reads headerReads {
  source: u16 be,
  destination: u16 be,
  length: u16 be where { length >= 8#u16, else .Length },
  checksum: u16 be,
}

theorem field16_val (l : Bytes) (k : Nat) (h : k + 2 ≤ l.length) :
    (field16 l k).val = beNat ((l.drop k).take 2) := by
  have hn := beNat_lt ((l.drop k).take 2)
  rw [show ((l.drop k).take 2).length = 2 by simp; omega] at hn
  rw [field16, uintOf_val]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

/-- The spec's octet for a translated byte. -/
def oct (b : U8) : UInt8 := ⟨b.bv⟩
theorem beNat_two (x y : U8) : beNat [x, y] = Udp.be16 (oct x) (oct y) := rfl

/-- The header's fields as the spec's `Udp.Header` (RFC 768, Format). -/
def specHeader (h : udp.Header) : Udp.Header :=
  { srcPort := h.source.val, dstPort := h.destination.val, length := h.length.val, checksum := h.checksum.val }

/-- With 8 octets, `parseHeader`'s header when its Length is at least 8, else the spec's
`lengthBelowMinimum`; with fewer, its `truncatedHeader`, and no header. -/
theorem header_parse_spec (l : Bytes) :
    (8 ≤ l.length → ∃ h, Udp.parseHeader (l.map oct) = some h ∧
      ((Udp.headerLen ≤ h.length ∧ ∃ v, headerReads l = .last v 8 ∧ specHeader v = h) ∨
       (h.length < Udp.headerLen ∧ headerReads l = .refuse .Length 6 ∧
        ∀ ctx, Udp.RejectAllowed ctx (l.map oct) .lengthBelowMinimum))) ∧
    (l.length < 8 → Udp.parseHeader (l.map oct) = none ∧
      (∀ ctx, Udp.RejectAllowed ctx (l.map oct) .truncatedHeader) ∧
      ∀ v n, headerReads l ≠ .last v n) := by
  refine ⟨fun h8 => ?_, fun h8 => ?_⟩
  · match l, h8 with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ =>
      have v := fun k (h : k + 2 ≤ 8) => field16_val (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) k (by simp; omega)
      refine ⟨_, rfl, ?_⟩
      by_cases hr : Udp.be16 (oct b4) (oct b5) < 8
      · exact .inr ⟨by simpa [Udp.headerLen] using hr, by simp [headerReads, beNat_two, hr],
          fun _ => ⟨_, rfl, by simpa [Udp.headerLen] using hr⟩⟩
      · refine .inl ⟨by simp [Udp.headerLen]; omega, headerValue (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest),
          by simp [headerReads, beNat_two, hr], ?_⟩
        simp only [specHeader, headerValue, v 0 (by omega), v 2 (by omega), v 4 (by omega), v 6 (by omega)]
        simp [beNat_two]
  · have hp : Udp.parseHeader (l.map oct) = none := by
      match l, h8 with
      | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ | [_, _, _, _, _], _
      | [_, _, _, _, _, _], _ | [_, _, _, _, _, _, _], _ => rfl
    refine ⟨hp, fun _ => hp, fun v n he => ?_⟩
    unfold headerReads at he; split_ifs at he; omega

/-- `Layout::emitter`: the four fields big-endian when Length is at least 8, else `Length`. -/
theorem header_emitter (v : udp.Header) (bytes : Slice U8) :
    EmitsAs (HeaderLayout).emitEmitInst ((HeaderLayout).emitter v bytes)
      (if 8 ≤ v.length.val then
        .Ok (beBytes 2 v.source.val ++ (beBytes 2 v.destination.val ++
          (beBytes 2 v.length.val ++ beBytes 2 v.checksum.val)))
      else .Err .Length) := by
  simpa using header_emits v bytes

/-- The header's bytes and the data are the spec's `layout` (RFC 768 Format). -/
theorem header_layout (v : udp.Header) (d : Udp.Datagram) (x : Nat)
    (hs : v.source.val = d.srcPort) (hd : v.destination.val = d.dstPort)
    (hl : v.length.val = Udp.headerLen + d.data.length) (hx : v.checksum.val = x) :
    (beBytes 2 v.source.val ++ (beBytes 2 v.destination.val ++
      (beBytes 2 v.length.val ++ beBytes 2 v.checksum.val))).map oct ++ d.data =
      Udp.layout d x := by
  simp only [List.map_append, Udp.layout, Udp.beBytes, List.append_assoc]
  rw [hs, hd, hl, hx]; rfl

end UdpHeader

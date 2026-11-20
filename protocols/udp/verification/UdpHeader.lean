import CodecMeaning.Command
import CodecMeaning.Fixed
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

theorem field16_val (l : Bytes) (k : Nat) (h : k + 2 ≤ l.length) :
    (field16 l k).val = beNat ((l.drop k).take 2) := by
  have hn := beNat_lt ((l.drop k).take 2)
  rw [show ((l.drop k).take 2).length = 2 by simp; omega] at hn
  rw [field16, uintOf_val]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

local notation "HeaderLayout" =>
  udp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderErrorGatheredHeaderError8PutArray8Error

theorem width16 : layout.IntU16Be.Insts.Fictionet_codecFixedFixedWireU16.WIDTH = 2#usize := by
  unfold layout.IntU16Be.Insts.Fictionet_codecFixedFixedWireU16.WIDTH; rfl

/-- The header's 8 octets. -/
theorem header_size : udp.Header.CODEC.SIZE = ok 8#usize := by
  unfold udp.Header.CODEC.SIZE
  simp only [width16, usize_add_eq 0#usize 2#usize 2#usize (by simp), usize_add_eq 2#usize 2#usize 4#usize (by simp),
    usize_add_eq 4#usize 2#usize 6#usize (by simp), usize_add_eq 6#usize 2#usize 8#usize (by simp), bind_ok]

/-- `layout_fixed!`'s decode: the four fields at octets 0, 2, 4 and 6. -/
theorem header_decode (s : Slice U8) (h : 8 ≤ s.val.length) :
    udp.Header.Insts.Fictionet_codecFixedFixedError.decode s = ok (headerValue s.val) := by
  have w := width16
  have hsize := header_size
  obtain ⟨p, hp, hpv⟩ := slice_prefix s 8#usize (by simpa using h)
  have g : ∀ k : Usize, k.val + 2 ≤ 8 → layout.IntU16Be.Insts.Fictionet_codecFixedFixedWireU16.get p k =
      ok (field16 s.val k.val) := fun k hk => by
    rw [u16be_get p k (by rw [hpv]; simp; omega), hpv, field16, List.drop_take]
    congr 3; simp [List.take_take]; omega
  unfold udp.Header.Insts.Fictionet_codecFixedFixedError.decode
  simp only [hsize, bind_ok, hp, w, usize_add_eq 0#usize 2#usize 2#usize (by simp),
    usize_add_eq 2#usize 2#usize 4#usize (by simp), usize_add_eq 4#usize 2#usize 6#usize (by simp),
    g 0#usize (by simp), g 2#usize (by simp), g 4#usize (by simp), g 6#usize (by simp)]
  rfl

/-- `layout_fixed!`'s rule, with all 8 octets there: Length at least 8, else
`Error::Length` where Length ends. -/
theorem header_rule (v : udp.Header) :
    udp.Header.Insts.Fictionet_codecFixedFixedError.rule v 8#usize =
      ok (if v.length >= 8#u16 then .Ok () else .Err (.Length, 6#usize)) := by
  have w := width16
  unfold udp.Header.Insts.Fictionet_codecFixedFixedError.rule
  simp only [w, usize_add_eq 0#usize 2#usize 2#usize (by simp), usize_add_eq 2#usize 2#usize 4#usize (by simp),
    usize_add_eq 4#usize 2#usize 6#usize (by simp), bind_ok]
  split_ifs <;> simp_all

/-- `Layout::read` for the header gives only what its spec reads: from the
generic `fixed_read_sound` and the header's decode and rule. -/
theorem header_read_sound : ReadSound (HeaderLayout).read headerReads := by
  refine fixed_read_sound _ 8#usize headerReads ?_ fun s hs => ⟨_, _, header_decode s (by simpa using hs),
    header_rule _, fun hr => ?_⟩
  · exact (show udp.Header.Insts.Fictionet_codecFixedFixedError.SIZE = _ by
      unfold udp.Header.Insts.Fictionet_codecFixedFixedError.SIZE; exact header_size)
  · have h8 : 8 ≤ s.val.length := by simpa using hs
    have hl : 8 ≤ (headerValue s.val).length.val := by
      by_contra hc
      have : ¬ (headerValue s.val).length >= 8#u16 := by scalar_tac
      simp [this] at hr
    have hv := field16_val s.val 4 (by omega)
    simp only [headerValue] at hl
    simp [headerReads, h8, show ¬ beNat ((s.val.drop 4).take 2) < 8 by omega]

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

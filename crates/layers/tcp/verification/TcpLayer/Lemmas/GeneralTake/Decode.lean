import TcpLayer.Lemmas.SegmentRead.Words
import TcpSegmentRfc.Constants

/-! # `decode_received` accepts what the RFC decoder accepts

`decode_received_accepts`: on octets the RFC decoder (`TcpProtoSpec.decode`) accepts, the
native `segment.decode_received` (the general path's decoder) answers `Ok` with the
header fields of the octets and options its tolerant reader may read from the option
area. `decode_received_bare`: with a 20-octet header, no SACK blocks. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_tcp TcpSegmentRfc

set_option autoImplicit false

namespace TcpLayerGeneralTake

theorem decode_received_spec (net : segment.Network) (bytes : Slice U8) {seg : TcpProtoSpec.Segment}
    (dec : TcpProtoSpec.decode (netOf net) (tb bytes.val) = .ok seg) :
    segment.decode_received net bytes ⦃ r => ∃ d, r = .Ok d ∧ FieldsOk d.fields (tb bytes.val) ∧
      ∃ os, TcpProtoSpec.OptionsTolerated (TcpProtoSpec.optionArea (tb bytes.val)) os ∧
        Rep d.options os ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  obtain ⟨-, long, low, high, good, -⟩ := TcpLayerSegmentRead.decoded_parts dec
  rw [tb_length] at long high
  unfold segment.decode_received
  have offRead : (TcpProtoSpec.parseHeader (tb bytes.val)).dataOffset = bytes.val[12]!.val / 16 := by
    have h20 : 13 ≤ bytes.val.length := by
      by_contra short
      have : (TcpProtoSpec.parseHeader (tb bytes.val)).dataOffset = TcpProtoSpec.byteAt (tb bytes.val) 12 / 16 := by
        simp only [TcpProtoSpec.parseHeader]
      have zero : TcpProtoSpec.byteAt (tb bytes.val) 12 = 0 := by
        unfold TcpProtoSpec.byteAt
        rw [List.getD_eq_default _ _ (by rw [tb_length]; omega)]; rfl
      omega
    simp only [TcpProtoSpec.parseHeader]
    rw [byteAt_tb _ _ (by omega)]
  rw [offRead] at low high
  have h20 : 20 ≤ bytes.length := by omega
  have notShort : ¬ Slice.len bytes < segment.FIXED_LEN := by simp [segment.FIXED_LEN_eq]; scalar_tac
  simp only [notShort, ↓reduceIte]
  obtain ⟨m, hm, hmv⟩ : ∃ m, segment.max_segment_len net = ok m ∧
      m.val = TcpProtoSpec.maxSegmentLen (netOf net) := by
    cases net <;> exact ⟨_, rfl, by simp [netOf, TcpProtoSpec.maxSegmentLen]⟩
  rw [hm]
  simp only [bind_ok]
  have notLong : ¬ m < Slice.len bytes := by scalar_tac
  simp only [notLong, ↓reduceIte]
  step as ⟨offByte, hoffByte⟩
  step as ⟨data_offset, hdo_shr, _⟩
  have h12 : bytes.val[12]! = offByte := by
    simp [hoffByte, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : 12 < bytes.val.length)]
  have hdo_val : data_offset.val = bytes.val[12]!.val / 16 := by
    rw [hdo_shr, Nat.shiftRight_eq_div_pow, h12]
  have notSmall : ¬ data_offset < 5#u8 := by scalar_tac
  simp only [notSmall, ↓reduceIte]
  simp only [lift, bind_ok]
  step as ⟨hl, hhl⟩
  have castVal : (UScalar.cast UScalarTy.Usize data_offset).val = data_offset.val := by scalar_tac
  have hhlv : hl.val = 4 * data_offset.val := by omega
  have b256 : (bytes.val[12]!).val < 256 := (bytes.val[12]!).bv.isLt
  have notBeyond : ¬ Slice.len bytes < hl := by scalar_tac
  simp only [notBeyond, ↓reduceIte]
  step with checksum_ok_spec net bytes (by omega) long as ⟨b, hb⟩
  rw [good] at hb
  subst hb
  simp only [↓reduceIte]
  step with fields_spec bytes (by omega) as ⟨f, hf⟩
  step as ⟨sl, hsl⟩
  · simp [segment.FIXED_LEN_eq]; scalar_tac
  have hF : (segment.FIXED_LEN).val = 20 := by simp [segment.FIXED_LEN_eq]
  have hHL : TcpProtoSpec.headerLen (tb bytes.val) = hl.val := by
    unfold TcpProtoSpec.headerLen; rw [← hf.off]
    have : f.data_offset.val = data_offset.val := by
      rw [hf.off, hdo_val, byteAt_tb _ _ (by omega)]
    omega
  have hsv : tb sl.val = TcpProtoSpec.optionArea (tb bytes.val) := by
    rw [hsl, TcpProtoSpec.optionArea, hHL, hF, List.slice, ← tb_drop, ← tb_take]
    rfl
  have h40 : sl.length ≤ 40 := by
    have : sl.val.length ≤ 40 := by rw [hsl, hF, List.slice]; simp; omega
    exact this
  step with options_received_spec sl h40 as ⟨o, os, tolerated, rep⟩
  rw [hsv] at tolerated
  exact ⟨_, rfl, hf, os, tolerated, rep⟩

/-- On octets the RFC decoder accepts, `decode_received` answers `Ok` with the header
fields of the octets and options the tolerant reader may read from the option area. -/
theorem decode_received_accepts (net : segment.Network) (bytes : Slice U8) {seg : TcpProtoSpec.Segment}
    (dec : TcpProtoSpec.decode (netOf net) (tb bytes.val) = .ok seg) :
    ∃ d, segment.decode_received net bytes = ok (.Ok d) ∧ FieldsOk d.fields (tb bytes.val) ∧
      ∃ os, TcpProtoSpec.OptionsTolerated (TcpProtoSpec.optionArea (tb bytes.val)) os ∧
        Rep d.options os := by
  obtain ⟨r, run, d, rfl, facts⟩ := TcpLayerAcceptable.ok_of_spec (decode_received_spec net bytes dec)
  exact ⟨d, run, facts⟩

end TcpLayerGeneralTake

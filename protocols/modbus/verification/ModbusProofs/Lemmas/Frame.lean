import ModbusProofs.Lemmas.Header
import ModbusProofs.Effect.Frame
import Modbus.Facts.ProtoSpec

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusFrame

/-- Projection only: fields become numbers and spans select their bytes. -/
def view (bs : Bytes) : modbus.Frame → Modbus.Frame
  | .NeedMore => .needMore
  | .LengthTooSmall n => .error (.lengthTooSmall n.val)
  | .LengthTooLarge n => .error (.lengthTooLarge n.val)
  | .Adu h p e => .adu ⟨(ModbusHeader.word h.transaction).val, (ModbusHeader.word h.protocol).val, h.unit,
      (bs.drop p.start.val).take (p.end.val - p.start.val)⟩ (bs.drop e.val)

theorem frame_clone (f : modbus.Frame) : modbus.Frame.Insts.CoreCloneClone.clone f = ok f := rfl

private structure MbapOctets (bs : Bytes) where
  t1 : U8
  t0 : U8
  p1 : U8
  p0 : U8
  l1 : U8
  l0 : U8
  u : U8
  tail : Bytes
  eq : bs = t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: tail

private def splitMbap (bs : Bytes) (h : ¬ bs.length < 7) : MbapOctets bs :=
  match hbs : bs with
  | t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: tail =>
      { t1, t0, p1, p0, l1, l0, u, tail, eq := rfl }
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] =>
      False.elim (h (by simp))

/-- Every byte string representable as a Rust slice has exactly the
specification's framing result, including all malformed and partial input. -/
theorem frame_spec (sl : Slice U8) :
    ∃ r, modbus.frame sl = ok r ∧ view sl.val r = Modbus.decodeFrame sl.val := by
  rw [ModbusEffect.frame_effect]
  by_cases h7 : sl.val.length < 7
  · simp only [h7, ↓reduceIte]
    refine ⟨.NeedMore, rfl, ?_⟩
    match sl.val, h7 with
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _
    | [_, _, _, _, _], _ | [_, _, _, _, _, _], _ => rfl
  · simp only [h7, ↓reduceIte]
    obtain ⟨r, hr, hout⟩ := ModbusEffect.frame_header_effect (ModbusHeader.headerValue sl.val) (Slice.len sl)
    refine ⟨r, hr, ?_⟩
    have mb := splitMbap sl.val h7
    have he := mb.eq
    have hf := ModbusEffect.headerValue_fields sl.val
    have hl : (ModbusHeader.word (ModbusHeader.headerValue sl.val).length).val = Modbus.be16 mb.l1 mb.l0 := by
      rw [hf.length]; simp [ModbusEffect.arr2, he, Pz.be16_val, beNat, Modbus.be16]
    have ht : (ModbusHeader.word (ModbusHeader.headerValue sl.val).transaction).val = Modbus.be16 mb.t1 mb.t0 := by
      rw [hf.transaction]; simp [ModbusEffect.arr2, he, Pz.be16_val, beNat, Modbus.be16]
    have hp : (ModbusHeader.word (ModbusHeader.headerValue sl.val).protocol).val = Modbus.be16 mb.p1 mb.p0 := by
      rw [hf.protocol]; simp [ModbusEffect.arr2, he, Pz.be16_val, beNat, Modbus.be16]
    have hu : (ModbusHeader.headerValue sl.val).unit = mb.u := by
      rw [hf.unit]; simp [he]
    have hsize : (Slice.len sl).val = mb.tail.length + 7 := by simp [he]
    cases hout with
    | lengthTooSmall hs =>
      rw [hl] at hs
      rw [view, hl]
      simp [Modbus.decodeFrame, he, hs]
    | lengthTooLarge hs hb =>
      rw [hl] at hs hb
      rw [view, hl]
      simp [Modbus.decodeFrame, he, hs, hb, Modbus.maxPduLength]
    | needMore hs hb hm =>
      rw [hl] at hs hb hm
      have hm' : mb.tail.length < Modbus.be16 mb.l1 mb.l0 - 1 := by omega
      simp [view, Modbus.decodeFrame, he, Modbus.maxPduLength, hs, hb, hm']
    | adu p e hs hb hm hspan he_val =>
      rw [hl] at hs hb hm hspan he_val
      have hm' : ¬ mb.tail.length < Modbus.be16 mb.l1 mb.l0 - 1 := by omega
      simp only [view, ht, hp, hu, hspan.start_eq, hspan.end_eq, he_val]
      simp [Modbus.decodeFrame, he, Modbus.maxPduLength, hs, hb, hm',
        show 6 + Modbus.be16 mb.l1 mb.l0 - 7 = Modbus.be16 mb.l1 mb.l0 - 1 by omega]
      obtain ⟨n, hn⟩ : ∃ n, Modbus.be16 mb.l1 mb.l0 = n + 1 := ⟨Modbus.be16 mb.l1 mb.l0 - 1, by omega⟩
      simp [hn]

#print axioms frame_spec

end ModbusFrame

import ModbusProofs.Lemmas.Header
import Modbus.Facts.ProtoSpec
import CodecMeaning.Pull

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

theorem frame_header_spec (h : modbus.Header) (available : Usize) :
    ∃ r, modbus.frame_header h available = ok r ∧
      r = if (ModbusHeader.word h.length).val < 2 then .LengthTooSmall (ModbusHeader.word h.length)
        else if 254 < (ModbusHeader.word h.length).val then .LengthTooLarge (ModbusHeader.word h.length)
        else if available.val < 6 + (ModbusHeader.word h.length).val then .NeedMore
        else .Adu h ⟨7#usize, UScalar.ofNatCore (6 + (ModbusHeader.word h.length).val) (by
          have := (ModbusHeader.word h.length).hmax
          scalar_tac)⟩ (UScalar.ofNatCore (6 + (ModbusHeader.word h.length).val) (by
          have := (ModbusHeader.word h.length).hmax
          scalar_tac)) := by
  unfold modbus.frame_header
  rw [ModbusHeader.get_eq, bind_ok]
  by_cases hs : (ModbusHeader.word h.length).val < 2
  · have hh : (ModbusHeader.word h.length) < 2#u16 := hs
    simp only [hh, hs, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩
  · have hh : ¬(ModbusHeader.word h.length) < 2#u16 := hs
    simp only [hh, hs, ↓reduceIte]
    by_cases hb : 254 < (ModbusHeader.word h.length).val
    · have hh : (ModbusHeader.word h.length) > 254#u16 := hb
      simp only [hh, hb, ↓reduceIte]
      exact ⟨_, rfl, rfl⟩
    · have hh : ¬(ModbusHeader.word h.length) > 254#u16 := hb
      simp only [hh, hb, ↓reduceIte]
      have hc : (UScalar.cast .Usize (ModbusHeader.word h.length)).val = (ModbusHeader.word h.length).val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
        have := (ModbusHeader.word h.length).hmax
        scalar_tac
      have hmax : 6 + (ModbusHeader.word h.length).val ≤ Usize.max := by scalar_tac
      obtain ⟨n, hn, hnv⟩ := Library.ok_of_spec (Usize.add_spec (x := 6#usize)
        (y := UScalar.cast .Usize (ModbusHeader.word h.length)) (by rw [hc]; exact hmax))
      simp only [lift, bind_ok, hn]
      have hnv' : n.val = 6 + (ModbusHeader.word h.length).val := by simpa [hc] using hnv
      have he : n = UScalar.ofNatCore (6 + (ModbusHeader.word h.length).val) (by
          have := (ModbusHeader.word h.length).hmax
          scalar_tac) := UScalar.eq_of_val_eq (by simpa using hnv')
      rw [he]
      simp only [UScalar.ofNatCore_val_eq, UScalar.lt_equiv]
      split <;> exact ⟨_, rfl, by simp [modbus.HEADER_LEN]⟩

/-- The public reader returns, and its complete-header branch is the
translated helper applied to the exact fields the header parser reads. -/
theorem frame_reads (sl : Slice U8) :
    modbus.frame sl = if sl.val.length < 7 then ok .NeedMore
      else modbus.frame_header (ModbusHeader.headerValue sl.val) (Slice.len sl) := by
  unfold modbus.frame
  rw [ModbusHeader.header_read, bind_ok]
  by_cases h7 : sl.val.length < 7 <;> simp [h7]

/-- Every byte string representable as a Rust slice has exactly the
specification's framing result, including all malformed and partial input. -/
theorem frame_spec (sl : Slice U8) :
    ∃ r, modbus.frame sl = ok r ∧ view sl.val r = Modbus.decodeFrame sl.val := by
  rw [frame_reads]
  by_cases h7 : sl.val.length < 7
  · simp only [h7, ↓reduceIte]
    refine ⟨.NeedMore, rfl, ?_⟩
    match sl.val, h7 with
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _
    | [_, _, _, _, _], _ | [_, _, _, _, _, _], _ => rfl
  · simp only [h7, ↓reduceIte]
    obtain ⟨r, hr, hv⟩ := frame_header_spec (ModbusHeader.headerValue sl.val) (Slice.len sl)
    refine ⟨r, hr, ?_⟩
    rw [hv]
    obtain ⟨t1, t0, p1, p0, l1, l0, u, tail, he⟩ :
        ∃ t1 t0 p1 p0 l1 l0 u tail, sl.val = t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: tail := by
      match hh : sl.val, h7 with
      | t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: tail, _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
      | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h
      | [_, _, _, _, _], h | [_, _, _, _, _, _], h => simp at h
    have hl : (ModbusHeader.word (ModbusHeader.headerValue sl.val).length).val = Modbus.be16 l1 l0 := by
      simp [ModbusHeader.headerValue, ModbusHeader.arr2, he, Pz.be16_val, beNat]
    have ht : (ModbusHeader.word (ModbusHeader.headerValue sl.val).transaction).val = Modbus.be16 t1 t0 := by
      simp [ModbusHeader.headerValue, ModbusHeader.arr2, he, Pz.be16_val, beNat]
    have hp : (ModbusHeader.word (ModbusHeader.headerValue sl.val).protocol).val = Modbus.be16 p1 p0 := by
      simp [ModbusHeader.headerValue, ModbusHeader.arr2, he, Pz.be16_val, beNat]
    have hu : (ModbusHeader.headerValue sl.val).unit = u := by
      simp [ModbusHeader.headerValue, he]
    simp only [hl]
    by_cases hs : Modbus.be16 l1 l0 < 2
    · simp only [hs, ↓reduceIte, view, hl]
      simp [Modbus.decodeFrame, he, hs]
    · by_cases hb : 254 < Modbus.be16 l1 l0
      · simp only [hs, hb, ↓reduceIte, view, hl]
        simp [Modbus.decodeFrame, he, hs, hb, Modbus.maxPduLength]
      · have hsize : (Slice.len sl).val = tail.length + 7 := by simp [he]
        by_cases hm : tail.length < Modbus.be16 l1 l0 - 1
        · have hm' : (Slice.len sl).val < 6 + Modbus.be16 l1 l0 := by omega
          simp only [hs, hb, hm', ↓reduceIte, view]
          simp [Modbus.decodeFrame, he, Modbus.maxPduLength, hs, hb, hm]
        · have hm' : ¬(Slice.len sl).val < 6 + Modbus.be16 l1 l0 := by omega
          simp only [hs, hb, hm', ↓reduceIte, view, ht, hp, hu, UScalar.ofNatCore_val_eq]
          simp [Modbus.decodeFrame, he, Modbus.maxPduLength, hs, hb, hm,
            show 6 + Modbus.be16 l1 l0 - 7 = Modbus.be16 l1 l0 - 1 by omega]
          obtain ⟨n, hn⟩ : ∃ n, Modbus.be16 l1 l0 = n + 1 := ⟨Modbus.be16 l1 l0 - 1, by omega⟩
          simp [hn]

#print axioms frame_header_spec
#print axioms frame_reads
#print axioms frame_spec

end ModbusFrame

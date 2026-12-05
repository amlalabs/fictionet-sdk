import ModbusProofs.Lemmas.MultipleWrite

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

/-! Read/Write Multiple Registers (23) request decoding, proved against
`Modbus.decodeRequest` for every input slice. -/

namespace ModbusReadWrite

/-- What a reader result means: the request, with the written words read
from the returned span of the data. -/
def view (data : Bytes) :
    core.result.Result modbus.ReadWriteRegisters modbus.ReadWriteError →
    Except Modbus.RequestError Modbus.Request
  | .Ok w => .ok (.readWriteMultipleRegisters (ModbusHeader.word w.read.start).val (ModbusHeader.word w.read.quantity).val
      (ModbusHeader.word w.write.start).val
      (Wire.words16 ((data.drop w.values.start.val).take (w.values.end.val - w.values.start.val))))
  | .Err .PduTooLong => .error .pduTooLong
  | .Err .LengthMismatch => .error .lengthMismatch
  | .Err .QuantityOutOfRange => .error .quantityOutOfRange
  | .Err .ByteCountMismatch => .error .byteCountMismatch
  | .Err .AddressOutOfRange => .error .addressOutOfRange

/-- Every input slice, including short, oversized and malformed ones,
agrees with the request decoder for function 23. -/
theorem read_read_write_spec (sl : Slice U8) :
    ∃ r, modbus.read_read_write sl = ok r ∧
      view sl.val r = Modbus.decodeRequest (Wire.byte 23 :: sl.val) := by
  rw [ModbusMultipleSpec.decode_read_write]
  unfold modbus.read_read_write
  have hsub : modbus.MAX_PDU - 1#usize = ok 252#usize := by
    have h := Library.ok_of_spec (Usize.sub_spec (x := 253#usize) (y := 1#usize) (by decide))
    obtain ⟨n, hn, hv⟩ := h
    have he : n = 252#usize := UScalar.eq_of_val_eq (by simpa using hv)
    simpa only [modbus.MAX_PDU, he] using hn
  rw [hsub, bind_ok]
  by_cases hl : 252 < sl.val.length
  · have hn : Slice.len sl > 252#usize := hl
    exact ⟨.Err .PduTooLong, by simp [hn], by simp [view, ModbusMultipleSpec.readWrite, hl]⟩
  have hn : ¬Slice.len sl > 252#usize := hl
  simp only [hn, ↓reduceIte, byte_at_spec, bind_ok]
  by_cases h9 : sl.val.length < 9
  · have hnone : sl.val[8]? = none := List.getElem?_eq_none (by omega)
    refine ⟨.Err .LengthMismatch, by simp [hnone], ?_⟩
    simp only [view, ModbusMultipleSpec.readWrite, hl, ↓reduceIte]
    match sl.val, h9 with
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ | [_, _, _, _, _], _
      | [_, _, _, _, _, _], _ | [_, _, _, _, _, _, _], _ | [_, _, _, _, _, _, _, _], _ => rfl
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h =>
        simp only [List.length_cons] at h; omega
  obtain ⟨r1, r0, rq1, rq0, w1, w0, wq1, wq0, bc, vals, he⟩ :
      ∃ r1 r0 rq1 rq0 w1 w0 wq1 wq0 bc vals,
        sl.val = r1 :: r0 :: rq1 :: rq0 :: w1 :: w0 :: wq1 :: wq0 :: bc :: vals := by
    match hv : sl.val, h9 with
    | r1 :: r0 :: rq1 :: rq0 :: w1 :: w0 :: wq1 :: wq0 :: bc :: vals, _ =>
        exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
    | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
      | [_, _, _, _, _, _], h | [_, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _], h =>
        simp only [List.length_cons, List.length_nil] at h; omega
  have hbc : sl.val[(8#usize).val]? = some bc := by rw [he]; rfl
  rw [hbc]
  dsimp only
  have h4 : 4 ≤ sl.val.length := by rw [he]; simp
  simp only [ModbusMultipleWrite.read_range_spec, h4, ↓reduceIte, bind_ok]
  obtain ⟨out, hrest, hout⟩ := rest_spec sl 4#usize
  rw [hrest, bind_ok]
  have hout' : out.val = w1 :: w0 :: wq1 :: wq0 :: bc :: vals := by
    rw [hout, he]; rfl
  have h4' : 4 ≤ out.val.length := by rw [hout']; simp
  simp only [h4', ↓reduceIte, bind_ok, ModbusHeader.get_eq]
  have hrs : (ModbusHeader.word (ModbusReadRange.rangeValue sl.val).start).val = Modbus.be16 r1 r0 := by
    rw [ModbusReadRange.start_val _ (by simp [he]), he]; rfl
  have hrq : (ModbusHeader.word (ModbusReadRange.rangeValue sl.val).quantity).val = Modbus.be16 rq1 rq0 := by
    rw [ModbusReadRange.quantity_val _ (by simp [he]), he]; rfl
  have hws : (ModbusHeader.word (ModbusReadRange.rangeValue out.val).start).val = Modbus.be16 w1 w0 := by
    rw [ModbusReadRange.start_val _ (by simp [hout']), hout']; rfl
  have hwq : (ModbusHeader.word (ModbusReadRange.rangeValue out.val).quantity).val = Modbus.be16 wq1 wq0 := by
    rw [ModbusReadRange.quantity_val _ (by simp [hout']), hout']; rfl
  generalize ModbusReadRange.rangeValue sl.val = rd at hrs hrq ⊢
  generalize ModbusReadRange.rangeValue out.val = wr at hws hwq ⊢
  have hlen : sl.val.length = vals.length + 9 := by rw [he]; simp
  have hspec : ModbusMultipleSpec.readWrite sl.val =
      (let rs := Modbus.be16 r1 r0
       let rq := Modbus.be16 rq1 rq0
       let ws := Modbus.be16 w1 w0
       let wq := Modbus.be16 wq1 wq0
       if rq = 0 then .error .quantityOutOfRange
       else if rq > 125 then .error .quantityOutOfRange
       else if wq = 0 then .error .quantityOutOfRange
       else if wq > 121 then .error .quantityOutOfRange
       else if bc.val ≠ 2 * wq then .error .byteCountMismatch
       else if sl.val.length ≠ 9 + bc.val then .error .lengthMismatch
       else if rs + rq > 65536 then .error .addressOutOfRange
       else if ws + wq > 65536 then .error .addressOutOfRange
       else .ok (.readWriteMultipleRegisters rs rq ws (Wire.words16 vals))) := by
    simp only [ModbusMultipleSpec.readWrite, hl, ↓reduceIte]
    rw [he]
  rw [hspec]
  dsimp only
  -- read quantity
  by_cases hr0 : Modbus.be16 rq1 rq0 = 0
  · have hz : (ModbusHeader.word rd.quantity) = 0#u16 := UScalar.eq_of_val_eq (by rw [hrq, hr0]; rfl)
    exact ⟨.Err .QuantityOutOfRange, by simp [hz], by simp [view, hr0]⟩
  have hz : (ModbusHeader.word rd.quantity) ≠ 0#u16 := by
    intro h; exact hr0 (by rw [← hrq, h]; rfl)
  simp only [hz, ↓reduceIte, hr0]
  by_cases hr : Modbus.be16 rq1 rq0 > 125
  · have hgt : (ModbusHeader.word rd.quantity) > 125#u16 := by
      show (125#u16).val < (ModbusHeader.word rd.quantity).val
      rw [hrq]; exact hr
    exact ⟨.Err .QuantityOutOfRange, by simp [hgt], by simp [view, hr]⟩
  have hgt : ¬(ModbusHeader.word rd.quantity) > 125#u16 := by
    show ¬(125#u16).val < (ModbusHeader.word rd.quantity).val
    rw [hrq]; exact hr
  simp only [hgt, ↓reduceIte, hr]
  -- write quantity
  by_cases hw0 : Modbus.be16 wq1 wq0 = 0
  · have hz : (ModbusHeader.word wr.quantity) = 0#u16 := UScalar.eq_of_val_eq (by rw [hwq, hw0]; rfl)
    exact ⟨.Err .QuantityOutOfRange, by simp [hz], by simp [view, hw0]⟩
  have hwz : (ModbusHeader.word wr.quantity) ≠ 0#u16 := by
    intro h; exact hw0 (by rw [← hwq, h]; rfl)
  simp only [hwz, ↓reduceIte, hw0]
  by_cases hw : Modbus.be16 wq1 wq0 > 121
  · have hgt : (ModbusHeader.word wr.quantity) > 121#u16 := by
      show (121#u16).val < (ModbusHeader.word wr.quantity).val
      rw [hwq]; exact hw
    exact ⟨.Err .QuantityOutOfRange, by simp [hgt], by simp [view, hw]⟩
  have hwgt : ¬(ModbusHeader.word wr.quantity) > 121#u16 := by
    show ¬(121#u16).val < (ModbusHeader.word wr.quantity).val
    rw [hwq]; exact hw
  simp only [hwgt, ↓reduceIte, hw, lift, bind_ok]
  -- byte count
  have hcq : (UScalar.cast .Usize (ModbusHeader.word wr.quantity)).val = (ModbusHeader.word wr.quantity).val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    have := (ModbusHeader.word wr.quantity).hmax
    scalar_tac
  obtain ⟨expected, hex, hexv⟩ := Library.ok_of_spec (Usize.mul_spec
    (x := UScalar.cast .Usize (ModbusHeader.word wr.quantity)) (y := 2#usize)
    (by rw [hcq]; have := (ModbusHeader.word wr.quantity).hmax; scalar_tac))
  rw [hex, bind_ok]
  have hexv' : expected.val = 2 * Modbus.be16 wq1 wq0 := by
    rw [hexv, hcq, hwq]; simp only [UScalar.ofNatCore_val_eq]; omega
  by_cases hc : bc.val ≠ 2 * Modbus.be16 wq1 wq0
  · have hne : (UScalar.cast .Usize bc != expected) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      apply hc
      have hv := congrArg UScalar.val h
      rw [ModbusMultipleWrite.cast_usize, hexv'] at hv
      exact hv
    exact ⟨.Err .ByteCountMismatch, by simp [hne], by simp [view, hc]⟩
  have hceq : UScalar.cast .Usize bc = expected :=
    UScalar.eq_of_val_eq (by rw [ModbusMultipleWrite.cast_usize, hexv']; omega)
  have hbne : (UScalar.cast .Usize bc != expected) = false := by simp [hceq]
  simp only [hbne, Bool.false_eq_true, ↓reduceIte, hc]
  -- implied length
  obtain ⟨total, ht, htv⟩ := Library.ok_of_spec (Usize.add_spec
    (x := 9#usize) (y := UScalar.cast .Usize bc)
    (by rw [ModbusMultipleWrite.cast_usize]; have := bc.hmax; scalar_tac))
  rw [ht, bind_ok]
  have htv' : total.val = 9 + bc.val := by
    simpa only [ModbusMultipleWrite.cast_usize, show (9#usize).val = 9 by rfl] using htv
  by_cases hn9 : sl.val.length ≠ 9 + bc.val
  · have hne : (Slice.len sl != total) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      apply hn9
      have hv := congrArg UScalar.val h
      simpa [htv'] using hv
    exact ⟨.Err .LengthMismatch, by simp [hne], by simp [view, hn9]⟩
  have hteq : Slice.len sl = total :=
    UScalar.eq_of_val_eq (show sl.val.length = total.val by rw [htv']; omega)
  have hlne : (Slice.len sl != total) = false := by simp [hteq]
  simp only [hlne, Bool.false_eq_true, ↓reduceIte, hn9]
  -- read span
  obtain ⟨sum, hsum, hsumv⟩ := Library.ok_of_spec (U32.add_spec
    (x := UScalar.cast .U32 (ModbusHeader.word rd.start)) (y := UScalar.cast .U32 (ModbusHeader.word rd.quantity))
    (by rw [ModbusMultipleWrite.cast_u32, ModbusMultipleWrite.cast_u32]
        have := (ModbusHeader.word rd.start).hmax; have := (ModbusHeader.word rd.quantity).hmax; scalar_tac))
  rw [hsum, bind_ok]
  have hsumv' : sum.val = Modbus.be16 r1 r0 + Modbus.be16 rq1 rq0 := by
    rw [hsumv, ModbusMultipleWrite.cast_u32, ModbusMultipleWrite.cast_u32, hrs, hrq]
  by_cases hra : Modbus.be16 r1 r0 + Modbus.be16 rq1 rq0 > 65536
  · have hgt : sum > 65536#u32 := by
      show (65536#u32).val < sum.val
      rw [hsumv']; exact hra
    exact ⟨.Err .AddressOutOfRange, by simp [hgt], by simp [view, hra]⟩
  have hgt : ¬sum > 65536#u32 := by
    show ¬(65536#u32).val < sum.val
    rw [hsumv']; exact hra
  simp only [hgt, ↓reduceIte, hra]
  -- write span
  obtain ⟨wsum, hwsum, hwsumv⟩ := Library.ok_of_spec (U32.add_spec
    (x := UScalar.cast .U32 (ModbusHeader.word wr.start)) (y := UScalar.cast .U32 (ModbusHeader.word wr.quantity))
    (by rw [ModbusMultipleWrite.cast_u32, ModbusMultipleWrite.cast_u32]
        have := (ModbusHeader.word wr.start).hmax; have := (ModbusHeader.word wr.quantity).hmax; scalar_tac))
  rw [hwsum, bind_ok]
  have hwsumv' : wsum.val = Modbus.be16 w1 w0 + Modbus.be16 wq1 wq0 := by
    rw [hwsumv, ModbusMultipleWrite.cast_u32, ModbusMultipleWrite.cast_u32, hws, hwq]
  by_cases hwa : Modbus.be16 w1 w0 + Modbus.be16 wq1 wq0 > 65536
  · have hgt : wsum > 65536#u32 := by
      show (65536#u32).val < wsum.val
      rw [hwsumv']; exact hwa
    exact ⟨.Err .AddressOutOfRange, by simp [hgt], by simp [view, hwa]⟩
  have hwgt' : ¬wsum > 65536#u32 := by
    show ¬(65536#u32).val < wsum.val
    rw [hwsumv']; exact hwa
  refine ⟨.Ok ⟨rd, wr, ⟨9#usize, Slice.len sl⟩⟩, by simp [hwgt'], ?_⟩
  have hvals : (sl.val.drop 9).take ((Slice.len sl).val - 9) = vals := by
    show (sl.val.drop 9).take (sl.val.length - 9) = vals
    rw [hlen, he]
    simp
  simp only [view, hwa, ↓reduceIte, hrs, hrq, hws, show (9#usize).val = 9 by rfl, hvals]

theorem registers_clone (w : modbus.ReadWriteRegisters) :
    modbus.ReadWriteRegisters.Insts.CoreCloneClone.clone w = ok w := rfl
theorem error_clone (e : modbus.ReadWriteError) :
    modbus.ReadWriteError.Insts.CoreCloneClone.clone e = ok e := by cases e <;> rfl

#print axioms read_read_write_spec

end ModbusReadWrite

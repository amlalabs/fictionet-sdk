import ModbusProofs.Effect.MultipleWrite

/-! # Effect lemma for Read/Write Multiple Registers (function 23) -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs

namespace ModbusEffect

/-- Field view of a decoded `ReadWriteRegisters`, avoiding native record literals. -/
structure ReadWriteFields (w : modbus.ReadWriteRegisters)
    (rd wr : modbus.ReadRange) (finish : Nat) : Prop where
  read_eq : w.read = rd
  write_eq : w.write = wr
  values_span : SpanIs w.values 9 finish

/-- Result of `modbus.read_read_write sl`. -/
inductive ReadWriteOutcome (sl : Slice U8) :
    core.result.Result modbus.ReadWriteRegisters modbus.ReadWriteError → Prop
  | pduTooLong :
      252 < sl.val.length →
      ReadWriteOutcome sl (.Err .PduTooLong)
  | tooShort :
      ¬ 252 < sl.val.length →
      sl.val.length < 9 →
      ReadWriteOutcome sl (.Err .LengthMismatch)
  | readQtyBad (bc : U8) :
      ¬ 252 < sl.val.length →
      sl.val[8]? = some bc →
      ((word16 (rangeValue sl.val).quantity).val = 0 ∨
       125 < (word16 (rangeValue sl.val).quantity).val) →
      ReadWriteOutcome sl (.Err .QuantityOutOfRange)
  | writeQtyBad (bc : U8) :
      ¬ 252 < sl.val.length →
      sl.val[8]? = some bc →
      (word16 (rangeValue sl.val).quantity).val ≠ 0 →
      ¬ 125 < (word16 (rangeValue sl.val).quantity).val →
      ((word16 (rangeValue (sl.val.drop 4)).quantity).val = 0 ∨
       121 < (word16 (rangeValue (sl.val.drop 4)).quantity).val) →
      ReadWriteOutcome sl (.Err .QuantityOutOfRange)
  | byteCountMismatch (bc : U8) :
      ¬ 252 < sl.val.length →
      sl.val[8]? = some bc →
      (word16 (rangeValue sl.val).quantity).val ≠ 0 →
      ¬ 125 < (word16 (rangeValue sl.val).quantity).val →
      (word16 (rangeValue (sl.val.drop 4)).quantity).val ≠ 0 →
      ¬ 121 < (word16 (rangeValue (sl.val.drop 4)).quantity).val →
      bc.val ≠ 2 * (word16 (rangeValue (sl.val.drop 4)).quantity).val →
      ReadWriteOutcome sl (.Err .ByteCountMismatch)
  | lengthMismatch (bc : U8) :
      ¬ 252 < sl.val.length →
      sl.val[8]? = some bc →
      (word16 (rangeValue sl.val).quantity).val ≠ 0 →
      ¬ 125 < (word16 (rangeValue sl.val).quantity).val →
      (word16 (rangeValue (sl.val.drop 4)).quantity).val ≠ 0 →
      ¬ 121 < (word16 (rangeValue (sl.val.drop 4)).quantity).val →
      bc.val = 2 * (word16 (rangeValue (sl.val.drop 4)).quantity).val →
      sl.val.length ≠ 9 + bc.val →
      ReadWriteOutcome sl (.Err .LengthMismatch)
  | addressOutOfRange (bc : U8) :
      ¬ 252 < sl.val.length →
      sl.val[8]? = some bc →
      (word16 (rangeValue sl.val).quantity).val ≠ 0 →
      ¬ 125 < (word16 (rangeValue sl.val).quantity).val →
      (word16 (rangeValue (sl.val.drop 4)).quantity).val ≠ 0 →
      ¬ 121 < (word16 (rangeValue (sl.val.drop 4)).quantity).val →
      bc.val = 2 * (word16 (rangeValue (sl.val.drop 4)).quantity).val →
      sl.val.length = 9 + bc.val →
      (65536 < (word16 (rangeValue sl.val).start).val +
          (word16 (rangeValue sl.val).quantity).val ∨
       65536 < (word16 (rangeValue (sl.val.drop 4)).start).val +
          (word16 (rangeValue (sl.val.drop 4)).quantity).val) →
      ReadWriteOutcome sl (.Err .AddressOutOfRange)
  | valid (bc : U8) (w : modbus.ReadWriteRegisters) :
      ¬ 252 < sl.val.length →
      sl.val[8]? = some bc →
      (word16 (rangeValue sl.val).quantity).val ≠ 0 →
      ¬ 125 < (word16 (rangeValue sl.val).quantity).val →
      (word16 (rangeValue (sl.val.drop 4)).quantity).val ≠ 0 →
      ¬ 121 < (word16 (rangeValue (sl.val.drop 4)).quantity).val →
      bc.val = 2 * (word16 (rangeValue (sl.val.drop 4)).quantity).val →
      sl.val.length = 9 + bc.val →
      ¬ 65536 < (word16 (rangeValue sl.val).start).val +
          (word16 (rangeValue sl.val).quantity).val →
      ¬ 65536 < (word16 (rangeValue (sl.val.drop 4)).start).val +
          (word16 (rangeValue (sl.val.drop 4)).quantity).val →
      ReadWriteFields w (rangeValue sl.val) (rangeValue (sl.val.drop 4)) sl.val.length →
      ReadWriteOutcome sl (.Ok w)

theorem read_read_write_effect (sl : Slice U8) :
    ∃ r, modbus.read_read_write sl = ok r ∧ ReadWriteOutcome sl r := by
  unfold modbus.read_read_write
  rw [max_pdu_sub_one, bind_ok]
  by_cases hl : 252 < sl.val.length
  · have hn : Slice.len sl > 252#usize := hl
    exact ⟨.Err .PduTooLong, by simp [hn], .pduTooLong hl⟩
  have hn : ¬ Slice.len sl > 252#usize := hl
  simp only [hn, ↓reduceIte, byte_at_spec, bind_ok]
  by_cases h9 : sl.val.length < 9
  · have hnone : sl.val[(8#usize).val]? = none :=
      List.getElem?_eq_none (by simp only [show (8#usize).val = 8 by rfl]; omega)
    exact ⟨.Err .LengthMismatch, by rw [hnone], .tooShort hl h9⟩
  have hlt8 : 8 < sl.val.length := by omega
  have h4 : 4 ≤ sl.val.length := by omega
  have hbc : sl.val[(8#usize).val]? = some sl.val[8] := List.getElem?_eq_getElem hlt8
  rw [hbc]
  dsimp only
  simp only [read_range_effect, h4, ↓reduceIte, bind_ok]
  obtain ⟨out, hrest, hout⟩ := rest_spec sl 4#usize
  rw [hrest, bind_ok]
  have h4' : 4 ≤ out.val.length := by rw [hout]; simp; omega
  simp only [h4', ↓reduceIte, bind_ok, u16_get_eq]
  have hout' : rangeValue out.val = rangeValue (sl.val.drop 4) := by rw [hout]; rfl
  rw [hout']
  set rd := rangeValue sl.val
  set wr := rangeValue (sl.val.drop 4)
  set bc := sl.val[8]
  by_cases hr0 : (word16 rd.quantity).val = 0
  · have hz : word16 rd.quantity = 0#u16 := UScalar.eq_of_val_eq hr0
    exact ⟨.Err .QuantityOutOfRange, by simp [hz], .readQtyBad bc hl hbc (Or.inl hr0)⟩
  have hz : word16 rd.quantity ≠ 0#u16 := fun h => hr0 (congrArg UScalar.val h)
  simp only [hz, ↓reduceIte]
  by_cases hr125 : 125 < (word16 rd.quantity).val
  · have hgt : word16 rd.quantity > 125#u16 := hr125
    exact ⟨.Err .QuantityOutOfRange, by simp [hgt], .readQtyBad bc hl hbc (Or.inr hr125)⟩
  have hgt : ¬ word16 rd.quantity > 125#u16 := hr125
  simp only [hgt, ↓reduceIte]
  by_cases hw0 : (word16 wr.quantity).val = 0
  · have hz' : word16 wr.quantity = 0#u16 := UScalar.eq_of_val_eq hw0
    exact ⟨.Err .QuantityOutOfRange, by simp [hz'], .writeQtyBad bc hl hbc hr0 hr125 (Or.inl hw0)⟩
  have hwz : word16 wr.quantity ≠ 0#u16 := fun h => hw0 (congrArg UScalar.val h)
  simp only [hwz, ↓reduceIte]
  by_cases hw121 : 121 < (word16 wr.quantity).val
  · have hgt' : word16 wr.quantity > 121#u16 := hw121
    exact ⟨.Err .QuantityOutOfRange, by simp [hgt'], .writeQtyBad bc hl hbc hr0 hr125 (Or.inr hw121)⟩
  have hwgt : ¬ word16 wr.quantity > 121#u16 := hw121
  simp only [hwgt, ↓reduceIte, lift, bind_ok]
  have hcq : (UScalar.cast .Usize (word16 wr.quantity)).val = (word16 wr.quantity).val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    have := (word16 wr.quantity).hmax
    scalar_tac
  obtain ⟨expected, hex, hexv⟩ := Library.ok_of_spec (Usize.mul_spec
    (x := UScalar.cast .Usize (word16 wr.quantity)) (y := 2#usize)
    (by rw [hcq]; have := (word16 wr.quantity).hmax; scalar_tac))
  rw [hex, bind_ok]
  have hexv' : expected.val = 2 * (word16 wr.quantity).val := by
    rw [hexv, hcq]; simp only [UScalar.ofNatCore_val_eq]; omega
  by_cases hc : bc.val ≠ 2 * (word16 wr.quantity).val
  · have hne : (UScalar.cast .Usize bc != expected) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      apply hc
      have hv := congrArg UScalar.val h
      rw [cast_u8_usize, hexv'] at hv
      exact hv
    exact ⟨.Err .ByteCountMismatch, by simp [hne],
      .byteCountMismatch bc hl hbc hr0 hr125 hw0 hw121 hc⟩
  have hceq_nat : bc.val = 2 * (word16 wr.quantity).val := by omega
  have hceq : UScalar.cast .Usize bc = expected :=
    UScalar.eq_of_val_eq (by rw [cast_u8_usize, hexv']; exact hceq_nat)
  have hbne : (UScalar.cast .Usize bc != expected) = false := by simp [hceq]
  simp only [hbne, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨total, ht, htv⟩ := Library.ok_of_spec (Usize.add_spec
    (x := 9#usize) (y := UScalar.cast .Usize bc)
    (by rw [cast_u8_usize]; have := bc.hmax; scalar_tac))
  rw [ht, bind_ok]
  have htv' : total.val = 9 + bc.val := by
    simpa only [cast_u8_usize, show (9#usize).val = 9 by rfl] using htv
  by_cases hn9 : sl.val.length ≠ 9 + bc.val
  · have hne : (Slice.len sl != total) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      apply hn9
      have hv := congrArg UScalar.val h
      simpa [htv'] using hv
    exact ⟨.Err .LengthMismatch, by simp [hne],
      .lengthMismatch bc hl hbc hr0 hr125 hw0 hw121 hceq_nat hn9⟩
  have hlen_eq : sl.val.length = 9 + bc.val := by omega
  have hteq : Slice.len sl = total := UScalar.eq_of_val_eq (by rw [htv']; exact hlen_eq)
  have hlne : (Slice.len sl != total) = false := by simp [hteq]
  simp only [hlne, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨sum, hsum, hsumv⟩ := Library.ok_of_spec (U32.add_spec
    (x := UScalar.cast .U32 (word16 rd.start)) (y := UScalar.cast .U32 (word16 rd.quantity))
    (by rw [cast_u16_u32, cast_u16_u32]; have := (word16 rd.start).hmax; have := (word16 rd.quantity).hmax; scalar_tac))
  rw [hsum, bind_ok]
  have hsumv' : sum.val = (word16 rd.start).val + (word16 rd.quantity).val := by
    rw [hsumv, cast_u16_u32, cast_u16_u32]
  by_cases hra : 65536 < (word16 rd.start).val + (word16 rd.quantity).val
  · have hgt' : sum > 65536#u32 := by
      have : (65536#u32).val = 65536 := rfl
      show (65536#u32).val < sum.val
      omega
    exact ⟨.Err .AddressOutOfRange, by simp [hgt'],
      .addressOutOfRange bc hl hbc hr0 hr125 hw0 hw121 hceq_nat hlen_eq (Or.inl hra)⟩
  have hgt' : ¬ sum > 65536#u32 := by
    have : (65536#u32).val = 65536 := rfl
    show ¬ (65536#u32).val < sum.val
    omega
  simp only [hgt', ↓reduceIte]
  obtain ⟨wsum, hwsum, hwsumv⟩ := Library.ok_of_spec (U32.add_spec
    (x := UScalar.cast .U32 (word16 wr.start)) (y := UScalar.cast .U32 (word16 wr.quantity))
    (by rw [cast_u16_u32, cast_u16_u32]; have := (word16 wr.start).hmax; have := (word16 wr.quantity).hmax; scalar_tac))
  rw [hwsum, bind_ok]
  have hwsumv' : wsum.val = (word16 wr.start).val + (word16 wr.quantity).val := by
    rw [hwsumv, cast_u16_u32, cast_u16_u32]
  by_cases hwa : 65536 < (word16 wr.start).val + (word16 wr.quantity).val
  · have hwgt' : wsum > 65536#u32 := by
      have : (65536#u32).val = 65536 := rfl
      show (65536#u32).val < wsum.val
      omega
    exact ⟨.Err .AddressOutOfRange, by simp [hwgt'],
      .addressOutOfRange bc hl hbc hr0 hr125 hw0 hw121 hceq_nat hlen_eq (Or.inr hwa)⟩
  have hwgt' : ¬ wsum > 65536#u32 := by
    have : (65536#u32).val = 65536 := rfl
    show ¬ (65536#u32).val < wsum.val
    omega
  simp only [hwgt', ↓reduceIte]
  exact ⟨_, rfl,
    .valid bc _ hl hbc hr0 hr125 hw0 hw121 hceq_nat hlen_eq hra hwa ⟨rfl, rfl, ⟨rfl, rfl⟩⟩⟩

end ModbusEffect

import ModbusProofs.Effect.ReadRange

/-! # Effect lemmas for Write Multiple Coils and Registers (functions 15 and 16) -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs

namespace ModbusEffect

def multipleLimit : modbus.MultipleWriteFunction → U16
  | .Coils => 1968#u16
  | .Registers => 123#u16

def multipleByteCount (f : modbus.MultipleWriteFunction) (q : Nat) : Nat :=
  match f with
  | .Coils => (q + 7) / 8
  | .Registers => 2 * q

theorem multiple_limit_effect (function : modbus.MultipleWriteFunction) :
    modbus.multiple_limit function = ok (multipleLimit function) := by
  cases function <;> rfl

theorem multiple_bytes_effect (function : modbus.MultipleWriteFunction) (q : U16) :
    ∃ n, modbus.multiple_bytes function q = ok n ∧ n.val = multipleByteCount function q.val := by
  have hc : (UScalar.cast .Usize q).val = q.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    have := q.hmax
    scalar_tac
  have hq := q.hmax
  cases function <;> unfold modbus.multiple_bytes <;> simp only [lift, bind_ok]
  · obtain ⟨n, hn, hnv⟩ := Library.ok_of_spec (core.num.Usize.div_ceil.spec
      (UScalar.cast .Usize q) 8#usize (by decide))
    refine ⟨n, hn, ?_⟩
    rw [hnv, hc, Nat.ceilDiv_eq_add_pred_div]
    rfl
  · obtain ⟨n, hn, hnv⟩ := Library.ok_of_spec (Usize.mul_spec
      (x := UScalar.cast .Usize q) (y := 2#usize) (by rw [hc]; scalar_tac))
    refine ⟨n, hn, ?_⟩
    rw [hnv, hc]
    simp only [multipleByteCount, UScalar.ofNatCore_val_eq]
    omega

/-- Field view of a decoded `MultipleWrite`, avoiding native record literals. -/
structure MultipleWriteFields (w : modbus.MultipleWrite)
    (start qty finish : Nat) : Prop where
  start_eq : w.start.val = start
  quantity_eq : w.quantity.val = qty
  values_span : SpanIs w.values 5 finish

/-- Result of `modbus.read_multiple_write function sl`. -/
inductive MultipleWriteOutcome (function : modbus.MultipleWriteFunction) (sl : Slice U8) :
    core.result.Result modbus.MultipleWrite modbus.MultipleWriteError → Prop
  | pduTooLong :
      252 < sl.val.length →
      MultipleWriteOutcome function sl (.Err .PduTooLong)
  | tooShort :
      ¬ 252 < sl.val.length →
      sl.val.length < 5 →
      MultipleWriteOutcome function sl (.Err .LengthMismatch)
  | quantityZero (bc : U8) :
      ¬ 252 < sl.val.length →
      sl.val[4]? = some bc →
      (word16 (rangeValue sl.val).quantity).val = 0 →
      MultipleWriteOutcome function sl (.Err .QuantityOutOfRange)
  | quantityTooLarge (bc : U8) :
      ¬ 252 < sl.val.length →
      sl.val[4]? = some bc →
      (word16 (rangeValue sl.val).quantity).val ≠ 0 →
      (multipleLimit function).val < (word16 (rangeValue sl.val).quantity).val →
      MultipleWriteOutcome function sl (.Err .QuantityOutOfRange)
  | byteCountMismatch (bc : U8) :
      ¬ 252 < sl.val.length →
      sl.val[4]? = some bc →
      (word16 (rangeValue sl.val).quantity).val ≠ 0 →
      ¬ (multipleLimit function).val < (word16 (rangeValue sl.val).quantity).val →
      bc.val ≠ multipleByteCount function (word16 (rangeValue sl.val).quantity).val →
      MultipleWriteOutcome function sl (.Err .ByteCountMismatch)
  | lengthMismatch (bc : U8) :
      ¬ 252 < sl.val.length →
      sl.val[4]? = some bc →
      (word16 (rangeValue sl.val).quantity).val ≠ 0 →
      ¬ (multipleLimit function).val < (word16 (rangeValue sl.val).quantity).val →
      bc.val = multipleByteCount function (word16 (rangeValue sl.val).quantity).val →
      sl.val.length ≠ 5 + bc.val →
      MultipleWriteOutcome function sl (.Err .LengthMismatch)
  | addressOutOfRange (bc : U8) :
      ¬ 252 < sl.val.length →
      sl.val[4]? = some bc →
      (word16 (rangeValue sl.val).quantity).val ≠ 0 →
      ¬ (multipleLimit function).val < (word16 (rangeValue sl.val).quantity).val →
      bc.val = multipleByteCount function (word16 (rangeValue sl.val).quantity).val →
      sl.val.length = 5 + bc.val →
      65536 < (word16 (rangeValue sl.val).start).val + (word16 (rangeValue sl.val).quantity).val →
      MultipleWriteOutcome function sl (.Err .AddressOutOfRange)
  | valid (bc : U8) (w : modbus.MultipleWrite) :
      ¬ 252 < sl.val.length →
      sl.val[4]? = some bc →
      (word16 (rangeValue sl.val).quantity).val ≠ 0 →
      ¬ (multipleLimit function).val < (word16 (rangeValue sl.val).quantity).val →
      bc.val = multipleByteCount function (word16 (rangeValue sl.val).quantity).val →
      sl.val.length = 5 + bc.val →
      ¬ 65536 < (word16 (rangeValue sl.val).start).val + (word16 (rangeValue sl.val).quantity).val →
      MultipleWriteFields w
        (word16 (rangeValue sl.val).start).val
        (word16 (rangeValue sl.val).quantity).val
        sl.val.length →
      MultipleWriteOutcome function sl (.Ok w)

theorem cast_u8_usize (b : U8) : (UScalar.cast .Usize b).val = b.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  have := b.hmax
  scalar_tac

theorem cast_u16_u32 (b : U16) : (UScalar.cast .U32 b).val = b.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  have := b.hmax
  scalar_tac

theorem read_multiple_write_effect (function : modbus.MultipleWriteFunction) (sl : Slice U8) :
    ∃ r, modbus.read_multiple_write function sl = ok r ∧
      MultipleWriteOutcome function sl r := by
  unfold modbus.read_multiple_write
  rw [max_pdu_sub_one, bind_ok]
  by_cases hl : 252 < sl.val.length
  · have hn : Slice.len sl > 252#usize := hl
    exact ⟨.Err .PduTooLong, by simp [hn], .pduTooLong hl⟩
  have hn : ¬ Slice.len sl > 252#usize := hl
  simp only [hn, ↓reduceIte, byte_at_spec, bind_ok]
  by_cases h5 : sl.val.length < 5
  · have hnone : sl.val[(4#usize).val]? = none :=
      List.getElem?_eq_none (by simp only [show (4#usize).val = 4 by rfl]; omega)
    exact ⟨.Err .LengthMismatch, by rw [hnone], .tooShort hl h5⟩
  have hlt4 : 4 < sl.val.length := by omega
  have h4 : 4 ≤ sl.val.length := by omega
  have hbc : sl.val[(4#usize).val]? = some sl.val[4] := List.getElem?_eq_getElem hlt4
  rw [hbc]
  dsimp only
  simp only [read_range_effect, h4, ↓reduceIte, bind_ok, u16_get_eq]
  set rS := core.num.U16.from_be_bytes (rangeValue sl.val).start
  set rQ := core.num.U16.from_be_bytes (rangeValue sl.val).quantity
  set bc := sl.val[4]
  by_cases hq0 : rQ.val = 0
  · have hz : rQ = 0#u16 := UScalar.eq_of_val_eq hq0
    exact ⟨.Err .QuantityOutOfRange, by simp [hz], .quantityZero bc hl hbc hq0⟩
  have hz : rQ ≠ 0#u16 := fun h => hq0 (congrArg UScalar.val h)
  simp only [hz, ↓reduceIte, multiple_limit_effect, bind_ok]
  by_cases hql : (multipleLimit function).val < rQ.val
  · have hgt : rQ > multipleLimit function := hql
    exact ⟨.Err .QuantityOutOfRange, by simp [hgt], .quantityTooLarge bc hl hbc hq0 hql⟩
  have hgt : ¬ rQ > multipleLimit function := hql
  simp only [hgt, ↓reduceIte, lift, bind_ok]
  obtain ⟨expected, hex, hexv⟩ := multiple_bytes_effect function rQ
  rw [hex, bind_ok]
  by_cases hc : bc.val ≠ multipleByteCount function rQ.val
  · have hne : (UScalar.cast .Usize bc != expected) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      apply hc
      have hv := congrArg UScalar.val h
      rw [cast_u8_usize, hexv] at hv
      exact hv
    exact ⟨.Err .ByteCountMismatch, by simp [hne], .byteCountMismatch bc hl hbc hq0 hql hc⟩
  have hceq_nat : bc.val = multipleByteCount function rQ.val := by omega
  have hceq : UScalar.cast .Usize bc = expected :=
    UScalar.eq_of_val_eq (by rw [cast_u8_usize, hexv]; exact hceq_nat)
  have hbne : (UScalar.cast .Usize bc != expected) = false := by simp [hceq]
  simp only [hbne, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨total, ht, htv⟩ := Library.ok_of_spec (Usize.add_spec
    (x := 5#usize) (y := UScalar.cast .Usize bc)
    (by rw [cast_u8_usize]; have := bc.hmax; scalar_tac))
  rw [ht, bind_ok]
  have htv' : total.val = 5 + bc.val := by
    simpa only [cast_u8_usize, show (5#usize).val = 5 by rfl] using htv
  by_cases hn5 : sl.val.length ≠ 5 + bc.val
  · have hne : (Slice.len sl != total) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      apply hn5
      have hv := congrArg UScalar.val h
      simpa [htv'] using hv
    exact ⟨.Err .LengthMismatch, by simp [hne], .lengthMismatch bc hl hbc hq0 hql hceq_nat hn5⟩
  have hlen_eq : sl.val.length = 5 + bc.val := by omega
  have hteq : Slice.len sl = total := UScalar.eq_of_val_eq (by rw [htv']; exact hlen_eq)
  have hlne : (Slice.len sl != total) = false := by simp [hteq]
  simp only [hlne, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨sum, hsum, hsumv⟩ := Library.ok_of_spec (U32.add_spec
    (x := UScalar.cast .U32 rS) (y := UScalar.cast .U32 rQ)
    (by rw [cast_u16_u32, cast_u16_u32]; have := rS.hmax; have := rQ.hmax; scalar_tac))
  rw [hsum, bind_ok]
  have hsumv' : sum.val = rS.val + rQ.val := by
    rw [hsumv, cast_u16_u32, cast_u16_u32]
  by_cases hadd : 65536 < rS.val + rQ.val
  · have hgt' : sum > 65536#u32 := by
      have : (65536#u32).val = 65536 := rfl
      show (65536#u32).val < sum.val
      omega
    exact ⟨.Err .AddressOutOfRange, by simp [hgt'],
      .addressOutOfRange bc hl hbc hq0 hql hceq_nat hlen_eq hadd⟩
  have hgt' : ¬ sum > 65536#u32 := by
    have : (65536#u32).val = 65536 := rfl
    show ¬ (65536#u32).val < sum.val
    omega
  simp only [hgt', ↓reduceIte]
  exact ⟨_, rfl, .valid bc _ hl hbc hq0 hql hceq_nat hlen_eq hadd ⟨rfl, rfl, ⟨rfl, rfl⟩⟩⟩

end ModbusEffect

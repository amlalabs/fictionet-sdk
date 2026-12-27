import ModbusProofs.Effect.ReadRange

/-! # Effect lemmas for primary-table read requests (`validate_read`, `read_request`) -/

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus

namespace ModbusEffect

def readLimit : modbus.ReadFunction → U16
  | .Coils => 2000#u16
  | .DiscreteInputs => 2000#u16
  | .HoldingRegisters => 125#u16
  | .InputRegisters => 125#u16

theorem read_limit_effect (function : modbus.ReadFunction) :
    modbus.read_limit function = ok (readLimit function) := by
  cases function <;> rfl

theorem validate_read_effect (function : modbus.ReadFunction) (range : modbus.ReadRange) :
    modbus.validate_read function range =
      ok (if (word16 range.quantity).val = 0 then .Err .QuantityOutOfRange
          else if (readLimit function).val < (word16 range.quantity).val then .Err .QuantityOutOfRange
          else if 65536 < (word16 range.start).val + (word16 range.quantity).val then .Err .AddressOutOfRange
          else .Ok range) := by
  unfold modbus.validate_read
  rw [read_limit_effect, bind_ok]
  simp only [u16_get_eq, bind_ok]
  by_cases hz : (word16 range.quantity).val = 0
  · have hq : word16 range.quantity = 0#u16 := UScalar.eq_of_val_eq hz
    simp only [hq, ↓reduceIte]
    rfl
  · have hq : word16 range.quantity ≠ 0#u16 := fun h => hz (congrArg UScalar.val h)
    simp only [hz, hq, ↓reduceIte]
    by_cases hlim : (readLimit function).val < (word16 range.quantity).val
    · have hgt : word16 range.quantity > readLimit function := hlim
      simp only [hgt, hlim, ↓reduceIte]
    · have hgt : ¬ word16 range.quantity > readLimit function := hlim
      simp only [hgt, hlim, ↓reduceIte]
      have ha : (UScalar.cast .U32 (word16 range.start)).val = (word16 range.start).val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
        have := (word16 range.start).hmax
        scalar_tac
      have hqv : (UScalar.cast .U32 (word16 range.quantity)).val = (word16 range.quantity).val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
        have := (word16 range.quantity).hmax
        scalar_tac
      obtain ⟨sum, hs, hv⟩ := Library.ok_of_spec (U32.add_spec
        (x := UScalar.cast .U32 (word16 range.start))
        (y := UScalar.cast .U32 (word16 range.quantity))
        (by rw [ha, hqv]; have := (word16 range.start).hmax; have := (word16 range.quantity).hmax; scalar_tac))
      simp only [lift, bind_ok, hs]
      have hsv : sum.val = (word16 range.start).val + (word16 range.quantity).val := by
        simpa only [ha, hqv] using hv
      by_cases hadd : 65536 < (word16 range.start).val + (word16 range.quantity).val
      · have hgt' : sum > 65536#u32 := by
          have : (65536#u32).val = 65536 := rfl
          show (65536#u32).val < sum.val
          omega
        simp only [hgt', hadd, ↓reduceIte]
      · have hgt' : ¬ sum > 65536#u32 := by
          have : (65536#u32).val = 65536 := rfl
          show ¬ (65536#u32).val < sum.val
          omega
        simp only [hgt', hadd, ↓reduceIte]

theorem read_request_effect (function : modbus.ReadFunction) (sl : Slice U8) :
    modbus.read_request function sl =
      if 252 < sl.val.length then ok (.Err .PduTooLong)
      else if sl.val.length ≠ 4 then ok (.Err .LengthMismatch)
      else modbus.validate_read function (rangeValue sl.val) := by
  unfold modbus.read_request
  rw [max_pdu_sub_one, bind_ok]
  by_cases hl : 252 < sl.val.length
  · have hh : Slice.len sl > 252#usize := hl
    simp [hl, hh]
  · have hh : ¬ Slice.len sl > 252#usize := hl
    simp only [hl, hh, ↓reduceIte]
    by_cases hn : sl.val.length ≠ 4
    · have hh' : Slice.len sl ≠ 4#usize := by intro h; exact hn (congrArg UScalar.val h)
      simp [hn, hh']
    · have h4 : sl.val.length = 4 := by omega
      have hh' : Slice.len sl = 4#usize := UScalar.eq_of_val_eq h4
      simp only [hn, hh', ↓reduceIte]
      simp [range_read_effect, h4]

end ModbusEffect

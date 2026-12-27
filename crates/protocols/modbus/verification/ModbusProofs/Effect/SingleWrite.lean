import ModbusProofs.Effect.ReadRange

/-! # Effect lemma for `modbus.read_single_write` -/

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus

namespace ModbusEffect

def singleWriteDecoded (function : modbus.SingleWriteFunction) (v : modbus.ReadRange) :
    core.result.Result modbus.SingleWriteRequest modbus.SingleWriteError :=
  match function with
  | .Coil =>
    if word16 v.quantity = 65280#u16 then .Ok (.Coil (word16 v.start) true)
    else if word16 v.quantity = 0#u16 then .Ok (.Coil (word16 v.start) false)
    else .Err .IllegalCoilValue
  | .Register => .Ok (.Register (word16 v.start) (word16 v.quantity))

theorem read_single_write_effect (function : modbus.SingleWriteFunction) (sl : Slice U8) :
    modbus.read_single_write function sl =
      if 252 < sl.val.length then ok (.Err .PduTooLong)
      else if sl.val.length ≠ 4 then ok (.Err .LengthMismatch)
      else ok (singleWriteDecoded function (rangeValue sl.val)) := by
  unfold modbus.read_single_write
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
      have hcheck : (Slice.len sl != 4#usize) = false := by simp [hh']
      simp only [hn, hcheck, Bool.false_eq_true, ↓reduceIte]
      simp only [range_read_effect, show ¬ sl.val.length < 4 by omega, ↓reduceIte,
        bind_ok, u16_get_eq]
      cases function <;> simp [singleWriteDecoded]
      split_ifs <;> rfl

end ModbusEffect

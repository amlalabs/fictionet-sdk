import ModbusProofs.Effect.Header

/-! # Effect lemma for `modbus.read_fifo_request` -/

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus

namespace ModbusEffect

theorem split2_effect (s : Slice U8) (h : 2 ≤ s.val.length) :
    fictionet_pz.split 2#usize s = ok (some (arr2 s.val 0, s.drop 2#usize)) := by
  have hn : ¬ s.length < (2#usize).val := by simp [Slice.length]; omega
  have ha : Pz.headOf 2#usize s hn = arr2 s.val 0 := by
    apply Std.Array.ext
    rw [Pz.headOf_val]
    obtain ⟨a, b, rest, hlist⟩ : ∃ a b rest, s.val = a :: b :: rest := by
      match hv : s.val, h with
      | a :: b :: rest, _ => exact ⟨a, b, rest, rfl⟩
      | [], h | [_], h => simp at h
    simp [arr2, hlist]
  rw [Pz.split_eq, dite_eq_right_of_eq_false (eq_false hn), ha]

theorem read_fifo_request_effect (data : Slice U8) :
    modbus.read_fifo_request data =
      if 252 < data.val.length then ok (.Err .PduTooLong)
      else if data.val.length ≠ 2 then ok (.Err .LengthMismatch)
      else ok (.Ok (word16 (arr2 data.val 0))) := by
  unfold modbus.read_fifo_request
  rw [max_pdu_sub_one, bind_ok]
  by_cases hl : 252 < data.val.length
  · have hn : Slice.len data > 252#usize := hl
    simp [hl, hn]
  · have hn : ¬ Slice.len data > 252#usize := hl
    simp only [hl, hn, ↓reduceIte]
    by_cases htwo : data.val.length ≠ 2
    · have hc : Slice.len data ≠ 2#usize := by
        intro h; exact htwo (by simpa using congrArg UScalar.val h)
      simp [htwo, hc]
    · have h2 : data.val.length = 2 := by omega
      have hc : Slice.len data = 2#usize := UScalar.eq_of_val_eq h2
      have hcheck : (Slice.len data != 2#usize) = false := by simp [hc]
      simp only [htwo, hcheck, Bool.false_eq_true, ↓reduceIte,
        split2_effect data (by omega), bind_ok, u16_get_eq]
      rfl

end ModbusEffect

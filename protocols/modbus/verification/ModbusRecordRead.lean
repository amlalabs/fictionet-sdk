import CodecMeaning.Read
import CodecMeaning.Pull

/-! # A big-endian `u16` read straight from the slice

The FIFO and diagnostic requests read their first word with
`Int::<u16, Be>::read`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Wire CodecMeaning

namespace ModbusRecordRead

/-- `Int::<u16, Be>::read`, called directly: the number of the first two
bytes when there are two, and nothing otherwise. -/
theorem u16_be_read_eq (s : Slice U8) :
    layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.read
      parse.Be.Insts.Fictionet_codecParseEndian s =
      ok (if 2 ≤ s.val.length then some (uintOf .U16 (beNat (s.val.take 2)), 2#usize)
        else none) := by
  have he : layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.read
      parse.Be.Insts.Fictionet_codecParseEndian s = _ :=
    uint_read_eq 2#usize _ _ be_number u16_number s
  rw [he]
  by_cases h : 2 ≤ s.val.length
  · have hb : beNat (s.val.take 2) ≤ 65535 := by
      have hn := beNat_lt (s.val.take 2)
      have h2 : (s.val.take 2).length ≤ 2 := by simp
      have : 256 ^ (s.val.take 2).length ≤ 256 ^ 2 := Nat.pow_le_pow_right (by omega) h2
      omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show (2#usize).val ≠ 0 ∧ (2#usize).val ≤ 8 ∧
      (2#usize).val ≤ s.val.length ∧ beNat (s.val.take (2#usize).val) ≤ 65535 from
      ⟨by decide, by decide, h, hb⟩)), ite_eq_left_of_eq_true _ _ (eq_true h)]
    all_goals rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬((2#usize).val ≠ 0 ∧ (2#usize).val ≤ 8 ∧
      (2#usize).val ≤ s.val.length ∧ beNat (s.val.take (2#usize).val) ≤ 65535) from
      fun hc => h hc.2.2.1)), ite_eq_right_of_eq_false _ _ (eq_false h)]

#print axioms u16_be_read_eq

end ModbusRecordRead

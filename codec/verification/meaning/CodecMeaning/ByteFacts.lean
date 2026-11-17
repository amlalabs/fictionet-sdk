import WirePrelude

namespace Wire

open Aeneas.Std

theorem beNat_zero_iff (bytes : Bytes) :
    beNat bytes = 0 ↔ ∀ b ∈ bytes, b = 0#u8 := by
  induction bytes with
  | nil => simp
  | cons b bytes ih =>
    rw [beNat_cons, Nat.add_eq_zero_iff, Nat.mul_eq_zero, ih]
    have positive : 256 ^ bytes.length ≠ 0 := pow_ne_zero _ (by decide)
    simp only [positive, or_false, List.mem_cons, forall_eq_or_imp]
    exact and_congr ⟨fun h => UScalar.eq_of_val_eq h, fun h => congrArg UScalar.val h⟩ Iff.rfl

#print axioms beNat_zero_iff

theorem beNat_take (bytes : Bytes) (n : Nat) :
    beNat (bytes.take n) = beNat bytes / 256 ^ (bytes.length - n) := by
  have split := beNat_append (bytes.take n) (bytes.drop n)
  rw [List.take_append_drop, List.length_drop] at split
  have small := beNat_lt (bytes.drop n)
  rw [List.length_drop] at small
  rw [split, Nat.mul_comm (beNat (bytes.take n)), Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt small, Nat.add_zero]

#print axioms beNat_take

end Wire

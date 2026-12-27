import FictionetLayerTcp

/-! # `arrive::has`, the one place proofs read it

`has flags bit` answers whether the header flag `bit` is set in `flags`:
`flags & bit != 0`. `has_eq` states it and is the only proof that unfolds
`arrive.has`. A proof that tests a flag rewrites with `has_eq`, or with
`has_bit` for a flag of one bit, which answers that bit of `flags`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerHas

/-- The effect lemma of `arrive::has`: the flag is set when `flags & bit` is
not zero. -/
theorem has_eq (flags bit : U8) : arrive.has flags bit = ok ((flags &&& bit) != 0#u8) := by
  unfold arrive.has
  simp only [lift, bind_ok]

/-- `flags & bit != 0` for a flag of one bit at position `k` is that bit of
`flags`. -/
theorem and_bit_ne_zero (flags bit : U8) (k : Nat) (one : bit.val = 2 ^ k) :
    ((flags &&& bit) != 0#u8) = flags.val.testBit k := by
  cases hb : flags.val.testBit k
  · have zero : (flags &&& bit).val = 0 := by
      rw [UScalar.val_and, one, Nat.and_two_pow, hb]; simp
    have : flags &&& bit = 0#u8 := UScalar.eq_of_val_eq zero
    simp [this]
  · have nonzero : flags &&& bit ≠ 0#u8 := by
      intro h0
      have zero : (flags &&& bit).val = 0 := by rw [h0]; rfl
      rw [UScalar.val_and, one, Nat.and_two_pow, hb] at zero
      simp only [Bool.toNat_true, one_mul] at zero
      exact absurd zero (Nat.ne_of_gt (Nat.two_pow_pos k))
    simp [nonzero]

/-- `has` on a flag of one bit at position `k` answers that bit of `flags`. -/
theorem has_bit (flags bit : U8) (k : Nat) (one : bit.val = 2 ^ k) :
    arrive.has flags bit = ok (flags.val.testBit k) := by
  rw [has_eq, and_bit_ne_zero flags bit k one]

/-- `has` answers, and its answer says whether `flags & bit` is zero. -/
theorem has_iff (flags bit : U8) :
    ∃ b : Bool, arrive.has flags bit = ok b ∧
      (b = true ↔ (flags &&& bit) ≠ 0#u8) ∧ (b = false ↔ (flags &&& bit) = 0#u8) :=
  ⟨(flags &&& bit) != 0#u8, has_eq flags bit, by simp, by simp⟩

end TcpLayerHas

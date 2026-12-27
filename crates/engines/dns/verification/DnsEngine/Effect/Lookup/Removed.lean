import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `lookup::removed`, the one place proofs read it

Server `j` was removed after a failure when bit `j` of the lookup's
`removed` mask is set; a server at `64` or past it never is.

`removed_eq` states what it does; this file is the only one that unfolds
`lookup.removed`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Lookup

variable {S A : Usize}

/-- Bit `j` of the lookup's `removed` mask. -/
def removedBit (p : Pending S A) (j : Nat) : Bool :=
  decide (j < 64 ∧ p.removed.val / 2 ^ j % 2 = 1)

/-- The effect of `lookup::removed`. -/
theorem removed_eq (p : Pending S A) (j : Usize) : lookup.removed p j = ok (removedBit p j.val) := by
  unfold lookup.removed removedBit
  by_cases hj : j >= 64#usize
  · have : ¬ (j.val < 64) := by scalar_tac
    simp [hj, this]
  · have hjv : j.val < 64 := by scalar_tac
    obtain ⟨z, hz, hzv, -⟩ := ok_of_spec
      (UScalar.ShiftRight_spec (x := p.removed) (y := j) (by scalar_tac))
    have hand : (z &&& 1#u64).val = p.removed.val / 2 ^ j.val % 2 := by
      rw [UScalar.val_and, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod, hzv,
        Nat.shiftRight_eq_div_pow]
    simp only [hj, ↓reduceIte, hz, lift, bind_ok]
    rcases Nat.mod_two_eq_zero_or_one (p.removed.val / 2 ^ j.val) with h | h
    · have hne : ¬ (z &&& 1#u64 = 1#u64) := fun he => by
        have := congrArg UScalar.val he
        rw [hand, h] at this
        simp at this
      simp [hne, h]
    · have he : z &&& 1#u64 = 1#u64 := UScalar.eq_of_val_eq (by rw [hand, h]; rfl)
      simp [he, h, hjv]

end DnsEffect.Lookup

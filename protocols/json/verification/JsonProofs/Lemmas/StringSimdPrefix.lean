module

public import JsonProofs.Lemmas.StringSimdMask
import all Aeneas.Std.Scalar.SaturatingOps

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_proto_json

namespace JsonProtoSpec.StringSimd

private theorem saturating_sub_val (limit decoded : Usize) :
    (core.num.Usize.saturating_sub limit decoded).val = limit.val - decoded.val := by
  change (max 0 (limit.val - decoded.val)) % 2 ^ UScalarTy.Usize.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := limit.hmax
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  scalar_tac

/-- A vector prefix advances only across plain bytes that fit the remaining
decoded-byte budget. When no bytes are skipped, the original state is kept. -/
def VectorPrefix (input : Slice U8) (start limit decoded next count : Usize) : Prop :=
  start.val ≤ next.val ∧ count.val = decoded.val + (next.val - start.val) ∧
    (start.val < next.val → next.val ≤ input.val.length ∧ count.val ≤ limit.val) ∧
    ∀ i, start.val ≤ i → i < next.val → Plain input.val[i]!.bv

/-- Both compile-time choices supply an admissible plain prefix. When the
budget prevents the full vector skip, the scalar loop starts at its old state. -/
@[step] theorem vector_plain_prefix_spec (input : Slice U8) (start limit decoded : Usize) :
    lex.vector_plain_prefix input start limit decoded ⦃ (next : Usize) (count : Usize) =>
      VectorPrefix input start limit decoded next count ⦄ := by
  rw [lex.vector_plain_prefix]
  split
  · step with first_special_spec as ⟨stop, stopSpec⟩
    obtain ⟨monotone, within, plain⟩ := stopSpec
    step as ⟨length, lengthVal, _⟩
    simp only [lift, bind_ok]
    split
    · simp [VectorPrefix]
      intro i lower upper
      omega
    · rename_i fits
      have allowed : length.val ≤ limit.val - decoded.val := by
        simpa only [gt_iff_lt, UScalar.lt_equiv, saturating_sub_val, Nat.not_lt]
          using fits
      have addRoom : decoded.val + length.val ≤ Usize.max := by
        have hd : decoded.val ≤ Usize.max := by scalar_tac
        have hl : limit.val ≤ Usize.max := by scalar_tac
        omega
      step as ⟨count, countVal⟩
      refine ⟨monotone, ?_, ?_, plain⟩
      · rw [countVal, lengthVal]
      · intro active
        exact ⟨within active, by omega⟩
  · simp [VectorPrefix]
    intro i lower upper
    omega

end JsonProtoSpec.StringSimd

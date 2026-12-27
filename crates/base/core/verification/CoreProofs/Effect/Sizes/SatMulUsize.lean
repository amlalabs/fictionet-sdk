module

public import FictionetCore.Groups.sizes_sat_mul_usize
import all FictionetCore.Groups.sizes_sat_mul_usize
public import Library

@[expose] public section

/-! # `sizes::sat_mul_usize`, the one place proofs read it

`sat_mul_usize a b` multiplies two sizes and saturates at `usize::MAX`
instead of overflowing: zero when either is zero, `usize::MAX` when the
product does not fit, the product otherwise. All three are
`min (a * b) Usize.max`, the value of `satMul a b` (`satMul_val`).

`sat_mul_usize_eq` states the call; it is the only proof that unfolds
`sizes.sat_mul_usize`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect

/-- The product of `a` and `b`, saturated at `usize::MAX`. -/
def satMul (a b : Usize) : Usize :=
  UScalar.ofNatCore (min (a.val * b.val) Usize.max) (by
    have bound := Nat.min_le_right (a.val * b.val) Usize.max
    have top := (core.num.Usize.MAX : Usize).hBounds
    have value : (core.num.Usize.MAX : Usize).val = Usize.max := by scalar_tac
    exact Nat.lt_of_le_of_lt bound (value ▸ top))

theorem satMul_val (a b : Usize) : (satMul a b).val = min (a.val * b.val) Usize.max := by
  simp only [satMul, UScalar.ofNatCore_val_eq]

/-- A product that fits is the saturated one. -/
theorem satMul_of_ok {a b c : Usize} (h : a * b = ok c) : c = satMul a b := by
  have product := Library.mul_val h
  have top : c.val ≤ Usize.max := by scalar_tac
  refine UScalar.eq_of_val_eq ?_
  rw [satMul_val, ← product, Nat.min_eq_left top]

/-- A saturated product other than `usize::MAX` is the product. -/
theorem satMul_val_of_ne_max {a b : Usize} (h : satMul a b ≠ core.num.Usize.MAX) :
    (satMul a b).val = a.val * b.val := by
  have value := satMul_val a b
  have top : (core.num.Usize.MAX : Usize).val = Usize.max := by scalar_tac
  have below : (satMul a b).val ≠ Usize.max := fun e => h (UScalar.eq_of_val_eq (e.trans top.symm))
  omega

/-- The effect lemma of `sizes::sat_mul_usize`. -/
theorem sat_mul_usize_eq (a b : Usize) : sizes.sat_mul_usize a b = ok (satMul a b) := by
  unfold sizes.sat_mul_usize
  have hmax : (core.num.Usize.MAX : Usize).val = Usize.max := by scalar_tac
  by_cases hz : ((a = 0#usize) || (b = 0#usize)) = true
  · simp only [hz, ↓reduceIte]
    refine congrArg ok (UScalar.eq_of_val_eq ?_)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hz
    rcases hz with rfl | rfl <;> simp [satMul_val]
  · simp only [hz]
    have hbpos : 0 < b.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hz
      have : b.val ≠ 0 := fun h0 => hz.right (UScalar.eq_of_val_eq (by simpa using h0))
      omega
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := core.num.Usize.MAX) (y := b) (by omega)
    rw [hmax] at hqv
    rw [hq, bind_ok]
    by_cases hgt : a > q
    · simp only [hgt, ↓reduceIte]
      refine congrArg ok (UScalar.eq_of_val_eq ?_)
      have hqa : q.val < a.val := hgt
      rw [hqv] at hqa
      have hover : Usize.max < a.val * b.val := (Nat.div_lt_iff_lt_mul hbpos).mp hqa
      rw [satMul_val, hmax, Nat.min_eq_right (Nat.le_of_lt hover)]
    · simp only [hgt, ↓reduceIte]
      have hle : a.val * b.val ≤ Usize.max := by
        have haq : a.val ≤ q.val := by have : ¬ (q.val < a.val) := hgt; omega
        rw [hqv] at haq
        exact (Nat.le_div_iff_mul_le hbpos).mp haq
      apply (Library.mul_iff a b (satMul a b)).mpr
      rw [satMul_val, Nat.min_eq_left hle]

end CoreEffect

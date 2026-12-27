module

public import JsonProofs.Lemmas.InterfaceLexical
public import Mathlib.Algebra.Order.Field.Rat
import all JsonProofs.Lemmas.InterfaceLexical
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

public section

namespace JsonProtoSpec

theorem Decimal.interoperable_zero : Decimal.zero.interoperable = true := by
  simp only [Decimal.interoperable]

/-- Significands in distinct decimal decades have the order of their
scientific exponents. -/
theorem decimalDecade_lt {a b : ℚ} (aHigh : a < 10) (bLow : 1 ≤ b)
    {x y : Int} (earlier : x < y) : a * (10 : ℚ) ^ x < b * (10 : ℚ) ^ y := by
  have power : (10 : ℚ) ^ (x + 1) ≤ 10 ^ y := zpow_le_zpow_right₀ (by norm_num) (by omega)
  calc
    a * (10 : ℚ) ^ x < 10 * 10 ^ x := mul_lt_mul_of_pos_right aHigh (zpow_pos (by norm_num) _)
    _ = 10 ^ (x + 1) := by rw [zpow_add_one₀ (by norm_num), mul_comm]
    _ ≤ 10 ^ y := power
    _ ≤ b * 10 ^ y := le_mul_of_one_le_left (zpow_pos (by norm_num : (0 : ℚ) < 10) y).le bLow

set_option exponentiation.threshold 1200 in
/-- The interface's natural-number comparisons are cross-multiplied
comparisons with the exact rational binary64 endpoints. -/
theorem Decimal.interoperable_nonzero_iff (negative : Bool) (coefficient : Nat) (scale : Int) :
    (Decimal.nonzero negative coefficient scale).interoperable = true ↔
      1 / (2 : ℚ) ^ (1074 : Nat) ≤ (coefficient : ℚ) * (10 : ℚ) ^ scale ∧
      (coefficient : ℚ) * (10 : ℚ) ^ scale ≤ ((2 : ℚ) ^ (53 : Nat) - 1) * 2 ^ (971 : Nat) := by
  have scaleEq : scale = (scale.toNat : Int) - ((-scale).toNat : Int) := by omega
  have powers : (10 : ℚ) ^ scale =
      (10 : ℚ) ^ scale.toNat / (10 : ℚ) ^ (-scale).toNat := by
    conv_lhs => rw [scaleEq]
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  have maxSub : (((2 ^ 53 - 1 : Nat) : ℚ)) = (2 : ℚ) ^ (53 : Nat) - 1 := by
    norm_num
  have maxCast : ((((2 ^ 53 - 1) * 2 ^ 971 : Nat)) : ℚ) =
      ((2 : ℚ) ^ (53 : Nat) - 1) * 2 ^ (971 : Nat) := by
    simp only [Nat.cast_mul, maxSub, Nat.cast_pow, Nat.cast_ofNat]
  have minCast : (((2 ^ 1074 : Nat)) : ℚ) = (2 : ℚ) ^ (1074 : Nat) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  have positive : (0 : ℚ) < (10 : ℚ) ^ (-scale).toNat := by positivity
  simp only [Decimal.interoperable, Bool.and_eq_true, decide_eq_true_eq, powers,
    ← mul_div_assoc, div_le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ (1074 : Nat)) positive,
    div_le_iff₀ positive, one_mul]
  rw [mul_comm (((2 : ℚ) ^ (53 : Nat) - 1) * 2 ^ (971 : Nat))]
  have castOrder (a b : Nat) : a ≤ b ↔ (a : ℚ) ≤ (b : ℚ) := Nat.cast_le.symm
  rw [castOrder (10 ^ (-scale).toNat) (coefficient * 10 ^ scale.toNat * 2 ^ 1074),
    castOrder (coefficient * 10 ^ scale.toNat) (10 ^ (-scale).toNat * ((2 ^ 53 - 1) * 2 ^ 971))]
  simp only [Nat.cast_mul, maxCast, minCast, Nat.cast_pow, Nat.cast_ofNat]

end JsonProtoSpec

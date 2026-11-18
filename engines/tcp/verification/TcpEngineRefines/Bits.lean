import TcpEngineRefines.Basic

/-! # Word bit operations: the receive window's bitmap primitives

The receive window keeps one bit per slot. `trailing_zeros`,
`trailing_ones` and `mask` are stated over the word's value as a natural
number, for every word: bit `i` of `x` is `x / 2^i % 2`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines
/-- A word's complement. -/
theorem not_val (x : U64) : (~~~x).val = 2 ^ 64 - (x.val + 1) := by
  have h : (~~~x).bv.toNat = 2 ^ 64 - 1 - x.bv.toNat := by
    simp [UScalar.bv_not, BitVec.toNat_not]
  have : x.val < 2 ^ 64 := by scalar_tac
  change (~~~x).bv.toNat = _
  rw [h]
  change 2 ^ 64 - 1 - x.val = _
  omega

/-- The bits of `x - 1` and of `x` around the lowest set bit `k`: `x` is
`2^(k+1) q + 2^k`, so `x - 1` is `2^(k+1) q + (2^k - 1)`. -/
private theorem around_lowest (x k : Nat) (low : x % 2 ^ k = 0) (bit : x.testBit k = true) :
    x = 2 ^ (k + 1) * (x / 2 ^ (k + 1)) + 2 ^ k := by
  have div : x / 2 ^ k % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at bit
    simpa using bit
  have mod : x % 2 ^ (k + 1) = 2 ^ k := by
    rw [Nat.pow_succ, Nat.mod_mul, low, div]
    simp
  have := Nat.div_add_mod x (2 ^ (k + 1))
  omega

/-- `!x & (x - 1)` (wrapping) is the run of ones below the lowest set bit
of `x`, all 64 bits for zero. -/
theorem below_lowest (x k : Nat) (x64 : x < 2 ^ 64) (k64 : k ≤ 64) (low : x % 2 ^ k = 0)
    (bit : k < 64 → x.testBit k = true) :
    (2 ^ 64 - (x + 1)) &&& ((x + (2 ^ 64 - 1)) % 2 ^ 64) = 2 ^ k - 1 := by
  by_cases z : x = 0
  · subst z
    have : k = 64 := by
      by_contra ne
      have := bit (by omega)
      simp at this
    subst this
    simp
  · have k_lt : k < 64 := by
      by_contra ge
      have : k = 64 := by omega
      subst this
      rw [Nat.mod_eq_of_lt x64] at low
      exact z low
    have split := around_lowest x k low (bit k_lt)
    generalize x / 2 ^ (k + 1) = q at split
    have sub : (x + (2 ^ 64 - 1)) % 2 ^ 64 = 2 ^ (k + 1) * q + (2 ^ k - 1) := by
      have : x + (2 ^ 64 - 1) = (x - 1) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
    rw [sub]
    apply Nat.eq_of_testBit_eq
    intro i
    have kpos : 2 ^ k - 1 < 2 ^ (k + 1) := by
      have := Nat.two_pow_pos k
      rw [Nat.pow_succ]; omega
    have kone : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have xbit : x.testBit i = if i < k + 1 then decide (i = k) else q.testBit (i - (k + 1)) := by
      rw [split, Nat.testBit_two_pow_mul_add q kone, Nat.testBit_two_pow]
      split <;> simp [eq_comm]
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_succ x64, Nat.testBit_two_pow_mul_add q kpos,
      Nat.testBit_two_pow_sub_one, xbit]
    by_cases hi : i < k
    · simp [hi, show i < k + 1 by omega, show i ≠ k by omega, show i < 64 by omega]
    · by_cases hk : i = k
      · subst hk; simp
      · simp [show ¬ i < k + 1 by omega, hi]

/-- A word of `k` low ones has `64 - k` leading zeros. -/
theorem leading_zeros_low_ones (y : U64) (k : Nat) (k64 : k ≤ 64) (hy : y.val = 2 ^ k - 1) :
    (core.num.U64.leading_zeros y).val = 64 - k := by
  have lz : (core.num.U64.leading_zeros y).val = BitVec.leadingZeros y.bv % 2 ^ 32 := by
    unfold core.num.U64.leading_zeros
    simp only [UScalar.val]
    rfl
  have v : y.bv.toNat = 2 ^ k - 1 := hy
  rw [lz]
  unfold BitVec.leadingZeros
  by_cases k0 : k = 0
  · subst k0
    have : y.bv = 0 := by apply BitVec.eq_of_toNat_eq; simpa using v
    simp [this]
  · have ne : y.bv ≠ 0 := by
      intro e
      rw [e] at v
      have := Nat.one_lt_two_pow k0
      simp at v
      omega
    have log : Nat.log 2 y.bv.toNat = k - 1 := by
      rw [v]
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · have : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
        have := Nat.two_pow_pos (k - 1)
        omega
      · rw [show k - 1 + 1 = k by omega]
        have := Nat.two_pow_pos k
        omega
    simp only [ne, ↓reduceIte, log]
    omega

/-- `trailing_zeros`: the index of the lowest set bit, or 64 for zero. -/
theorem trailing_zeros_spec (x : U64) :
    receive.trailing_zeros x ⦃ r => r.val ≤ 64 ∧ x.val % 2 ^ r.val = 0 ∧
      (r.val < 64 → x.val / 2 ^ r.val % 2 = 1) ⦄ := by
  have x64 : x.val < 2 ^ 64 := by scalar_tac
  -- The lowest set bit of `x`, or 64.
  obtain ⟨k, k64, low, bit⟩ : ∃ k, k ≤ 64 ∧ x.val % 2 ^ k = 0 ∧
      (k < 64 → x.val.testBit k = true) := by
    by_cases z : x.val = 0
    · exact ⟨64, le_refl _, by simp [z], fun h => absurd h (lt_irrefl _)⟩
    · have ex : ∃ i, x.val.testBit i = true := Nat.exists_testBit_of_ne_zero z
      let k := Nat.find ex
      have kbit : x.val.testBit k = true := Nat.find_spec ex
      have below : ∀ i < k, x.val.testBit i = false := fun i hi => by
        simpa using Nat.find_min ex hi
      have k_lt : k < 64 := by
        by_contra ge
        have := Nat.testBit_lt_two_pow (show x.val < 2 ^ k from
          lt_of_lt_of_le x64 (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [kbit] at this
        simp at this
      refine ⟨k, by omega, ?_, fun _ => kbit⟩
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hi : i < k
      · simp [hi, below i hi]
      · simp [hi]
  have below : (~~~x &&& core.num.U64.wrapping_sub x 1#u64).val = 2 ^ k - 1 := by
    rw [UScalar.val_and, not_val, core.num.U64.wrapping_sub_val_eq]
    have : UScalar.size UScalarTy.U64 = 2 ^ 64 := by scalar_tac
    rw [this]
    simp only [show (1#u64 : U64).val = 1 from rfl]
    exact below_lowest x.val k x64 k64 low bit
  have lz := leading_zeros_low_ones _ k k64 below
  unfold receive.trailing_zeros
  simp only [lift, bind_ok]
  step*
  have hr : r.val = k := by scalar_tac
  rw [hr]
  refine ⟨k64, low, fun hk => ?_⟩
  have := bit hk
  rw [Nat.testBit_eq_decide_div_mod_eq] at this
  simpa using this

/-- `trailing_ones`: the bits below the result are set, and the bit at it
is clear unless the result is 64. -/
theorem trailing_ones_spec (x : U64) :
    receive.trailing_ones x ⦃ r => r.val ≤ 64 ∧ (∀ i < r.val, x.val.testBit i = true) ∧
      (r.val < 64 → x.val.testBit r.val = false) ⦄ := by
  unfold receive.trailing_ones
  simp only [lift, bind_ok]
  obtain ⟨r, hr, le, low, at_r⟩ := TableProofs.ok_of_spec (trailing_zeros_spec (~~~x))
  rw [hr, spec_ok]
  have x64 : x.val < 2 ^ 64 := by scalar_tac
  have bit : ∀ i, (~~~x).val.testBit i = (decide (i < 64) && !x.val.testBit i) := fun i => by
    rw [not_val]; exact Nat.testBit_two_pow_sub_succ x64 i
  refine ⟨le, fun i hi => ?_, fun hlt => ?_⟩
  · have z : (~~~x).val.testBit i = false := by
      have := Nat.testBit_mod_two_pow (~~~x).val r.val i
      rw [low, Nat.zero_testBit] at this
      simp [hi] at this
      exact this
    rw [bit] at z
    simpa [show i < 64 by omega] using z
  · have o : (~~~x).val.testBit r.val = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp [at_r hlt]
    rw [bit] at o
    simpa [hlt] using o

/-- The bits of a run of `n` ones moved up by `a`, within a word. -/
private theorem run_bits (a n i : Nat) (fits : a + n ≤ 64) :
    ((2 ^ n - 1) <<< a % 2 ^ 64).testBit i = decide (a ≤ i ∧ i < a + n) := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  omega

/-- `mask`: the bits `[at, at + n)`, for `at < 64` and `at + n ≤ 64`. -/
theorem mask_spec (a n : U64) (low : a.val < 64) (fits : a.val + n.val ≤ 64) :
    send.mask a n ⦃ r => ∀ i, r.val.testBit i = decide (a.val ≤ i ∧ i < a.val + n.val) ⦄ := by
  unfold send.mask
  have size : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  by_cases hn : n < 64#u64
  · simp only [hn, ↓reduceIte]
    have n64 : n.val < 64 := by scalar_tac
    have pow : 2 ^ n.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) n64
    step as ⟨x, x_post⟩
    have hx : x.val = 2 ^ n.val := by
      rw [x_post, size, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt pow]
    have one : (1#u64 : U64).val ≤ x.val := by rw [hx]; exact Nat.one_le_two_pow
    step as ⟨o, o_post⟩
    step as ⟨r, r_post⟩
    rename_i i
    rw [r_post, o_post, hx, size]
    exact run_bits a.val n.val i fits
  · simp only [hn, ↓reduceIte, bind_ok]
    have n64 : n.val = 64 := by scalar_tac
    have a0 : a.val = 0 := by omega
    step as ⟨r, r_post⟩
    rename_i i
    have hmax : U64.rMax = 2 ^ 64 - 1 := rfl
    rw [r_post, hmax, size, n64, a0]
    exact run_bits 0 64 i (by omega)

#print axioms trailing_zeros_spec
#print axioms trailing_ones_spec
#print axioms mask_spec

end TcpEngineRefines

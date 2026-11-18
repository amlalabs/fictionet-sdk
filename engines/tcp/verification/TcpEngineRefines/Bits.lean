import TcpEngineRefines.Basic

/-! # Word bit operations: the receive window's bitmap primitives

The receive window keeps one bit per slot. `trailing_zeros`,
`trailing_ones` and `mask` are stated over the word's value as a natural
number, for every word: bit `i` of `x` is `x / 2^i % 2`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-- The low `k` bits of a word, for the masks the search uses. -/
theorem and_low (x : U64) (k : Nat) (c : U64) (hc : c.val = 2 ^ k - 1) :
    (x &&& c).val = x.val % 2 ^ k := by
  rw [UScalar.val_and, hc, Nat.and_two_pow_sub_one_eq_mod]

theorem and_32 (x : U64) : (x &&& 4294967295#u64).val = x.val % 4294967296 :=
  and_low x 32 _ (by simp)
theorem and_16 (x : U64) : (x &&& 65535#u64).val = x.val % 65536 := and_low x 16 _ (by simp)
theorem and_8 (x : U64) : (x &&& 255#u64).val = x.val % 256 := and_low x 8 _ (by simp)
theorem and_4 (x : U64) : (x &&& 15#u64).val = x.val % 16 := and_low x 4 _ (by simp)
theorem and_2 (x : U64) : (x &&& 3#u64).val = x.val % 4 := and_low x 2 _ (by simp)
theorem and_1 (x : U64) : (x &&& 1#u64).val = x.val % 2 := and_low x 1 _ (by simp)

/-- The low `2b` bits split into the low `b` and the `b` above them. -/
private theorem mod_double (y b : Nat) :
    y % 2 ^ (2 * b) = y % 2 ^ b + 2 ^ b * (y / 2 ^ b % 2 ^ b) := by
  rw [show 2 * b = b + b by omega, Nat.pow_add, Nat.mod_mul]

/-- One halving stage of `trailing_zeros`' search: if the low `k` bits of
`y` are clear, the count moves up by `k` and `y` down by `k` bits. -/
@[step]
theorem tz_stage (y n k c : U64) (s : I32) (hs : s.val = k.val) (hk : k.val ≤ 32)
    (hc : c.val = 2 ^ k.val - 1) (hn : n.val + k.val ≤ 64) :
    (if y &&& c = 0#u64 then do
        let m ← n + k
        let z ← y >>> s
        ok (m, z)
      else ok (n, y)) ⦃ p => (y.val % 2 ^ k.val ≠ 0 ∧ p.1.val = n.val ∧ p.2.val = y.val) ∨
        (y.val % 2 ^ k.val = 0 ∧ p.1.val = n.val + k.val ∧ p.2.val = y.val / 2 ^ k.val) ⦄ := by
  have low : (y &&& c).val = y.val % 2 ^ k.val := and_low y k.val c hc
  by_cases h : y &&& c = 0#u64
  · have hz : y.val % 2 ^ k.val = 0 := by rw [← low, h]; rfl
    simp only [h, ↓reduceIte]
    step*
    right
    refine ⟨hz, m_post, ?_⟩
    rw [z_post, Nat.shiftRight_eq_div_pow]
    congr 2
    scalar_tac
  · have hnz : y.val % 2 ^ k.val ≠ 0 := by
      intro e; apply h; apply UScalar.eq_of_val_eq; rw [low, e]; rfl
    simp only [h, ↓reduceIte, spec_ok]
    simp [hnz]

/-- A stage keeps the search's invariant: `y` is `x` moved down by `n`
bits, all clear, and the low bits of `y` still to search are not all
clear. -/
private theorem tz_inv (x y n y' n' b : Nat) (hy : y = x / 2 ^ n) (hx : x % 2 ^ n = 0)
    (hnz : y % 2 ^ (2 * b) ≠ 0)
    (st : (y % 2 ^ b ≠ 0 ∧ n' = n ∧ y' = y) ∨ (y % 2 ^ b = 0 ∧ n' = n + b ∧ y' = y / 2 ^ b)) :
    y' = x / 2 ^ n' ∧ x % 2 ^ n' = 0 ∧ y' % 2 ^ b ≠ 0 ∧ n' ≤ n + b := by
  rcases st with ⟨h, e1, e2⟩ | ⟨hz, e1, e2⟩
  · subst e1 e2; exact ⟨hy, hx, h, by omega⟩
  · subst e1 e2
    refine ⟨?_, ?_, ?_, le_refl _⟩
    · rw [hy, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    · rw [Nat.pow_add, Nat.mod_mul, hx, ← hy, hz]; simp
    · intro e
      apply hnz
      rw [mod_double, hz, e]; simp

/-- The search's end, low bit set: the count is the lowest set bit. -/
private theorem tz_last_set (x y n : Nat) (hy : y = x / 2 ^ n) (hx : x % 2 ^ n = 0) (hn : n ≤ 62)
    (odd : ¬ y % 2 = 0) : n ≤ 64 ∧ x % 2 ^ n = 0 ∧ (n < 64 → x / 2 ^ n % 2 = 1) :=
  ⟨by omega, hx, fun _ => by rw [← hy]; omega⟩

/-- The search's end, low bit clear: the next bit is set, so it is the
lowest. -/
private theorem tz_last_clear (x y n r : Nat) (hy : y = x / 2 ^ n) (hx : x % 2 ^ n = 0)
    (hn : n ≤ 62) (two : y % 2 ^ 2 ≠ 0) (even : y % 2 = 0) (hr : r = n + 1) :
    r ≤ 64 ∧ x % 2 ^ r = 0 ∧ (r < 64 → x / 2 ^ r % 2 = 1) := by
  subst hr
  refine ⟨by omega, ?_, fun _ => ?_⟩
  · rw [Nat.pow_succ, Nat.mod_mul, hx, ← hy, even]; simp
  · rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← hy]
    norm_num at two
    omega

/-- `trailing_zeros`: the index of the lowest set bit, or 64 for zero. -/
theorem trailing_zeros_spec (x : U64) :
    receive.trailing_zeros x ⦃ r => r.val ≤ 64 ∧ x.val % 2 ^ r.val = 0 ∧
      (r.val < 64 → x.val / 2 ^ r.val % 2 = 1) ⦄ := by
  unfold receive.trailing_zeros
  by_cases z : x = 0#u64
  · simp only [z, ↓reduceIte, spec_ok]
    simp
  · simp only [z, ↓reduceIte]
    have xpos : x.val ≠ 0 := by intro h; apply z; scalar_tac
    have x64 : x.val < 2 ^ 64 := by scalar_tac
    simp only [lift, bind_ok]
    step* by first | scalar_tac | omega
    all_goals
      obtain ⟨a1, b1, c1, d1⟩ := tz_inv x.val x.val 0 _ _ 32 (by simp) (Nat.mod_one _)
        (by rw [Nat.mod_eq_of_lt (by simpa using x64)]; exact xpos) (by simpa using n_post)
      obtain ⟨a2, b2, c2, d2⟩ := tz_inv x.val _ _ _ _ 16 a1 b1 (by simpa using c1) n1_post
      obtain ⟨a3, b3, c3, d3⟩ := tz_inv x.val _ _ _ _ 8 a2 b2 (by simpa using c2) n2_post
      obtain ⟨a4, b4, c4, d4⟩ := tz_inv x.val _ _ _ _ 4 a3 b3 (by simpa using c3) n3_post
      obtain ⟨a5, b5, c5, d5⟩ := tz_inv x.val _ _ _ _ 2 a4 b4 (by simpa using c4) n4_post
      have hv : (0#u64 : U64).val = 0 := rfl
      simp only [UScalar.eq_equiv, and_1, hv] at *
      by_cases ev : y4.val % 2 = 0
      · first
        | exact tz_last_clear x.val _ _ _ a5 b5 (by omega) c5 ev (by assumption)
        | omega
      · first
        | exact tz_last_set x.val _ _ a5 b5 (by omega) ev
        | omega

/-- A word's complement. -/
theorem not_val (x : U64) : (~~~x).val = 2 ^ 64 - (x.val + 1) := by
  have h : (~~~x).bv.toNat = 2 ^ 64 - 1 - x.bv.toNat := by
    simp [UScalar.bv_not, BitVec.toNat_not]
  have : x.val < 2 ^ 64 := by scalar_tac
  change (~~~x).bv.toNat = _
  rw [h]
  change 2 ^ 64 - 1 - x.val = _
  omega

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

#print axioms tz_stage
#print axioms trailing_zeros_spec
#print axioms trailing_ones_spec
#print axioms mask_spec

end TcpEngineRefines

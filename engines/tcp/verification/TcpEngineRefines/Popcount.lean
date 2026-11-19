import TcpEngineRefines.Basic

/-! # `send::ones`: the set bits of a word

`ones` is the branch-free population count (each 2-bit field counts its
bits, then 4-bit fields, then bytes, then the bytes are summed). Its
theorem says it returns the number of set bits among the word's 64, for
every word. The proof reads each stage as fields of a fixed width and
shows no stage carries from one field into the next.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-- How many of the 64 bits of `x` are set. -/
def popcount (x : Nat) : Nat := ∑ i ∈ Finset.range 64, (x.testBit i).toNat

/-- Field `j` of width `w` of `x`. -/
def fld (w j x : Nat) : Nat := x / 2 ^ (w * j) % 2 ^ w

private theorem low_fields (w x k : Nat) :
    x % 2 ^ (w * (k + 1)) = x % 2 ^ (w * k) + 2 ^ (w * k) * fld w k x := by
  unfold fld
  rw [show w * (k + 1) = w * k + w by ring, Nat.pow_add, Nat.mod_mul]

/-- No carry leaves the low `k` fields when each pair of fields fits. -/
private theorem low_no_carry (w x y : Nat) :
    ∀ k, (∀ i < k, fld w i x + fld w i y < 2 ^ w) →
      x % 2 ^ (w * k) + y % 2 ^ (w * k) < 2 ^ (w * k)
  | 0, _ => by simp [Nat.mod_one]
  | k + 1, h => by
    have ih := low_no_carry w x y k (fun i hi => h i (by omega))
    have hk := h k (by omega)
    rw [low_fields, low_fields, show w * (k + 1) = w * k + w by ring, Nat.pow_add]
    have := Nat.mul_le_mul_left (2 ^ (w * k)) (show fld w k x + fld w k y + 1 ≤ 2 ^ w by omega)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at this
    omega

/-- A field of a sum, when no field below it carries. -/
theorem fld_add (w x y j : Nat) (h : ∀ i ≤ j, fld w i x + fld w i y < 2 ^ w) :
    fld w j (x + y) = fld w j x + fld w j y := by
  have nc := low_no_carry w x y j (fun i hi => h i (by omega))
  have hj := h j le_rfl
  unfold fld at *
  have pos : 0 < 2 ^ (w * j) := Nat.two_pow_pos _
  have hx := Nat.mod_add_div x (2 ^ (w * j))
  have hy := Nat.mod_add_div y (2 ^ (w * j))
  have div : (x + y) / 2 ^ (w * j) = x / 2 ^ (w * j) + y / 2 ^ (w * j) := by
    have e : x + y = (x % 2 ^ (w * j) + y % 2 ^ (w * j)) +
        2 ^ (w * j) * (x / 2 ^ (w * j) + y / 2 ^ (w * j)) := by
      rw [Nat.mul_add]; omega
    rw [e, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt nc, Nat.zero_add]
  rw [div, Nat.add_mod, Nat.mod_eq_of_lt hj]

/-- A sum of two words whose fields fit has no carry out of the word. -/
theorem add_lt_of_fields (w m x y : Nat) (hx : x < 2 ^ (w * m)) (hy : y < 2 ^ (w * m))
    (h : ∀ i < m, fld w i x + fld w i y < 2 ^ w) : x + y < 2 ^ (w * m) := by
  have := low_no_carry w x y m h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- Moving down by `m` fields. -/
theorem fld_shift (w j m x : Nat) : fld w j (x >>> (w * m)) = fld w (j + m) x := by
  unfold fld
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 3
  ring

/-- The fields above a word are clear. -/
theorem fld_high (w m j x : Nat) (hx : x < 2 ^ (w * m)) (hj : m ≤ j) : fld w j x = 0 := by
  unfold fld
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega)
    (Nat.mul_le_mul_left w hj)))]
  simp

/-- A field of a word masked to the low `k` bits of each `w`-bit field. -/
theorem fld_mask (w k j z M : Nat) (hk : k ≤ w) (hj : w * j + w ≤ 64)
    (hM : ∀ p < 64, M.testBit p = decide (p % w < k)) :
    fld w j (z &&& M) = z / 2 ^ (w * j) % 2 ^ k := by
  unfold fld
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_and]
  by_cases hi : i < w
  · have m := hM (i + w * j) (by omega)
    have : (i + w * j) % w = i := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    rw [m, this]
    by_cases hik : i < k <;> simp [hi, hik]
  · simp [hi, show ¬ i < k by omega]

/-- Two words with the same fields are equal. -/
theorem eq_of_fld (w m x y : Nat) (hx : x < 2 ^ (w * m)) (hy : y < 2 ^ (w * m))
    (h : ∀ j < m, fld w j x = fld w j y) : x = y := by
  have low : ∀ k ≤ m, x % 2 ^ (w * k) = y % 2 ^ (w * k) := by
    intro k
    induction k with
    | zero => intro; simp [Nat.mod_one]
    | succ k ih =>
      intro hk
      rw [low_fields, low_fields, ih (by omega), h k (by omega)]
  have := low m le_rfl
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

private theorem m1_bits : ∀ p < 64, (6148914691236517205 : Nat).testBit p = decide (p % 2 < 1) := by
  decide

private theorem m2_bits : ∀ p < 64, (3689348814741910323 : Nat).testBit p = decide (p % 4 < 2) := by
  decide

private theorem m4_bits : ∀ p < 64, (1085102592571150095 : Nat).testBit p = decide (p % 8 < 4) := by
  decide

/-- Bit `i` of `x` as a number. -/
private def bit (x i : Nat) : Nat := x / 2 ^ i % 2

private theorem fld_one (x i : Nat) : fld 1 i x = bit x i := by simp [fld, bit]

private theorem fld_two (x j : Nat) : fld 2 j x = bit x (2 * j) + 2 * bit x (2 * j + 1) := by
  unfold fld bit
  rw [show (2 : Nat) ^ 2 = 2 * 2 by norm_num, Nat.mod_mul, Nat.div_div_eq_div_mul,
    ← Nat.pow_succ]

private theorem bit_le (x i : Nat) : bit x i ≤ 1 := by
  unfold bit; have := Nat.mod_lt (x / 2 ^ i) (show 0 < 2 by norm_num); omega

/-- The stages of `ones` on natural numbers, with their field values. -/
private theorem stages (x : Nat) (hx : x < 2 ^ 64) :
    let b := (x >>> 1) &&& 6148914691236517205
    let v1 := x - b
    let v2 := (v1 &&& 3689348814741910323) + ((v1 >>> 2) &&& 3689348814741910323)
    let i6 := v2 + (v2 >>> 4)
    let v3 := i6 &&& 1085102592571150095
    let v4 := v3 + (v3 >>> 8)
    let v5 := v4 + (v4 >>> 16)
    let v6 := v5 + (v5 >>> 32)
    b ≤ x ∧ v2 < 2 ^ 64 ∧ i6 < 2 ^ 64 ∧ v4 < 2 ^ 64 ∧ v5 < 2 ^ 64 ∧ v6 < 2 ^ 64 ∧
      v6 &&& 127 = popcount x := by
  intro b v1 v2 i6 v3 v4 v5 v6
  -- The masked words are below 2^64.
  have and_lt : ∀ a c : Nat, c < 2 ^ 64 → a &&& c < 2 ^ 64 := fun a c hc =>
    lt_of_le_of_lt Nat.and_le_right hc
  have shr_le : ∀ a s : Nat, a >>> s ≤ a := fun a s => by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
  -- Stage 1: each 2-bit field counts its two bits.
  have a_f : ∀ j < 32, fld 2 j (x &&& 6148914691236517205) = bit x (2 * j) := fun j hj => by
    rw [fld_mask 2 1 j x _ (by omega) (by omega) m1_bits]; rfl
  have b_f : ∀ j < 32, fld 2 j b = bit x (2 * j + 1) := fun j hj => by
    show fld 2 j ((x >>> 1) &&& 6148914691236517205) = _
    rw [fld_mask 2 1 j _ _ (by omega) (by omega) m1_bits, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]
    simp [bit, Nat.add_comm]
  have xa : x &&& 6148914691236517205 < 2 ^ (2 * 32) := and_lt _ _ (by norm_num)
  have xb : b < 2 ^ (2 * 32) := and_lt _ _ (by norm_num)
  have fb : ∀ j, fld 2 j b ≤ 1 := fun j => by
    by_cases hj : j < 32
    · rw [b_f j hj]; exact bit_le _ _
    · rw [fld_high 2 32 j b xb (by omega)]; omega
  have fa : ∀ j, fld 2 j (x &&& 6148914691236517205) ≤ 1 := fun j => by
    by_cases hj : j < 32
    · rw [a_f j hj]; exact bit_le _ _
    · rw [fld_high 2 32 j _ xa (by omega)]; omega
  have split : x = (x &&& 6148914691236517205) + b + b := by
    apply eq_of_fld 2 32 x _ (by simpa using hx)
    · apply add_lt_of_fields
      · exact add_lt_of_fields 2 32 _ _ xa xb (fun i _ => by have := fa i; have := fb i; omega)
      · exact xb
      · intro i _
        rw [fld_add 2 _ _ i (fun k _ => by have := fa k; have := fb k; omega)]
        have := fa i; have := fb i; norm_num; omega
    · intro j hj
      rw [fld_add 2 _ _ j, fld_add 2 _ _ j, a_f j hj, b_f j hj, fld_two]
      · omega
      · intro k _; have := fa k; have := fb k; norm_num; omega
      · intro k _
        rw [fld_add 2 _ _ k (fun i _ => by have := fa i; have := fb i; norm_num; omega)]
        have := fa k; have := fb k; norm_num; omega
  have hb : b ≤ x := by omega
  have v1_eq : v1 = (x &&& 6148914691236517205) + b := by
    show x - b = _; omega
  have v1_lt : v1 < 2 ^ (2 * 32) := by
    rw [v1_eq]; exact add_lt_of_fields 2 32 _ _ xa xb (fun i _ => by
      have := fa i; have := fb i; norm_num; omega)
  have f1 : ∀ j < 32, fld 2 j v1 = bit x (2 * j) + bit x (2 * j + 1) := fun j hj => by
    rw [v1_eq, fld_add 2 _ _ j (fun i _ => by have := fa i; have := fb i; norm_num; omega),
      a_f j hj, b_f j hj]
  have g1 : ∀ j, fld 2 j v1 ≤ 2 := fun j => by
    by_cases hj : j < 32
    · rw [f1 j hj]; have := bit_le x (2 * j); have := bit_le x (2 * j + 1); omega
    · rw [fld_high 2 32 j v1 v1_lt (by omega)]; omega
  -- Stage 2: each 4-bit field counts its four bits.
  have p_f : ∀ j < 16, fld 4 j (v1 &&& 3689348814741910323) = fld 2 (2 * j) v1 := fun j hj => by
    rw [fld_mask 4 2 j v1 _ (by omega) (by omega) m2_bits]
    unfold fld; congr 2; ring
  have q_f : ∀ j < 16, fld 4 j ((v1 >>> 2) &&& 3689348814741910323) = fld 2 (2 * j + 1) v1 :=
    fun j hj => by
    rw [fld_mask 4 2 j _ _ (by omega) (by omega) m2_bits, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]
    unfold fld; congr 2; ring
  have pl : v1 &&& 3689348814741910323 < 2 ^ (4 * 16) := and_lt _ _ (by norm_num)
  have ql : (v1 >>> 2) &&& 3689348814741910323 < 2 ^ (4 * 16) := and_lt _ _ (by norm_num)
  have gp : ∀ j, fld 4 j (v1 &&& 3689348814741910323) ≤ 2 := fun j => by
    by_cases hj : j < 16
    · rw [p_f j hj]; exact g1 _
    · rw [fld_high 4 16 j _ pl (by omega)]; omega
  have gq : ∀ j, fld 4 j ((v1 >>> 2) &&& 3689348814741910323) ≤ 2 := fun j => by
    by_cases hj : j < 16
    · rw [q_f j hj]; exact g1 _
    · rw [fld_high 4 16 j _ ql (by omega)]; omega
  have v2_lt : v2 < 2 ^ (4 * 16) := add_lt_of_fields 4 16 _ _ pl ql (fun i _ => by
    have := gp i; have := gq i; norm_num; omega)
  have f2 : ∀ j < 16, fld 4 j v2 = fld 2 (2 * j) v1 + fld 2 (2 * j + 1) v1 := fun j hj => by
    rw [fld_add 4 _ _ j (fun i _ => by have := gp i; have := gq i; norm_num; omega),
      p_f j hj, q_f j hj]
  have g2 : ∀ j, fld 4 j v2 ≤ 4 := fun j => by
    by_cases hj : j < 16
    · rw [f2 j hj]; have := g1 (2 * j); have := g1 (2 * j + 1); omega
    · rw [fld_high 4 16 j v2 v2_lt (by omega)]; omega
  -- Stage 3: each byte counts its eight bits.
  have s2_f : ∀ j, fld 4 j (v2 >>> 4) = fld 4 (j + 1) v2 := fun j => by
    rw [show (4 : Nat) = 4 * 1 by rfl, fld_shift]
  have s2_lt : v2 >>> 4 < 2 ^ (4 * 16) := lt_of_le_of_lt (shr_le _ _) v2_lt
  have i6_lt : i6 < 2 ^ (4 * 16) := add_lt_of_fields 4 16 _ _ v2_lt s2_lt (fun i _ => by
    rw [s2_f]; have := g2 i; have := g2 (i + 1); norm_num; omega)
  have fi6 : ∀ j, fld 4 j i6 = fld 4 j v2 + fld 4 (j + 1) v2 := fun j => by
    rw [fld_add 4 _ _ j (fun i _ => by rw [s2_f]; have := g2 i; have := g2 (i + 1); norm_num; omega),
      s2_f]
  have v3_lt : v3 < 2 ^ (8 * 8) := and_lt _ _ (by norm_num)
  have f3 : ∀ j < 8, fld 8 j v3 = fld 4 (2 * j) v2 + fld 4 (2 * j + 1) v2 := fun j hj => by
    rw [fld_mask 8 4 j i6 _ (by omega) (by omega) m4_bits, ← fi6]
    unfold fld; congr 2; ring
  have g3 : ∀ j, fld 8 j v3 ≤ 8 := fun j => by
    by_cases hj : j < 8
    · rw [f3 j hj]; have := g2 (2 * j); have := g2 (2 * j + 1); omega
    · rw [fld_high 8 8 j v3 v3_lt (by omega)]; omega
  -- Stages 4 to 6: the bytes are summed into the lowest.
  have sum_byte : ∀ (v : Nat) (m c : Nat), v < 2 ^ (8 * 8) → (∀ j, fld 8 j v ≤ c) → 2 * c < 256 →
      v + (v >>> (8 * m)) < 2 ^ (8 * 8) ∧
        ∀ j, fld 8 j (v + (v >>> (8 * m))) = fld 8 j v + fld 8 (j + m) v := by
    intro v m c hv hc hc2
    have sl : v >>> (8 * m) < 2 ^ (8 * 8) := lt_of_le_of_lt (shr_le _ _) hv
    have fits : ∀ i, fld 8 i v + fld 8 i (v >>> (8 * m)) < 2 ^ 8 := fun i => by
      rw [fld_shift]; have := hc i; have := hc (i + m); norm_num; omega
    exact ⟨add_lt_of_fields 8 8 _ _ hv sl (fun i _ => fits i),
      fun j => by rw [fld_add 8 _ _ j (fun i _ => fits i), fld_shift]⟩
  obtain ⟨v4_lt, f4⟩ := sum_byte v3 1 8 v3_lt g3 (by norm_num)
  have g4 : ∀ j, fld 8 j v4 ≤ 16 := fun j => by
    show fld 8 j (v3 + (v3 >>> (8 * 1))) ≤ 16
    rw [f4]; have := g3 j; have := g3 (j + 1); omega
  obtain ⟨v5_lt, f5⟩ := sum_byte v4 2 16 v4_lt g4 (by norm_num)
  have g5 : ∀ j, fld 8 j v5 ≤ 32 := fun j => by
    show fld 8 j (v4 + (v4 >>> (8 * 2))) ≤ 32
    rw [f5]; have := g4 j; have := g4 (j + 2); omega
  obtain ⟨v6_lt, f6⟩ := sum_byte v5 4 32 v5_lt g5 (by norm_num)
  refine ⟨hb, by simpa using v2_lt, by simpa using i6_lt, by simpa using v4_lt,
    by simpa using v5_lt, by simpa using v6_lt, ?_⟩
  -- The low byte of v6 is the count.
  have low : v6 &&& 127 = fld 8 0 v6 := by
    have h0 : fld 8 0 v6 ≤ 64 := by
      show fld 8 0 (v5 + (v5 >>> (8 * 4))) ≤ 64
      rw [f6]; have := g5 0; have := g5 4; simp only [Nat.zero_add] at *; omega
    have f0 : fld 8 0 v6 = v6 % 256 := by simp [fld]
    rw [f0] at h0 ⊢
    rw [show (127 : Nat) = 2 ^ 7 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
      ← Nat.mod_mod_of_dvd v6 (show 2 ^ 7 ∣ 256 by norm_num), Nat.mod_eq_of_lt (by omega)]
  have e6 : fld 8 0 v6 = fld 8 0 v5 + fld 8 4 v5 := by
    show fld 8 0 (v5 + (v5 >>> (8 * 4))) = _
    rw [f6]
  have e5 : ∀ j, fld 8 j v5 = fld 8 j v4 + fld 8 (j + 2) v4 := f5
  have e4 : ∀ j, fld 8 j v4 = fld 8 j v3 + fld 8 (j + 1) v3 := f4
  have pcx : popcount x = ∑ i ∈ Finset.range 64, bit x i := by
    unfold popcount
    apply Finset.sum_congr rfl
    intro i _
    unfold bit
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]
  rw [low, e6, e5, e5, e4, e4, e4, e4, pcx]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [f3 _ (by norm_num : (0 : Nat) < 8), f3 _ (by norm_num : (1 : Nat) < 8),
    f3 _ (by norm_num : (2 : Nat) < 8), f3 _ (by norm_num : (3 : Nat) < 8),
    f3 _ (by norm_num : (4 : Nat) < 8), f3 _ (by norm_num : (5 : Nat) < 8),
    f3 _ (by norm_num : (6 : Nat) < 8), f3 _ (by norm_num : (7 : Nat) < 8)]
  norm_num
  simp only [f2 _ (by norm_num : (0 : Nat) < 16), f2 _ (by norm_num : (1 : Nat) < 16),
    f2 _ (by norm_num : (2 : Nat) < 16), f2 _ (by norm_num : (3 : Nat) < 16),
    f2 _ (by norm_num : (4 : Nat) < 16), f2 _ (by norm_num : (5 : Nat) < 16),
    f2 _ (by norm_num : (6 : Nat) < 16), f2 _ (by norm_num : (7 : Nat) < 16),
    f2 _ (by norm_num : (8 : Nat) < 16), f2 _ (by norm_num : (9 : Nat) < 16),
    f2 _ (by norm_num : (10 : Nat) < 16), f2 _ (by norm_num : (11 : Nat) < 16),
    f2 _ (by norm_num : (12 : Nat) < 16), f2 _ (by norm_num : (13 : Nat) < 16),
    f2 _ (by norm_num : (14 : Nat) < 16), f2 _ (by norm_num : (15 : Nat) < 16)]
  norm_num
  have f1' : ∀ j, j < 32 → fld 2 j v1 = bit x (2 * j) + bit x (2 * j + 1) := f1
  simp only [f1' _ (by norm_num : (0 : Nat) < 32), f1' _ (by norm_num : (1 : Nat) < 32),
    f1' _ (by norm_num : (2 : Nat) < 32), f1' _ (by norm_num : (3 : Nat) < 32),
    f1' _ (by norm_num : (4 : Nat) < 32), f1' _ (by norm_num : (5 : Nat) < 32),
    f1' _ (by norm_num : (6 : Nat) < 32), f1' _ (by norm_num : (7 : Nat) < 32),
    f1' _ (by norm_num : (8 : Nat) < 32), f1' _ (by norm_num : (9 : Nat) < 32),
    f1' _ (by norm_num : (10 : Nat) < 32), f1' _ (by norm_num : (11 : Nat) < 32),
    f1' _ (by norm_num : (12 : Nat) < 32), f1' _ (by norm_num : (13 : Nat) < 32),
    f1' _ (by norm_num : (14 : Nat) < 32), f1' _ (by norm_num : (15 : Nat) < 32),
    f1' _ (by norm_num : (16 : Nat) < 32), f1' _ (by norm_num : (17 : Nat) < 32),
    f1' _ (by norm_num : (18 : Nat) < 32), f1' _ (by norm_num : (19 : Nat) < 32),
    f1' _ (by norm_num : (20 : Nat) < 32), f1' _ (by norm_num : (21 : Nat) < 32),
    f1' _ (by norm_num : (22 : Nat) < 32), f1' _ (by norm_num : (23 : Nat) < 32),
    f1' _ (by norm_num : (24 : Nat) < 32), f1' _ (by norm_num : (25 : Nat) < 32),
    f1' _ (by norm_num : (26 : Nat) < 32), f1' _ (by norm_num : (27 : Nat) < 32),
    f1' _ (by norm_num : (28 : Nat) < 32), f1' _ (by norm_num : (29 : Nat) < 32),
    f1' _ (by norm_num : (30 : Nat) < 32), f1' _ (by norm_num : (31 : Nat) < 32)]
  norm_num
  ring

/-- `ones`: the number of set bits of the word. -/
theorem ones_spec (x : U64) : send.ones x ⦃ r => r.val = popcount x.val ⦄ := by
  have hx : x.val < 2 ^ 64 := by scalar_tac
  obtain ⟨hb, h2, h6, h4, h5, h6', hpc⟩ := stages x.val hx
  have umax : U64.max = 2 ^ 64 - 1 := U64.max_eq
  have c1 : (6148914691236517205#u64 : U64).val = 6148914691236517205 := rfl
  have c2 : (3689348814741910323#u64 : U64).val = 3689348814741910323 := rfl
  have c4 : (1085102592571150095#u64 : U64).val = 1085102592571150095 := rfl
  have shr : ∀ (v : U64) (s : I32) (k : Nat), s.toNat = k → 0 ≤ s.val → s.val < 64 →
      ∃ r : U64, (v >>> s) = ok r ∧ r.val = v.val >>> k := by
    intro v s k hk h0 hs; subst hk
    obtain ⟨r, hr, hv, _⟩ := TableProofs.ok_of_spec (U64.ShiftRight_IScalar_spec v s h0 hs)
    exact ⟨r, hr, hv⟩
  obtain ⟨i, hi, hiv⟩ := shr x 1#i32 1 rfl (by decide) (by decide)
  obtain ⟨x1, hx1, hx1v, _⟩ := TableProofs.ok_of_spec
    (U64.sub_spec (x := x) (y := i &&& 6148914691236517205#u64)
      (by rw [UScalar.val_and, c1, hiv]; exact hb))
  rw [UScalar.val_and, c1, hiv] at hx1v
  obtain ⟨i3, hi3, hi3v⟩ := shr x1 2#i32 2 rfl (by decide) (by decide)
  obtain ⟨x2, hx2, hx2v⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := x1 &&& 3689348814741910323#u64) (y := i3 &&& 3689348814741910323#u64)
      (by rw [UScalar.val_and, UScalar.val_and, c2, hi3v, hx1v]; simp only [umax] at *; omega))
  rw [UScalar.val_and, UScalar.val_and, c2, hi3v, hx1v] at hx2v
  obtain ⟨i5, hi5, hi5v⟩ := shr x2 4#i32 4 rfl (by decide) (by decide)
  obtain ⟨i6, hi6, hi6v⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := x2) (y := i5) (by rw [hi5v, hx2v]; simp only [umax]; omega))
  rw [hi5v, hx2v] at hi6v
  obtain ⟨i7, hi7, hi7v⟩ := shr (i6 &&& 1085102592571150095#u64) 8#i32 8 rfl (by decide) (by decide)
  rw [UScalar.val_and, c4, hi6v] at hi7v
  obtain ⟨x4, hx4, hx4v⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := i6 &&& 1085102592571150095#u64) (y := i7)
      (by rw [hi7v, UScalar.val_and, c4, hi6v]; simp only [umax]; omega))
  rw [hi7v, UScalar.val_and, c4, hi6v] at hx4v
  obtain ⟨i8, hi8, hi8v⟩ := shr x4 16#i32 16 rfl (by decide) (by decide)
  obtain ⟨x5, hx5, hx5v⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := x4) (y := i8) (by rw [hi8v, hx4v]; simp only [umax]; omega))
  rw [hi8v, hx4v] at hx5v
  obtain ⟨i9, hi9, hi9v⟩ := shr x5 32#i32 32 rfl (by decide) (by decide)
  obtain ⟨x6, hx6, hx6v⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := x5) (y := i9) (by rw [hi9v, hx5v]; simp only [umax]; omega))
  rw [hi9v, hx5v] at hx6v
  unfold send.ones
  simp only [lift, bind_ok]
  simp only [hi, hx1, hi3, hx2, hi5, hi6, hi7, hx4, hi8, hx5, hi9, hx6, bind_ok]
  simp only [spec_ok, UScalar.val_and, hx6v, show (127#u64 : U64).val = 127 from rfl]
  exact hpc

#print axioms ones_spec

end TcpEngineRefines

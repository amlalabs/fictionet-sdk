import FictionetLayerTcp
import Library

/-! # `congestion::icbrt`, the one place proofs read it

`icbrt` computes the exact integer floor cube root of a `u64` by binary search
over `[0, 2642246)` (`2642245³ ≤ u64::MAX < 2642246³`).

`icbrt_eq` states `congestion.icbrt n = ok (icbrtVal n)`, and `icbrt_floor`
states its bounding property `r³ ≤ n < (r + 1)³`. This file is the only place
that unfolds `congestion.icbrt` or names `congestion.icbrt_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

private theorem cube_le_mono {a b : Nat} (h : a ≤ b) : a * a * a ≤ b * b * b :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) h

/-- Pure `Nat` binary search matching `icbrt`. -/
private def icbrtSearch (n lo hi : Nat) : Nat :=
  if h : lo + 1 < hi then
    let mid := lo + (hi - lo) / 2
    if mid * mid * mid ≤ n then
      icbrtSearch n mid hi
    else
      icbrtSearch n lo mid
  else
    lo
termination_by hi - lo

private theorem icbrtSearch_lt_hi (n lo hi : Nat) (hlt : lo < hi) :
    icbrtSearch n lo hi < hi := by
  rw [icbrtSearch]
  split
  · rename_i h1
    dsimp only
    split
    · exact icbrtSearch_lt_hi n _ hi (by omega)
    · exact Nat.lt_trans (icbrtSearch_lt_hi n lo _ (by omega)) (by omega)
  · exact hlt
termination_by hi - lo

private theorem icbrtSearch_bounds (n lo hi : Nat) (hlt : lo < hi)
    (hlo : lo * lo * lo ≤ n) (hhi : n < hi * hi * hi) :
    icbrtSearch n lo hi * icbrtSearch n lo hi * icbrtSearch n lo hi ≤ n ∧
      n < (icbrtSearch n lo hi + 1) * (icbrtSearch n lo hi + 1) * (icbrtSearch n lo hi + 1) := by
  rw [icbrtSearch]
  split
  · rename_i h1
    dsimp only
    split
    · rename_i h2
      exact icbrtSearch_bounds n _ hi (by omega) h2 hhi
    · rename_i h2
      exact icbrtSearch_bounds n lo _ (by omega) hlo (Nat.lt_of_not_le h2)
  · rename_i h1
    have heq : hi = lo + 1 := by omega
    subst heq
    exact ⟨hlo, hhi⟩
termination_by hi - lo

/-- The integer floor cube root of `n`. -/
def icbrtVal (n : U64) : U64 :=
  UScalar.ofNatCore (icbrtSearch n.val 0 2642246) (by
    have hlt := icbrtSearch_lt_hi n.val 0 2642246 (by omega)
    simp
    omega)

/-- The cube of `icbrtVal n` is at most `n`. -/
theorem icbrtVal_cube_le (n : U64) :
    (icbrtVal n).val * (icbrtVal n).val * (icbrtVal n).val ≤ n.val := by
  have hn : n.val < 2 ^ 64 := n.hBounds
  rcases icbrtSearch_bounds n.val 0 2642246 (by omega) (by omega) (by omega) with ⟨hlo, _⟩
  exact hlo

/-- The cube of `icbrtVal n + 1` is strictly greater than `n`. -/
theorem icbrtVal_lt_succ_cube (n : U64) :
    n.val < ((icbrtVal n).val + 1) * ((icbrtVal n).val + 1) * ((icbrtVal n).val + 1) := by
  have hn : n.val < 2 ^ 64 := n.hBounds
  rcases icbrtSearch_bounds n.val 0 2642246 (by omega) (by omega) (by omega) with ⟨_, hhi⟩
  exact hhi

/-- Any `U64` bracketing `n` between its cube and the next cube equals `icbrtVal n`. -/
theorem icbrtVal_eq_of_bounds {n r : U64}
    (hlo : r.val * r.val * r.val ≤ n.val)
    (hhi : n.val < (r.val + 1) * (r.val + 1) * (r.val + 1)) :
    icbrtVal n = r := by
  have h1 := icbrtVal_cube_le n
  have h2 := icbrtVal_lt_succ_cube n
  apply UScalar.eq_of_val_eq
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (icbrtVal n).val + 1 ≤ r.val := hlt
    have := cube_le_mono hle
    omega
  · have hle : r.val + 1 ≤ (icbrtVal n).val := hgt
    have := cube_le_mono hle
    omega

private theorem loop_eq (n lo hi : U64) (hlt : lo.val < hi.val) (hhi : hi.val ≤ 2642246) :
    congestion.icbrt_loop n lo hi =
      ok (UScalar.ofNatCore (icbrtSearch n.val lo.val hi.val) (by
        have hlt' := icbrtSearch_lt_hi n.val lo.val hi.val hlt
        simp
        omega)) := by
  have hmax : UScalar.max .U64 = 18446744073709551615 := by
    rw [UScalar.max_def]
    simp [UScalarTy.numBits]
  rw [congestion.icbrt_loop]
  obtain ⟨i, hi_eq, hiv⟩ := Library.add_ok lo 1#u64 (by rw [hmax]; change lo.val + 1 ≤ _; omega)
  rw [hi_eq, bind_ok]
  have hi_val : i.val = lo.val + 1 := hiv
  by_cases hcond : lo.val + 1 < hi.val
  · have hcond' : i < hi := by show i.val < hi.val; omega
    simp only [hcond', ↓reduceIte]
    obtain ⟨i1, hi1, hi1v⟩ := Library.sub_ok hi lo (by omega)
    rw [hi1, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := UScalar.div_spec i1 (y := 2#u64) (by decide)
    rw [hi2, bind_ok]
    have hi2_val : i2.val = (hi.val - lo.val) / 2 := by rw [hi2v, hi1v]; rfl
    obtain ⟨mid, hmid, hmidv⟩ := Library.add_ok lo i2 (by rw [hmax]; omega)
    rw [hmid, bind_ok]
    have hmid_val : mid.val = lo.val + (hi.val - lo.val) / 2 := by rw [hmidv, hi2_val]
    have hmid_cap : mid.val ≤ 2642245 := by omega
    have hmid2_le : mid.val * mid.val ≤ 2642245 * 2642245 :=
      Nat.mul_le_mul hmid_cap hmid_cap
    obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
      (UScalar.mul_spec (x := mid) (y := mid) (by rw [hmax]; omega))
    rw [hi3, bind_ok]
    have hmid3_le : mid.val * mid.val * mid.val ≤ 2642245 * 2642245 * 2642245 :=
      cube_le_mono hmid_cap
    obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec
      (UScalar.mul_spec (x := i3) (y := mid) (by rw [hmax, hi3v]; omega))
    rw [hi4, bind_ok]
    have hi4_val : i4.val = mid.val * mid.val * mid.val := by rw [hi4v, hi3v]
    by_cases hle : mid.val * mid.val * mid.val ≤ n.val
    · have hle' : i4 ≤ n := by show i4.val ≤ n.val; omega
      simp only [hle', ↓reduceIte]
      rw [loop_eq n mid hi (by omega) hhi]
      apply congrArg ok
      apply UScalar.eq_of_val_eq
      change icbrtSearch n.val mid.val hi.val = icbrtSearch n.val lo.val hi.val
      conv_rhs => unfold icbrtSearch
      simp only [hcond, ↓reduceDIte, ← hmid_val, hle, ↓reduceIte]
    · have hle' : ¬ (i4 ≤ n) := by show ¬ (i4.val ≤ n.val); omega
      simp only [hle', ↓reduceIte]
      rw [loop_eq n lo mid (by omega) (by omega)]
      apply congrArg ok
      apply UScalar.eq_of_val_eq
      change icbrtSearch n.val lo.val mid.val = icbrtSearch n.val lo.val hi.val
      conv_rhs => unfold icbrtSearch
      simp only [hcond, ↓reduceDIte, ← hmid_val, hle, ↓reduceIte]
  · have hcond' : ¬ (i < hi) := by show ¬ (i.val < hi.val); omega
    simp only [hcond', ↓reduceIte]
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    symm
    change icbrtSearch n.val lo.val hi.val = lo.val
    unfold icbrtSearch
    simp only [hcond, ↓reduceDIte]
termination_by hi.val - lo.val

/-- The effect lemma of `congestion::icbrt`, the only proof that unfolds it. -/
theorem icbrt_eq (n : U64) : congestion.icbrt n = ok (icbrtVal n) := by
  unfold congestion.icbrt
  exact loop_eq n 0#u64 2642246#u64 (by decide) (by decide)

/-- `icbrt` always answers the integer floor cube root. -/
theorem icbrt_floor (n : U64) :
    ∃ r, congestion.icbrt n = ok r ∧
      r.val * r.val * r.val ≤ n.val ∧ n.val < (r.val + 1) * (r.val + 1) * (r.val + 1) :=
  ⟨icbrtVal n, icbrt_eq n, icbrtVal_cube_le n, icbrtVal_lt_succ_cube n⟩

end TcpEffect.Congestion

import FictionetLayerTcp
import Library

/-! # `congestion::cubic_k_ms`, the one place proofs read it

`cubic_k_ms` computes RFC 9438 section 4.2 Figure 2's `K` in milliseconds:
- `0` when `w_max ≤ cwnd_epoch` or `mss = 0`;
- otherwise `icbrt(min(2_500_000_000 * (w_max - cwnd_epoch) / mss, u64::MAX))`.

`cubic_k_ms_effect` states a run as `CubicKMsRun`. It is the only proof that
unfolds `congestion.cubic_k_ms`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- The radicand passed to `icbrt` in `cubic_k_ms`, clamped to `U64.max`. -/
def cubicKArg (w_max cwnd_epoch mss : U64) : U64 :=
  UScalar.ofNatCore (min (2500000000 * (w_max.val - cwnd_epoch.val) / mss.val) U64.max) (by
    have hmax : U64.max = 2 ^ 64 - 1 := by rw [U64.max_eq]; decide
    simp
    omega)

/-- Numeric value of `cubicKArg`. -/
theorem cubicKArg_val (w_max cwnd_epoch mss : U64) :
    (cubicKArg w_max cwnd_epoch mss).val =
      min (2500000000 * (w_max.val - cwnd_epoch.val) / mss.val) U64.max := rfl

/-- What a run of `congestion::cubic_k_ms` answered. -/
inductive CubicKMsRun (w_max cwnd_epoch mss : U64) : U64 → Prop
  /-- Already at or above `W_max`, or `mss = 0`: `K` is zero. -/
  | zero (degenerate : w_max.val ≤ cwnd_epoch.val ∨ mss = 0#u64) :
      CubicKMsRun w_max cwnd_epoch mss 0#u64
  /-- Below `W_max` with positive `mss`: `icbrt` of the clamped radicand. -/
  | positive {r : U64}
      (below : cwnd_epoch.val < w_max.val)
      (posMss : mss ≠ 0#u64)
      (root : congestion.icbrt (cubicKArg w_max cwnd_epoch mss) = ok r) :
      CubicKMsRun w_max cwnd_epoch mss r

private theorem cubic_k_ms_positive_eq (w_max cwnd_epoch mss : U64)
    (hbelow : cwnd_epoch.val < w_max.val) (hpos : mss ≠ 0#u64) :
    congestion.cubic_k_ms w_max cwnd_epoch mss =
      congestion.icbrt (cubicKArg w_max cwnd_epoch mss) := by
  unfold congestion.cubic_k_ms
  have hnotle : ¬ (w_max ≤ cwnd_epoch) := by show ¬ (w_max.val ≤ cwnd_epoch.val); omega
  have hcond : ((w_max <= cwnd_epoch) || (mss = 0#u64)) = false := by
    simp [hnotle, hpos]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨diff64, hdiff, hdiffv⟩ := Library.sub_ok w_max cwnd_epoch (by omega)
  rw [hdiff, bind_ok]
  simp only [lift, bind_ok]
  have hcast_diff : (UScalar.cast .U128 diff64).val = w_max.val - cwnd_epoch.val := by
    rw [UScalar.cast_val_eq, hdiffv]
    have hlt := diff64.hBounds
    simp at *
    omega
  have hmax128 : UScalar.max .U128 = 2 ^ 128 - 1 := by
    rw [UScalar.max_def]
    simp [UScalarTy.numBits]
  have hprod_le : (2500000000#u128 : U128).val * (UScalar.cast .U128 diff64).val ≤
      UScalar.max .U128 := by
    rw [hcast_diff, hmax128]
    have := w_max.hBounds
    simp at *
    omega
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
    (UScalar.mul_spec (x := 2500000000#u128) (y := UScalar.cast .U128 diff64) hprod_le)
  rw [hi1, bind_ok]
  have hi1_val : i1.val = 2500000000 * (w_max.val - cwnd_epoch.val) := by
    rw [hi1v, hcast_diff]; rfl
  have hcast_mss : (UScalar.cast .U128 mss).val = mss.val := by
    rw [UScalar.cast_val_eq]
    have := mss.hBounds
    simp at *
    omega
  have hmne : (UScalar.cast .U128 mss).val ≠ 0 := by
    rw [hcast_mss]
    intro hz
    exact hpos (UScalar.eq_of_val_eq hz)
  obtain ⟨arg, harg, hargv⟩ := UScalar.div_spec i1 (y := UScalar.cast .U128 mss) hmne
  rw [harg, bind_ok]
  have harg_val : arg.val = 2500000000 * (w_max.val - cwnd_epoch.val) / mss.val := by
    rw [hargv, hi1_val, hcast_mss]
  have hmax64_eq : (core.num.U64.MAX : U64).val = U64.max := by
    rw [U64.max_eq]; rfl
  have hmax64 : (UScalar.cast .U128 core.num.U64.MAX).val = U64.max := by
    rw [UScalar.cast_val_eq, hmax64_eq, U64.max_eq]
    decide
  by_cases hgt : U64.max < arg.val
  · have hgt' : arg > UScalar.cast .U128 core.num.U64.MAX := by
      show (UScalar.cast .U128 core.num.U64.MAX).val < arg.val
      rw [hmax64]; exact hgt
    simp only [hgt', ↓reduceIte, bind_ok]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [hmax64_eq, cubicKArg_val, ← harg_val]
    omega
  · have hgt' : ¬ (arg > UScalar.cast .U128 core.num.U64.MAX) := by
      show ¬ ((UScalar.cast .U128 core.num.U64.MAX).val < arg.val)
      rw [hmax64]; exact hgt
    simp only [hgt', ↓reduceIte, bind_ok]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, cubicKArg_val, ← harg_val]
    have hu64 : U64.max = 2 ^ 64 - 1 := by rw [U64.max_eq]; decide
    simp
    omega

/-- The effect lemma of `congestion::cubic_k_ms`. -/
theorem cubic_k_ms_effect (w_max cwnd_epoch mss r : U64) :
    congestion.cubic_k_ms w_max cwnd_epoch mss = ok r ↔
      CubicKMsRun w_max cwnd_epoch mss r := by
  constructor
  · intro h
    by_cases htriv : w_max.val ≤ cwnd_epoch.val ∨ mss = 0#u64
    · unfold congestion.cubic_k_ms at h
      have hcond : ((w_max <= cwnd_epoch) || (mss = 0#u64)) = true := by
        rcases htriv with hle | hz
        · have hle' : w_max ≤ cwnd_epoch := hle
          simp [hle']
        · simp [hz]
      simp only [hcond, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .zero htriv
    · have hgt : cwnd_epoch.val < w_max.val := by
        by_contra hle
        exact htriv (Or.inl (by omega))
      have hpos : mss ≠ 0#u64 := fun hz => htriv (Or.inr hz)
      rw [cubic_k_ms_positive_eq w_max cwnd_epoch mss hgt hpos] at h
      exact .positive hgt hpos h
  · intro run
    cases run with
    | zero degenerate =>
      unfold congestion.cubic_k_ms
      have hcond : ((w_max <= cwnd_epoch) || (mss = 0#u64)) = true := by
        rcases degenerate with hle | hz
        · have hle' : w_max ≤ cwnd_epoch := hle
          simp [hle']
        · simp [hz]
      simp only [hcond, ↓reduceIte]
    | positive below posMss root =>
      rw [cubic_k_ms_positive_eq w_max cwnd_epoch mss below posMss]
      exact root

end TcpEffect.Congestion

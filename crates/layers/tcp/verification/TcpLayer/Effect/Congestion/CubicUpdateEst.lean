import FictionetLayerTcp
import Library
import TcpLayer.Effect.Congestion.Constants

/-! # `congestion::cubic_update_est`, the one place proofs read it

`cubic_update_est` advances CUBIC's Reno-friendly window estimate `W_est` and
its remainder `est_rem` (RFC 9438 section 4.3 Figure 4):
- when `cwnd = 0`, returns `cb` unchanged;
- otherwise computes `num = est_rem + alpha_num * acked * mss` (with
  `alpha_num = 9` while `W_est < cwnd_prior`, else `17`) divided by
  `17 * cwnd`, adds the quotient (truncated to `u64`, saturating) to `W_est`
  capped at `LARGEST_WINDOW`, and stores the remainder (truncated to `u64`) in
  `est_rem`.

`cubic_update_est_effect` states a run as `CubicUpdateEstRun`. It is the only
proof that unfolds `congestion.cubic_update_est`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- Numerator multiplier `alpha_num`: `9` while `W_est < cwnd_prior`, else `17`. -/
def estAlphaNum (cb : congestion.Cubic) : Nat :=
  if cb.w_est.val < cb.cwnd_prior.val then 9 else 17

/-- Unclamped `u128` numerator `est_rem + alpha_num * acked * mss`. -/
def estNum (cb : congestion.Cubic) (mss acked : U64) : Nat :=
  cb.est_rem.val + estAlphaNum cb * acked.val * mss.val

/-- Denominator `17 * cwnd`. -/
def estDen (cwnd : U64) : Nat :=
  17 * cwnd.val

/-- Quotient increment truncated to `U64`. -/
def estInc (cb : congestion.Cubic) (cwnd mss acked : U64) : U64 :=
  UScalar.ofNatCore ((estNum cb mss acked / estDen cwnd) % 2 ^ 64) (by
    simp
    exact Nat.mod_lt _ (by decide))

/-- Remainder truncated to `U64`. -/
def estRem (cb : congestion.Cubic) (cwnd mss acked : U64) : U64 :=
  UScalar.ofNatCore ((estNum cb mss acked % estDen cwnd) % 2 ^ 64) (by
    simp
    exact Nat.mod_lt _ (by decide))

/-- Numeric value of `estInc`. -/
theorem estInc_val (cb : congestion.Cubic) (cwnd mss acked : U64) :
    (estInc cb cwnd mss acked).val = (estNum cb mss acked / estDen cwnd) % 2 ^ 64 := rfl

/-- Numeric value of `estRem`. -/
theorem estRem_val (cb : congestion.Cubic) (cwnd mss acked : U64) :
    (estRem cb cwnd mss acked).val = (estNum cb mss acked % estDen cwnd) % 2 ^ 64 := rfl

/-- What a run of `congestion::cubic_update_est` answered. -/
inductive CubicUpdateEstRun (cb : congestion.Cubic) (cwnd mss acked : U64) :
    congestion.Cubic → Prop
  /-- Zero `cwnd`: state is unchanged. -/
  | zeroCwnd (isZero : cwnd = 0#u64) :
      CubicUpdateEstRun cb cwnd mss acked cb
  /-- Positive `cwnd` with numerator fitting in `U128`: updates `w_est` and `est_rem`. -/
  | updated {w_est' : U64}
      (pos : cwnd ≠ 0#u64)
      (fits : estNum cb mss acked ≤ U128.max)
      (capped : seq.min64
        (core.num.U64.saturating_add cb.w_est (estInc cb cwnd mss acked))
        1073725440#u64 = ok w_est') :
      CubicUpdateEstRun cb cwnd mss acked
        { cb with w_est := w_est', est_rem := estRem cb cwnd mss acked }

/-- The effect lemma of `congestion::cubic_update_est`, the only proof that unfolds it. -/
theorem cubic_update_est_effect (cb : congestion.Cubic) (cwnd mss acked : U64)
    (out : congestion.Cubic) :
    congestion.cubic_update_est cb cwnd mss acked = ok out ↔
      CubicUpdateEstRun cb cwnd mss acked out := by
  unfold congestion.cubic_update_est
  constructor
  · intro h
    by_cases hcz : cwnd = 0#u64
    · simp only [hcz, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .zeroCwnd hcz
    · simp only [hcz, ↓reduceIte] at h
      obtain ⟨alpha, halpha, h1⟩ := Library.bind_ok_inv h
      have halpha_val : alpha.val = estAlphaNum cb := by
        unfold estAlphaNum
        by_cases hlt : cb.w_est.val < cb.cwnd_prior.val
        · have hlt' : cb.w_est < cb.cwnd_prior := hlt
          simp only [hlt', ↓reduceIte] at halpha
          cases Library.ok_inj halpha
          simp [hlt]
        · have hlt' : ¬ (cb.w_est < cb.cwnd_prior) := hlt
          simp only [hlt', ↓reduceIte] at halpha
          cases Library.ok_inj halpha
          simp [hlt]
      simp only [lift, bind_ok] at h1
      obtain ⟨den, hden, h2⟩ := Library.bind_ok_inv h1
      have hden_val : den.val = estDen cwnd := by
        rw [Library.mul_val hden, Library.cast_u64_u128_val]; rfl
      obtain ⟨i3, hi3, h3⟩ := Library.bind_ok_inv h2
      obtain ⟨i5, hi5, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨num, hnum, h5⟩ := Library.bind_ok_inv h4
      have hi3_val : i3.val = estAlphaNum cb * acked.val := by
        rw [Library.mul_val hi3, halpha_val, Library.cast_u64_u128_val]
      have hi5_val : i5.val = estAlphaNum cb * acked.val * mss.val := by
        rw [Library.mul_val hi5, hi3_val, Library.cast_u64_u128_val]
      have hnum_val : num.val = estNum cb mss acked := by
        rw [Library.add_val hnum, Library.cast_u64_u128_val, hi5_val]; rfl
      have hfits : estNum cb mss acked ≤ U128.max := by
        rw [← hnum_val]
        have := num.hBounds
        simp [U128.max, U128.numBits] at *
        omega
      have hden_ne : den.val ≠ 0 := by
        rw [hden_val]
        unfold estDen
        intro hz
        apply hcz
        exact UScalar.eq_of_val_eq (show cwnd.val = 0 by omega)
      obtain ⟨q, hq, hqv⟩ := UScalar.div_spec num (y := den) hden_ne
      rw [hq, bind_ok] at h5
      rw [congestion.LARGEST_WINDOW_eq, bind_ok] at h5
      have hincEq : UScalar.cast .U64 q = estInc cb cwnd mss acked := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.cast_val_eq, hqv, hnum_val, hden_val, estInc_val]
        simp
      rw [hincEq] at h5
      obtain ⟨w_est', hcap, h6⟩ := Library.bind_ok_inv h5
      obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec (UScalar.rem_spec num (y := den) hden_ne)
      rw [hrem, bind_ok] at h6
      have hremEq : UScalar.cast .U64 rem = estRem cb cwnd mss acked := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.cast_val_eq, hremv, hnum_val, hden_val, estRem_val]
        simp
      rw [hremEq] at h6
      cases Library.ok_inj h6
      exact .updated hcz hfits hcap
  · intro run
    cases run with
    | zeroCwnd isZero =>
      simp only [isZero, ↓reduceIte]
    | updated pos fits capped =>
      simp only [pos, ↓reduceIte]
      have halpha : ∃ alpha : U128,
          (if cb.w_est < cb.cwnd_prior then ok 9#u128 else ok 17#u128) = ok alpha ∧
          alpha.val = estAlphaNum cb := by
        unfold estAlphaNum
        by_cases hlt : cb.w_est.val < cb.cwnd_prior.val
        · have hlt' : cb.w_est < cb.cwnd_prior := hlt
          exact ⟨9#u128, by simp [hlt'], by simp [hlt]⟩
        · have hlt' : ¬ (cb.w_est < cb.cwnd_prior) := hlt
          exact ⟨17#u128, by simp [hlt'], by simp [hlt]⟩
      obtain ⟨alpha, halpha_eq, halpha_val⟩ := halpha
      rw [halpha_eq, bind_ok]
      simp only [lift, bind_ok]
      have hden_le : (17#u128 : U128).val * (UScalar.cast .U128 cwnd).val ≤ UScalar.max .U128 := by
        rw [Library.cast_u64_u128_val, Library.u128_max_eq]
        have := cwnd.hBounds
        simp [U128.max, U128.numBits] at *
        omega
      obtain ⟨den, hden, hdenv⟩ := Library.ok_of_spec
        (UScalar.mul_spec (x := 17#u128) (y := UScalar.cast .U128 cwnd) hden_le)
      rw [hden, bind_ok]
      have hden_val : den.val = estDen cwnd := by rw [hdenv, Library.cast_u64_u128_val]; rfl
      have hi3_le : alpha.val * (UScalar.cast .U128 acked).val ≤ UScalar.max .U128 := by
        rw [halpha_val, Library.cast_u64_u128_val, Library.u128_max_eq]
        have ha : estAlphaNum cb ≤ 17 := by unfold estAlphaNum; split_ifs <;> omega
        have := acked.hBounds
        simp [U128.max, U128.numBits] at *
        have : estAlphaNum cb * acked.val ≤ 17 * acked.val := Nat.mul_le_mul_right _ ha
        omega
      obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
        (UScalar.mul_spec (x := alpha) (y := UScalar.cast .U128 acked) hi3_le)
      rw [hi3, bind_ok]
      have hi3_val : i3.val = estAlphaNum cb * acked.val := by
        rw [hi3v, halpha_val, Library.cast_u64_u128_val]
      have hi5_le : i3.val * (UScalar.cast .U128 mss).val ≤ UScalar.max .U128 := by
        rw [hi3_val, Library.cast_u64_u128_val, Library.u128_max_eq]
        unfold estNum at fits
        omega
      obtain ⟨i5, hi5, hi5v⟩ := Library.ok_of_spec
        (UScalar.mul_spec (x := i3) (y := UScalar.cast .U128 mss) hi5_le)
      rw [hi5, bind_ok]
      have hi5_val : i5.val = estAlphaNum cb * acked.val * mss.val := by
        rw [hi5v, hi3_val, Library.cast_u64_u128_val]
      have hnum_le : (UScalar.cast .U128 cb.est_rem).val + i5.val ≤ UScalar.max .U128 := by
        rw [Library.cast_u64_u128_val, hi5_val, Library.u128_max_eq]; exact fits
      obtain ⟨num, hnum, hnumv⟩ := Library.add_ok (UScalar.cast .U128 cb.est_rem) i5 hnum_le
      rw [hnum, bind_ok]
      have hnum_val : num.val = estNum cb mss acked := by
        rw [hnumv, Library.cast_u64_u128_val, hi5_val]; rfl
      have hden_ne : den.val ≠ 0 := by
        rw [hden_val]
        unfold estDen
        intro hz
        apply pos
        exact UScalar.eq_of_val_eq (show cwnd.val = 0 by omega)
      obtain ⟨q, hq, hqv⟩ := UScalar.div_spec num (y := den) hden_ne
      rw [hq, bind_ok]
      rw [congestion.LARGEST_WINDOW_eq, bind_ok]
      have hincEq : UScalar.cast .U64 q = estInc cb cwnd mss acked := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.cast_val_eq, hqv, hnum_val, hden_val, estInc_val]
        simp
      rw [hincEq, capped, bind_ok]
      obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec (UScalar.rem_spec num (y := den) hden_ne)
      rw [hrem, bind_ok]
      have hremEq : UScalar.cast .U64 rem = estRem cb cwnd mss acked := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.cast_val_eq, hremv, hnum_val, hden_val, estRem_val]
        simp
      rw [hremEq]

end TcpEffect.Congestion

import FictionetLayerTcp
import Library

/-! # `congestion::cubic_ssthresh`, the one place proofs read it

`cubic_ssthresh` computes RFC 9438 section 4.6 Figure 5:
`max(floor(flight * 7 / 10), 2 * mss)`.

`cubic_ssthresh_effect` states a run from `seq.max64`. It is the only proof
that unfolds `congestion.cubic_ssthresh`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- `floor(flight * 7 / 10)` as a `U64`. -/
def scaledBeta (flight : U64) : U64 :=
  UScalar.ofNatCore (flight.val * 7 / 10) (by
    have := flight.hBounds
    simp at *
    omega)

/-- Numeric value of `scaledBeta`. -/
theorem scaledBeta_val (flight : U64) : (scaledBeta flight).val = flight.val * 7 / 10 := rfl

/-- The effect lemma of `congestion::cubic_ssthresh`, the only proof that unfolds it. -/
theorem cubic_ssthresh_effect (flight mss r : U64) :
    congestion.cubic_ssthresh flight mss = ok r ↔
      ∃ twoMss : U64, twoMss.val = 2 * mss.val ∧
        seq.max64 (scaledBeta flight) twoMss = ok r := by
  unfold congestion.cubic_ssthresh
  simp only [lift, bind_ok]
  have hcast : (UScalar.cast .U128 flight).val = flight.val := by
    rw [UScalar.cast_val_eq]
    have := flight.hBounds
    simp at *
    omega
  have hmax128 : UScalar.max .U128 = 2 ^ 128 - 1 := by
    rw [UScalar.max_def]
    simp [UScalarTy.numBits]
  have hprod_le : (UScalar.cast .U128 flight).val * (7#u128 : U128).val ≤ UScalar.max .U128 := by
    rw [hcast, hmax128]
    have := flight.hBounds
    simp at *
    omega
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
    (UScalar.mul_spec (x := UScalar.cast .U128 flight) (y := 7#u128) hprod_le)
  rw [hi1, bind_ok]
  obtain ⟨i2, hi2, hi2v⟩ := UScalar.div_spec i1 (y := 10#u128) (by decide)
  rw [hi2, bind_ok]
  have hsc : UScalar.cast .U64 i2 = scaledBeta flight := by
    apply UScalar.eq_of_val_eq
    have hi2_val : i2.val = flight.val * 7 / 10 := by rw [hi2v, hi1v, hcast]; rfl
    rw [UScalar.cast_val_eq, hi2_val, scaledBeta_val]
    have := flight.hBounds
    simp at *
    omega
  rw [hsc]
  constructor
  · intro h
    obtain ⟨twoMss, hmul, hmax⟩ := Library.bind_ok_inv h
    exact ⟨twoMss, (Library.mul_iff 2#u64 mss twoMss).mp hmul, hmax⟩
  · rintro ⟨twoMss, htwo, hmax⟩
    rw [(Library.mul_iff 2#u64 mss twoMss).mpr htwo, bind_ok]
    exact hmax

end TcpEffect.Congestion

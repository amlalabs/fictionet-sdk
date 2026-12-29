import FictionetLayerTcp
import TcpLayer.Lemmas.Cubic.ShareRun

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
  rw [CubicShare.run_then (num := 7#u64) (den := 10#u64) _ (by decide) (by decide) (by scalar_tac) (scaledBeta_val flight)]
  constructor
  · intro h
    obtain ⟨twoMss, hmul, hmax⟩ := Library.bind_ok_inv h
    exact ⟨twoMss, (Library.mul_iff 2#u64 mss twoMss).mp hmul, hmax⟩
  · rintro ⟨twoMss, htwo, hmax⟩
    rw [(Library.mul_iff 2#u64 mss twoMss).mpr htwo, bind_ok]
    exact hmax

end TcpEffect.Congestion

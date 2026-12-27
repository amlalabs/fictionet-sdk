import FictionetLayerTcp
import Library

/-! # `congestion::loss_threshold`, the one place proofs read it

`loss_threshold` computes RFC 5681 section 3.1 equation (4):
`max(flight / 2, 2 * mss)`.

`loss_threshold_effect` states a run from `seq.max64`. It is the only proof
that unfolds `congestion.loss_threshold`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- Half of a `U64` value, rounded down. -/
def halfFlight (flight : U64) : U64 :=
  UScalar.ofNatCore (flight.val / 2) (by
    have := flight.hBounds
    simp at *
    omega)

/-- Numeric value of `halfFlight`. -/
theorem halfFlight_val (flight : U64) : (halfFlight flight).val = flight.val / 2 := rfl

/-- The effect lemma of `congestion::loss_threshold`, the only proof that unfolds it. -/
theorem loss_threshold_effect (flight mss r : U64) :
    congestion.loss_threshold flight mss = ok r ↔
      ∃ twoMss : U64, twoMss.val = 2 * mss.val ∧ seq.max64 (halfFlight flight) twoMss = ok r := by
  unfold congestion.loss_threshold
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec flight (y := 2#u64) (by decide)
  have hqEq : q = halfFlight flight := UScalar.eq_of_val_eq (by simpa [halfFlight_val] using hqv)
  rw [hq, bind_ok, hqEq]
  constructor
  · intro h
    obtain ⟨twoMss, hmul, hmax⟩ := Library.bind_ok_inv h
    exact ⟨twoMss, (Library.mul_iff 2#u64 mss twoMss).mp hmul, hmax⟩
  · rintro ⟨twoMss, htwo, hmax⟩
    rw [(Library.mul_iff 2#u64 mss twoMss).mpr htwo, bind_ok]
    exact hmax

end TcpEffect.Congestion

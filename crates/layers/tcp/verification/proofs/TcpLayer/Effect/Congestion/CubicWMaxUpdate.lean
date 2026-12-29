import FictionetLayerTcp
import TcpLayer.Lemmas.Cubic.ShareRun

/-! # `congestion::cubic_w_max_update`, the one place proofs read it

`cubic_w_max_update` implements RFC 9438 section 4.7 fast convergence: when
`fast_convergence` is enabled and `cwnd < w_max`, it returns
`floor(cwnd * 17 / 20)`; otherwise it returns `cwnd`.

`cubic_w_max_update_eq` states it as `wMaxUpdated`. It is the only proof that
unfolds `congestion.cubic_w_max_update`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- The updated `W_max` produced by `cubic_w_max_update`. -/
def wMaxUpdated (cwnd w_max : U64) (fast_convergence : Bool) : U64 :=
  if fast_convergence && cwnd < w_max then
    UScalar.ofNatCore (cwnd.val * 17 / 20) (by
      have := cwnd.hBounds
      simp at *
      omega)
  else
    cwnd

/-- Numeric value of `wMaxUpdated`. -/
theorem wMaxUpdated_val (cwnd w_max : U64) (fast_convergence : Bool) :
    (wMaxUpdated cwnd w_max fast_convergence).val =
      if fast_convergence = true ∧ cwnd.val < w_max.val then
        cwnd.val * 17 / 20
      else
        cwnd.val := by
  unfold wMaxUpdated
  by_cases hf : fast_convergence = true
  · by_cases hlt : cwnd.val < w_max.val
    · have hlt' : cwnd < w_max := hlt
      simp [hf, hlt, hlt']
    · have hlt' : ¬ (cwnd < w_max) := hlt
      simp [hf, hlt, hlt']
  · simp [hf]

/-- The effect lemma of `congestion::cubic_w_max_update`, the only proof that unfolds it. -/
theorem cubic_w_max_update_eq (cwnd w_max : U64) (fast_convergence : Bool) :
    congestion.cubic_w_max_update cwnd w_max fast_convergence =
      ok (wMaxUpdated cwnd w_max fast_convergence) := by
  unfold congestion.cubic_w_max_update wMaxUpdated
  cases hcond : (fast_convergence && decide (cwnd < w_max)) with
  | true =>
    simp only [↓reduceIte]
    exact CubicShare.run (by decide) (by decide) (by scalar_tac) rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]

end TcpEffect.Congestion

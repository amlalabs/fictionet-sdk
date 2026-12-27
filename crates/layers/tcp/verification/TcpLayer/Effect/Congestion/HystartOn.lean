import FictionetLayerTcp
import TcpLayer.Effect.Congestion.Constants

/-! # `congestion::hystart_on`, the one place proofs read it

HyStart++ runs while ssthresh keeps its initial value, `LARGEST_WINDOW`, and
cwnd is below it (`hyStartOn`). `hystart_on_eq` is the only proof that
unfolds `congestion.hystart_on`; `hyStartOn_true` is the condition as
numbers.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- HyStart++ runs: outside recovery, ssthresh at `LARGEST_WINDOW`, and cwnd below it. -/
def hyStartOn (c : congestion.Congestion) : Bool :=
  (match c.recovery with | .None => true | _ => false) &&
    (c.ssthresh = 1073725440#u64) && (c.cwnd < c.ssthresh)

/-- The effect lemma of `congestion::hystart_on`. -/
theorem hystart_on_eq (c : congestion.Congestion) : congestion.hystart_on c = ok (hyStartOn c) := by
  unfold congestion.hystart_on hyStartOn
  cases c.recovery <;> simp [congestion.LARGEST_WINDOW_eq, bind_ok]

/-- `hyStartOn` as numbers. -/
theorem hyStartOn_true (c : congestion.Congestion) :
    hyStartOn c = true ↔
      c.recovery = .None ∧ c.ssthresh.val = 1073725440 ∧ c.cwnd.val < c.ssthresh.val := by
  unfold hyStartOn
  cases hr : c.recovery
  · simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1]; rfl, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨UScalar.eq_of_val_eq (by rw [h1]; rfl), h2⟩
  · simp
  · simp

/-- HyStart++ is off during fast recovery. -/
theorem hyStartOn_of_fast {c : congestion.Congestion} (hf : c.recovery = .Fast) :
    hyStartOn c = false := by
  unfold hyStartOn
  simp [hf]

end TcpEffect.Congestion

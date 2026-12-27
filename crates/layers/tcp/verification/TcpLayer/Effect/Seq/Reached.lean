import FictionetLayerTcp
import TcpLayer.Effect.Seq.Constants

/-! # `seq::reached`, the one place proofs read it

A deadline `a` is reached at `now` when it is set (below `FAR`) and not
after `now`.

`seq_reached_eq` states the answer, and is the only proof that unfolds
`seq.reached`. The other lemmas here are read from it: `reached_ok` (it
always answers), `reached_iff` (what an answer means), `reached_true` and
`reached_false` (an answer from the comparison), `reached_far` (an unset
deadline is never reached), and the answer in the other forms readers
state it in: `reached_eq_ne_far` (`FAR` as `U64.max`), `reached_eq_le_lt`
(as the body writes it) and `reached_eq_set_first` (the two tests
swapped). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTier1

theorem seq_reached_eq (a now : U64) :
    seq.reached a now = ok (decide (a.val ≤ now.val ∧ a.val < seq.FAR.val)) := by
  unfold seq.reached
  by_cases h1 : a.val ≤ now.val <;> by_cases h2 : a.val < seq.FAR.val <;>
    simp [h1, h2, UScalar.le_equiv, UScalar.lt_equiv]

/-- `seq.reached` always answers. -/
theorem reached_ok (a now : U64) : ∃ b, seq.reached a now = ok b :=
  ⟨_, seq_reached_eq a now⟩

/-- What an answer of `seq.reached` means. -/
theorem reached_iff (a now : U64) (b : Bool) (h : seq.reached a now = ok b) :
    b = true ↔ a.val ≤ now.val ∧ a.val < seq.FAR.val := by
  rw [seq_reached_eq] at h
  simp only [Result.ok.injEq] at h
  subst h
  exact decide_eq_true_iff

/-- A deadline set and not after `now` is reached. -/
theorem reached_true {a now : U64} (le : a.val ≤ now.val) (set : a.val < seq.FAR.val) :
    seq.reached a now = ok true := by
  rw [seq_reached_eq, decide_eq_true ⟨le, set⟩]

/-- A deadline unset, or after `now`, is not reached. -/
theorem reached_false {a now : U64} (h : ¬ (a.val ≤ now.val ∧ a.val < seq.FAR.val)) :
    seq.reached a now = ok false := by
  rw [seq_reached_eq, decide_eq_false h]

/-- An unset deadline (`FAR`) is never reached. -/
theorem reached_far (now : U64) : seq.reached seq.FAR now = ok false :=
  reached_false fun h => Nat.lt_irrefl _ h.2

/-- The answer with `FAR` read as `U64.max`: set (not `FAR`) and not after `now`. -/
theorem reached_eq_ne_far (a now : U64) :
    seq.reached a now = ok ((a != seq.FAR) && (a <= now)) := by
  rw [seq_reached_eq]
  congr 1
  have hle : a.val ≤ seq.FAR.val := by rw [seq.FAR_val_max]; scalar_tac
  by_cases h1 : a = seq.FAR
  · subst h1; simp
  · have hlt : a.val < seq.FAR.val := by
      have hne : a.val ≠ seq.FAR.val := fun hv => h1 (UScalar.eq_of_val_eq hv)
      omega
    simp [h1, hlt, UScalar.le_equiv]

/-- The answer as the body writes it, with the `U64` comparisons. -/
theorem reached_eq_le_lt (a now : U64) :
    seq.reached a now = ok ((a <= now) && (a < seq.FAR)) := by
  rw [seq_reached_eq]
  congr 1

/-- The answer with the two tests in the other order: set, then not after `now`. -/
theorem reached_eq_set_first (a now : U64) :
    seq.reached a now = ok (decide (a.val < seq.FAR.val ∧ a.val ≤ now.val)) := by
  rw [seq_reached_eq]
  simp only [and_comm]

end TcpLayerTier1

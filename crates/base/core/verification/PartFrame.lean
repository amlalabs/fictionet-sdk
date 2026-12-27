module

public meta import Lean

@[expose] public section

/-! # The parts an invariant field reads, and the frame tactics' helpers

A frame lemma (docs/writing-proofs.md, section 6) lists, for each field of an
invariant, the parts of the native record (`reads`) and of the RFC state
(`specReads`) its statement reads. A step names the parts it changes.
`touched` says whether a field reads one of them; a field that is not
touched keeps every part it reads (`untouched_parts`, `untouched_spec`).
`touches` is the same for a field that reads parts of one record only.

`exactEach` and `rewriteEach` build the tactics that close a frame's kept
parts with the step's equations (each package's `frame_same`). Every
package reads these; none restates them. -/

namespace PartFrame

/-- Whether a field reading `reads` reads a part in `changed`. -/
def touches {α : Type} [DecidableEq α] (reads changed : List α) : Bool :=
  reads.any (fun p => decide (p ∈ changed))

theorem untouched {α : Type} [DecidableEq α] {reads changed : List α}
    (h : touches reads changed = false) : ∀ p ∈ reads, p ∉ changed := by
  intro p hp hc
  simp only [touches, List.any_eq_false, decide_eq_true_eq] at h
  exact h p hp hc

theorem touches_nil {α : Type} [DecidableEq α] (reads : List α) : touches reads [] = false := by
  simp [touches]

/-- Whether a field reading `reads` and `specReads` reads a part in
`changed` or `specChanged`. -/
def touched {α β : Type} [DecidableEq α] [DecidableEq β] (reads : List α) (specReads : List β)
    (changed : List α) (specChanged : List β) : Bool :=
  touches reads changed || touches specReads specChanged

theorem untouched_parts {α β : Type} [DecidableEq α] [DecidableEq β] {reads : List α}
    {specReads : List β} {changed : List α} {specChanged : List β}
    (h : touched reads specReads changed specChanged = false) : ∀ p ∈ reads, p ∉ changed :=
  untouched (Bool.or_eq_false_iff.mp h).1

theorem untouched_spec {α β : Type} [DecidableEq α] [DecidableEq β] {reads : List α}
    {specReads : List β} {changed : List α} {specChanged : List β}
    (h : touched reads specReads changed specChanged = false) : ∀ p ∈ specReads, p ∉ specChanged :=
  untouched (Bool.or_eq_false_iff.mp h).2

open Lean in
/-- `first | exact e₁ | exact e₁.symm | …`: one of the step's equations closes the goal. -/
meta def exactEach (eqs : Array Term) : MacroM (TSyntax `tactic) := do
  let mut tac ← `(tactic| fail "no equation closes this part")
  for e in eqs.reverse do
    tac ← `(tactic| first | exact $e | exact Eq.symm $e | $tac:tactic)
  return tac

open Lean in
/-- `(try rw [e₁]); …; (try rw [eₙ])`, or with each equation reversed when `rev`. -/
meta def rewriteEach (eqs : Array Term) (rev : Bool := false) : MacroM (TSyntax `tactic) := do
  let mut tac ← `(tactic| skip)
  for e in eqs do
    if rev then
      tac ← `(tactic| ($tac; try rw [← $e:term]))
    else
      tac ← `(tactic| ($tac; try rw [$e:term]))
  return tac

end PartFrame

end

import LinkLayer.Record.Link
import LinkLayer.Record.Spec

/-! # Whether an invariant field reads a changed part

An invariant field lists the native `Part`s and the RFC-state `SpecPart`s
its statement reads. `touched` says whether a step changed any of them; an
untouched field keeps every part it reads. -/

set_option autoImplicit false

namespace LinkRecord

/-- Whether a field reading `reads` and `specReads` reads a part in
`changed` or `specChanged`. -/
def touched (reads : List Part) (specReads : List SpecPart)
    (changed : List Part) (specChanged : List SpecPart) : Bool :=
  reads.any (fun p => decide (p ∈ changed)) || specReads.any (fun p => decide (p ∈ specChanged))

theorem untouched_parts {reads : List Part} {specReads : List SpecPart}
    {changed : List Part} {specChanged : List SpecPart}
    (h : touched reads specReads changed specChanged = false) : ∀ p ∈ reads, p ∉ changed := by
  intro p hp hc
  simp only [touched, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at h
  exact h.1 p hp hc

theorem untouched_spec {reads : List Part} {specReads : List SpecPart}
    {changed : List Part} {specChanged : List SpecPart}
    (h : touched reads specReads changed specChanged = false) :
    ∀ p ∈ specReads, p ∉ specChanged := by
  intro p hp hc
  simp only [touched, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at h
  exact h.2 p hp hc

end LinkRecord

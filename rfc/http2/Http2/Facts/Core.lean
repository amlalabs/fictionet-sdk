import HpackProtoSpec
import Http2.Spec.Core

section

namespace Http2
open Violation
theorem padHeaderViolations_sub (t : FrameType) (s : Nat) (padded : Bool) (fixed : Nat)
    (p : Bytes) (v : Violation) (hv : v ∈ padHeaderViolations t s padded fixed p.length) :
    v ∈ padViolations t s padded fixed p := by
  unfold padHeaderViolations at hv
  unfold padViolations
  cases padded <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢
  · split at hv
    · simp only [*, ↓reduceIte]
    · cases hv
  · split at hv
    · simp only [*, ↓reduceIte]
    · cases hv

/-- A violation the header shows is a violation of the frame, for every
payload of the length the header declares. -/
theorem headerViolations_sub (m : Nat) (h : FrameHeader) (p : Bytes) (v : Violation)
    (hl : p.length = h.length) (hv : v ∈ headerViolations m h) :
    v ∈ frameViolations m h p := by
  unfold headerViolations at hv
  unfold frameViolations structuralViolations
  rw [← hl] at hv
  simp only [List.mem_append] at hv ⊢
  rcases hv with hv | hv
  · exact Or.inl (by rw [← hl]; exact hv)
  · refine Or.inr ?_
    generalize FrameType.ofNat h.type = t at hv ⊢
    cases t <;> first
      | exact padHeaderViolations_sub _ _ _ _ _ _ hv
      | exact hv

end Http2

end

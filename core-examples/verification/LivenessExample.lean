module
public import Example
public import LivenessRefines
@[expose] public section

/-! `Refines.course` on the translated stack of three layers in
`Example.lean`. Any infinite sequence of calls of the stack, from its
constructor, is a course of the stack's spec at the same moments, and at
every moment each byte the middle layer holds, and the byte the top layer
holds going up, is even. The calls exist: the sequence with no call is one. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines.Example

/-- The stack's constructor, as a constructor that may refuse. It does not. -/
def threeNew (_ : Unit) : Result (Option Three) := do
  let s ← fictionet_core_examples.stack.three
  ok (some s)

/-- The constructor returns a stack, so calls from it exist. -/
theorem three_calls : Nonempty (three.Calls threeNew ()) := by
  obtain ⟨s, e, -⟩ := three_spec
  exact ⟨Layer.Calls.idle three (s := s) (by simp [threeNew, e])⟩

/-- Every infinite sequence of calls of the stack of three is a course of
its spec, moment for moment, and at every moment the bytes the middle layer
holds, and the byte the top layer holds going up, are even. -/
theorem three_course_evens (calls : three.Calls threeNew ()) :
    ∃ c : threeSpec.Course, (∀ n, stackR (stackR evensR slotR) clearR (calls.state n) (c.state n)) ∧
      c.Matches calls ∧ ∀ n,
        (∀ x, (calls.state n).lower.machine.upper.machine.up = some x → even x) ∧
        (∀ x, (calls.state n).lower.machine.upper.machine.down = some x → even x) ∧
        (∀ x, (calls.state n).upper.machine.up = some x → even x) := by
  obtain ⟨c, rel, mt⟩ :=
    Refines.course (Sps := fun _ => threeSpec) three_refines three_laws three_starts calls
  refine ⟨c, rel, mt, fun n => ?_⟩
  obtain ⟨⟨-, mid⟩, top⟩ := rel n
  obtain ⟨midUp, midDown, topUp⟩ := three_holds_evens (c.inv three_laws n)
  exact ⟨fun x hx => midUp x (mid.1 ▸ hx), fun x hx => midDown x (mid.2 ▸ hx),
    fun x hx => topUp x (top.1 ▸ hx)⟩

#print axioms three_course_evens

end Machines.Example

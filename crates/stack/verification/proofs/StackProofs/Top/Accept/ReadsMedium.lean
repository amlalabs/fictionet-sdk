import StackProofs.Acceptance.Reads
import StackProofs.Top.Glue.PollNetTraceReached

/-! # The medium a program reads is the device's -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

theorem mediumReadTrue (o : Offsets) {p : PublicProfile} {s : Settings} {r : Records} {g : Program}
    {before after : p.State} {m : PublicModel p} (reached : PublicReached p before m) (medium : s.medium = m.base.medium)
    (call : PublicCall p before after) {step : Step} (shown : StepOf call step) {read : fictionet_layer_link.Medium}
    (said : step.call = .reads (.medium read)) : ReadsTrue o s r g step (.medium read) := by
  rw [shown.said] at said
  cases call <;> simp only [shownBy, ProgramCall.reads.injEq, reduceCtorEq] at said
  case readMedium ran =>
    cases said
    change _ = s.medium
    rw [medium, ← reached.lower.medium]
    exact (Library.ok_inj ran).symm

#print axioms mediumReadTrue

end StackAcceptJoin

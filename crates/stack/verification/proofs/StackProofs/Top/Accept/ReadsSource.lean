import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.UdpSourceChosen
import StackProofs.Top.Glue.PollNetTraceReplay

/-! # The source read

`ReadsTrue` asks of `source_for remote` that an address it answers is one of the interface's that the host has, in
the family of `remote`, and for IPv4 one on the network of `remote` when there is one, and that it answers none only
where the interface has no address in that family, or for IPv6 none that the host has (`SourceFor`).
`sourceReadTrue` says so for the running stack, for the step a call of `source_for` shows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

theorem sourceReadTrue (o : Offsets) {s : Settings} {r : Records} {before after : p.State} {m : PublicModel p}
    (call : PublicCall p before after) (reached : PublicReached p after m) (valid : AddressesHeld after.ifaceState.cx)
    (holds : HoldsSettings s m) (log : r.ipLog = m.ipLog) {step : Step} (shown : StepOf call step) (g : Program)
    {remote : addresses.Address} {answer : Option addresses.Address}
    (said : step.call = .reads (.source remote answer)) : ReadsTrue o s r g step (.source remote answer) := by
  rw [shown.said] at said
  cases call <;> simp only [shownBy, ProgramCall.reads.injEq, Reading.source.injEq, reduceCtorEq] at said
  case sourceFor asked given ran =>
    obtain ⟨rfl, rfl⟩ := said
    have same : step.addressing = before.ifaceState.cx.addressing :=
      (Library.ok_inj ((public_context_reads before.ifaceState).addressing.symm.trans shown.addressing)).symm
    change SourceFor s r step.addressing asked given
    rw [same]
    have picked := source_for_iff.mp ran
    cases given with
    | some _ => exact sourceFor_of_picked reached valid holds log picked
    | none => exact noSource_of_none reached valid holds log picked

#print axioms sourceReadTrue

end StackAcceptJoin

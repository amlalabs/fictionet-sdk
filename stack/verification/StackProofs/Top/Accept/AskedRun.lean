import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Accept.RunSteps
import StackProofs.Top.Glue.PollAsksBoundCall
import StackProofs.Top.Glue.PollNetTraceSteps

/-! # `CallShows.asked` (row 29 of the whole-stack statement) at every call of every trace

A frame the device refused is no longer than the link carries. Here it is said of the running stack,
on bare IP and on Ethernet: for a network the public constructor made, at every call of every trace
of public calls, for every step of the native run of that call (`RunStepOf`). The device is any. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- `CallShows.asked` at every call of the trace. -/
def AskedAlong (s : Settings) : {before after : p.State} → PublicTrace p before after → Prop
  | _, _, .nil _ => True
  | _, _, @PublicTrace.cons _ _ _ _ call rest =>
    (∀ step, RunStepOf call step → ∀ len ∈ step.refused, len ≤ max (linkHeader s.medium + s.mtu.val) 60) ∧ AskedAlong s rest

/-- One call, from a reached state. -/
theorem asked {before after : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {call : PublicCall p before after} {step : Step} (shown : RunStepOf call step) :
    ∀ len ∈ step.refused, len ≤ max (linkHeader m.base.medium + m.base.mtu.val) 60 := by
  obtain ⟨_, _, order, native, _, _, refused⟩ := shown.run
  intro len here
  rw [refused] at here
  obtain ⟨call, made, is_⟩ := List.mem_filterMap.mp here
  cases call with
  | noRoom now len =>
    cases is_
    have most := (order.asked reached).noRoom native made
    refine most.trans ?_
    unfold PublicBase.frameMost
    cases m.base.medium with
    | Ip => simp only [linkHeader]; omega
    | Ethernet => simp only [linkHeader, _root_.Link.Calls.linkMaxFrameFor]; omega
  | _ => cases is_

theorem asked_from (s : Settings) {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p}, PublicReached p before m → s.medium = m.base.medium → s.mtu = m.base.mtu → AskedAlong s calls := by
  induction calls with
  | nil state => intro m _ _ _; trivial
  | cons call rest ih =>
    intro m reached medium mtu
    obtain ⟨next, _, valid, there⟩ := public_call_steps call reached
    have base := valid.follows.base
    exact ⟨fun _ shown => by rw [medium, mtu]; exact asked reached shown,
      ih there (by rw [base]; exact medium) (by rw [base]; exact mtu)⟩

/-- **Row 29 for the running stack.** A network the public constructor made, any trace of public
calls from it: no call asks for a frame longer than the link carries, at the start's settings. -/
theorem asked_run {initial final : p.State} (start : PublicNetStart p initial) {m : PublicModel p}
    (reached : PublicReached p initial m) (tcpPlaces udpPlaces : Nat) (calls : PublicTrace p initial final) :
    AskedAlong (startSettings start m tcpPlaces udpPlaces) calls :=
  asked_from _ calls reached rfl rfl

#print axioms asked_run

end StackAcceptJoin

import StackProofs.Top.Accept.ListenerWalkAccept
import StackProofs.Top.Accept.ListenerWalkEnds
import StackProofs.Top.Accept.ListenerWalkOptions

/-! # The walk through the sockets of a listener, for each call on one -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {i i' : p.Iface} {before after : p.Sockets} {g : Program} {r : Records}
  {step : Step} {D : Type} {driver : device.Device D} {device left : D}

/-- **The walk**: what a call on a listener told the program. -/
theorem Stands.listener_walk (stands : Stands codeOffsets s n i before g r) {last : (p.on driver).State}
    (call : PublicCall (p.on driver) ⟨i, device, before⟩ last) (on : call.onListener = true)
    (shown : StepOf call step) : ∃ told more, ListenerTold s n i g r step before last.sockets told more := by
  cases call with
  | openListener _ _ _ _ _ _ ran => exact stands.open_listener_walk ran shown
  | closeListener _ minted _ _ ran => exact stands.close_listener_walk minted ran shown
  | abortListener _ minted _ _ ran => exact stands.abort_listener_walk minted ran shown
  | accept _ minted _ _ _ ran => exact stands.accept_walk minted ran shown
  | setListenerOptions _ minted _ _ _ _ ran => exact stands.listener_options_walk minted ran shown
  | _ => cases on

/-- A call on a listener leaves the interface as it was, and the device. -/
private theorem listener_leaves {before after : p.State} {call : PublicCall p before after} (on : call.onListener = true) :
    after.ifaceState = before.ifaceState ∧ onListener (shownBy call) = true ∧ ∀ {clock read refused wrote},
      OnTheDevice call clock read refused wrote → read = [] ∧ refused = [] ∧ wrote = [] := by
  cases call <;> first | exact ⟨rfl, rfl, id⟩ | cases on

/-- **A call on a listener from a state that stands**, with its step and what it told the program. -/
theorem Stands.listener_ran (stands : Stands codeOffsets s n i before g r)
    (call : PublicCall (p.on driver) ⟨i, device, before⟩ ⟨i', left, after⟩) (on : call.onListener = true) :
    i' = i ∧ ∃ step told more, RunStepOf call step ∧ AtInterface i step ∧ onListener step.call = true ∧
      (step.read = [] ∧ step.refused = [] ∧ step.wrote = []) ∧ (∀ no ∈ step.messagesRefused, no = []) ∧
      ListenerTold s n i g r step before after told more := by
  obtain ⟨_, _, stood⟩ := id stands
  obtain ⟨⟨step, ran⟩, -⟩ := run_step call (stood.on driver device).with_.reached
  obtain ⟨same, one, quiet⟩ := listener_leaves on
  cases same
  have shown := ran.shown
  obtain ⟨told, more, walk⟩ := stands.listener_walk call on shown
  exact ⟨rfl, step, told, more, ran, ⟨shown.atInterface.now, shown.atInterface.addressing⟩, shown.said ▸ one,
    quiet shown.device.choose_spec.2.2,
    fun _ is => List.append_right_eq_self.mp (by have gains := shown.messagesRefused; rw [is] at gains; exact gains.2.symm), walk⟩

end StackAccept

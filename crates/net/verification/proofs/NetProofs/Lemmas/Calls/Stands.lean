import NetProofs.Acceptance.OpenCalls
import StackProofs.Acceptance.WrongRuns
import StackProofs.Top.Accept.Final

/-! # What the whole-stack proof keeps holds of every network a program reached, and after each call -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAccept NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n next : NetOf p}

/-- What the whole-stack proof keeps between two calls, for some settings and records. -/
def Standing (n : NetOf p) : Prop :=
  ∃ settings ticks g r, Stands codeOffsets settings ticks n.iface.core n.sockets g r

theorem Reached.standing (reached : Reached n) : Standing n := by
  obtain ⟨_, _, ⟨start⟩, ⟨calls⟩⟩ := reached
  obtain ⟨s, run⟩ := made_as_run start
  obtain ⟨m, made, first⟩ := public_net_constructed_reached start
  obtain ⟨_, g, r, -, -, stands⟩ := CallReplays.through (callReplays s m.linkLog.length) (Done := fun _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ => trivial) (onOneDevice calls) (done := []) trivial (stands_start start run made first)
  exact ⟨s, _, g, r, stands⟩

theorem Standing.step {dev : p.D} (standing : Standing n) (call : PublicCall p (stateOf n dev) (stateOf next dev)) :
    Standing next := by
  obtain ⟨s, ticks, _, _, stands⟩ := standing
  obtain ⟨_, _, _, _, -, -, -, -, -, stands⟩ := callReplays s ticks (driver := p.driver) call stands
  exact ⟨s, ticks, _, _, stands⟩

#print axioms Reached.standing
#print axioms Standing.step

end NetAccept

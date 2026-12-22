import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollUdpCopiesNothing

/-! # Calls on a socket, with what they show of the settings

`PublicCall.SocketSteps` is `PublicCall.Steps` with three facts about the list the call shows:
it holds no step of Link, no step of IP, and no step of UDP that copies the stack's
configuration. Laws of calls on sockets are proved in this form; `PublicCall.SocketSteps.steps`
gives the plain law. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {model : PublicModel p}

open PublicObservation in
/-- The law of one call at one reached state, for a call that shows no step of Link, none of
IP, and of UDP none that copies the configuration. -/
def PublicCall.SocketSteps (call : PublicCall p before after) (start : PublicModel p) : Prop :=
  ∃ next seen, call.Valid p start next seen ∧ linkSteps seen = [] ∧ ipSteps seen = [] ∧
    UdpCopiesNothing (udpSteps seen) ∧ PublicReached p after next

/-- It is a law of the call. -/
theorem PublicCall.SocketSteps.steps {call : PublicCall p before after} (steps : call.SocketSteps model) :
    call.Steps model := by
  obtain ⟨next, seen, valid, _, _, _, there⟩ := steps
  exact ⟨next, seen, valid, there⟩

/-- A call that shows nothing. -/
theorem PublicCall.SocketSteps.quiet {call : PublicCall p before after} (device : call.DeviceCalls [])
    (reached : PublicReached p after model) (ip : call.IpSteps [] := by exact rfl) : call.SocketSteps model :=
  ⟨model, [], .quiet call device ip, rfl, rfl, .nil, reached⟩

#print axioms PublicCall.SocketSteps.steps
#print axioms PublicCall.SocketSteps.quiet

end StackGlue.Poll

import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `directedBroadcast` moves a reached state to a reached state. -/
theorem PublicCall.directedBroadcast_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {remote : U32} {answer : Bool}
      (ran : iface.context.Context.directed_broadcast before.ifaceState.cx remote = ok answer) :
    (PublicCall.directedBroadcast (p := p) (before := before) remote answer ran : PublicCall p before
      before).StepsSaw model := .quiet rfl reached

#print axioms PublicCall.directedBroadcast_steps

end StackGlue.Poll

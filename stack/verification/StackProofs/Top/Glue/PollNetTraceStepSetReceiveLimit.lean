import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `setReceiveLimit` moves a reached state to a reached state. -/
theorem PublicCall.setReceiveLimit_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {limit : Usize} {next : Stack p.R p.MB}
      (ran : Stack.set_receive_limit before.ifaceState.stack limit = ok next) :
    (PublicCall.setReceiveLimit (p := p) (before := before) limit next ran : PublicCall p before
    (before.withStack next)).StepsSaw model :=
  .receiveLimit (reached.receiveLimit ran)

#print axioms PublicCall.setReceiveLimit_steps

end StackGlue.Poll

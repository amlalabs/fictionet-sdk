import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `readReceiveLimit` moves a reached state to a reached state. -/
theorem PublicCall.readReceiveLimit_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {answer : Usize}
      (ran : iface.settings.InterfaceOf.receive_limit p.link.mem p.ip.mem before.ifaceState = ok answer) :
    (PublicCall.readReceiveLimit (p := p) (before := before) answer ran : PublicCall p before before).StepsSaw model
      := .quiet rfl reached

#print axioms PublicCall.readReceiveLimit_steps

end StackGlue.Poll

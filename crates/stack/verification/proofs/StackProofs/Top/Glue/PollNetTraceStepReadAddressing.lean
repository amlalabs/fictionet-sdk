import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `readAddressing` moves a reached state to a reached state. -/
theorem PublicCall.readAddressing_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {answer : iface.Addressing}
      (ran : iface.InterfaceOf.addressing p.link.mem p.ip.mem before.ifaceState = ok answer) :
    (PublicCall.readAddressing (p := p) (before := before) answer ran : PublicCall p before before).StepsSaw model :=
      .quiet rfl reached

#print axioms PublicCall.readAddressing_steps

end StackGlue.Poll

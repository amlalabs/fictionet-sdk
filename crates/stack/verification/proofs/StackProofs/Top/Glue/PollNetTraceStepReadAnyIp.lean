import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `readAnyIp` moves a reached state to a reached state. -/
theorem PublicCall.readAnyIp_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {answer : Bool}
      (ran : iface.settings.InterfaceOf.any_ip p.link.mem p.ip.mem before.ifaceState = ok answer) :
    (PublicCall.readAnyIp (p := p) (before := before) answer ran : PublicCall p before before).StepsSaw model :=
      .quiet rfl reached

#print axioms PublicCall.readAnyIp_steps

end StackGlue.Poll

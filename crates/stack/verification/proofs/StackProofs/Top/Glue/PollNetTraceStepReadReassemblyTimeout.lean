import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `readReassemblyTimeout` moves a reached state to a reached state. -/
theorem PublicCall.readReassemblyTimeout_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {answer : core.time.Duration}
      (ran : iface.settings.InterfaceOf.reassembly_timeout p.link.mem p.ip.mem before.ifaceState = ok answer) :
    (PublicCall.readReassemblyTimeout (p := p) (before := before) answer ran : PublicCall p before before).StepsSaw
      model := .quiet rfl reached

#print axioms PublicCall.readReassemblyTimeout_steps

end StackGlue.Poll

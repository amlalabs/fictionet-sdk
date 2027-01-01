import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `readNow` moves a reached state to a reached state. -/
theorem PublicCall.readNow_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {answer : fictionet_core.Time}
      (ran : iface.InterfaceOf.impl.now p.link.mem p.ip.mem before.ifaceState = ok answer) :
    (PublicCall.readNow (p := p) (before := before) answer ran : PublicCall p before before).StepsSaw model := .quiet rfl
      reached

#print axioms PublicCall.readNow_steps

end StackGlue.Poll

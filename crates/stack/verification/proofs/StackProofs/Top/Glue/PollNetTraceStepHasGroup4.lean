import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `hasGroup4` moves a reached state to a reached state. -/
theorem PublicCall.hasGroup4_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {group : U32} {answer : Bool}
      (ran : iface.settings.InterfaceOf.has_group4 p.link.mem p.ip.mem before.ifaceState group = ok answer) :
    (PublicCall.hasGroup4 (p := p) (before := before) group answer ran : PublicCall p before before).StepsSaw model
      := .quiet rfl reached

#print axioms PublicCall.hasGroup4_steps

end StackGlue.Poll

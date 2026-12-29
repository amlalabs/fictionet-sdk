import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `hasGroup6` moves a reached state to a reached state. -/
theorem PublicCall.hasGroup6_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {group : U128} {answer : Bool}
      (ran : iface.settings.InterfaceOf.has_group6 p.link.mem p.ip.mem before.ifaceState group = ok answer) :
    (PublicCall.hasGroup6 (p := p) (before := before) group answer ran : PublicCall p before before).StepsSaw model
      := .quiet rfl reached

#print axioms PublicCall.hasGroup6_steps

end StackGlue.Poll

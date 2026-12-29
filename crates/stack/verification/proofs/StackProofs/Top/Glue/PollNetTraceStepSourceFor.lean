import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `sourceFor` moves a reached state to a reached state. -/
theorem PublicCall.sourceFor_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {remote : fictionet_core.addresses.Address} {answer : Option fictionet_core.addresses.Address}
      (ran : iface.settings.InterfaceOf.source_for p.link.mem p.ip.mem before.ifaceState remote = ok answer) :
    (PublicCall.sourceFor (p := p) (before := before) remote answer ran : PublicCall p before before).StepsSaw model
      := .quiet rfl reached

#print axioms PublicCall.sourceFor_steps

end StackGlue.Poll

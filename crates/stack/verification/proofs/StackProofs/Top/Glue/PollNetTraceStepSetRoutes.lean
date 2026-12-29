import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollNativeGivenSetters

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `setRoutes` moves a reached state to a reached state and shows nothing: it keeps the list and
the addressing the next poll installs, and leaves the stack. -/
theorem PublicCall.setRoutes_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {routes : Slice fictionet_layer_ip.given.GivenRoute} {answer : Bool} {next : p.Iface}
      (ran : iface.InterfaceOf.set_routes p.link.mem p.ip.mem before.ifaceState routes = ok (answer, next)) :
    (PublicCall.setRoutes (p := p) (before := before) routes answer next ran : PublicCall p before
    (before.withIface next)).StepsSaw model :=
  have kept := set_routes_frame ran
  .quiet rfl (reached.sameStack kept.1 kept.2.1 kept.2.2.1 (reached.lower.held.set_routes ran))

#print axioms PublicCall.setRoutes_steps

end StackGlue.Poll

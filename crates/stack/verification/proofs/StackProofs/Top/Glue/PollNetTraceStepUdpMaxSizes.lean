import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `udpMaxSizes` moves a reached state to a reached state. -/
theorem PublicCall.udpMaxSizes_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {source : fictionet_core.addresses.Address} {remote : fictionet_core.addresses.Address} {tos : U8}
    {answer : Usize × Usize}
      (ran : iface.settings.InterfaceOf.udp_max_sizes p.link.mem p.ip.mem before.ifaceState source remote tos = ok answer) :
    (PublicCall.udpMaxSizes (p := p) (before := before) source remote tos answer ran : PublicCall p before
      before).StepsSaw model := .quiet rfl reached

#print axioms PublicCall.udpMaxSizes_steps

end StackGlue.Poll

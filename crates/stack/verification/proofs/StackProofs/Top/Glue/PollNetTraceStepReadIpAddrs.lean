import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `readIpAddrs` moves a reached state to a reached state. -/
theorem PublicCall.readIpAddrs_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {answer : Slice fictionet_core.addresses.Cidr}
      (ran : iface.InterfaceOf.ip_addrs p.link.mem p.ip.mem before.ifaceState = ok answer) :
    (PublicCall.readIpAddrs (p := p) (before := before) answer ran : PublicCall p before before).StepsSaw model :=
      .quiet rfl reached

#print axioms PublicCall.readIpAddrs_steps

end StackGlue.Poll

import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `deviceIpMtu` moves a reached state to a reached state. -/
theorem PublicCall.deviceIpMtu_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {answer : U32}
      (ran : iface.context.Context.impl.device_ip_mtu before.ifaceState.cx = ok answer) :
    (PublicCall.deviceIpMtu (p := p) (before := before) answer ran : PublicCall p before before).StepsSaw model :=
      .quiet rfl reached

#print axioms PublicCall.deviceIpMtu_steps

end StackGlue.Poll

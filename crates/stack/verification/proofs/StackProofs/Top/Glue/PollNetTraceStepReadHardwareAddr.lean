import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `readHardwareAddr` moves a reached state to a reached state. -/
theorem PublicCall.readHardwareAddr_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {answer : Option (Std.Array U8 6#usize)}
      (ran : iface.settings.InterfaceOf.hardware_addr p.link.mem p.ip.mem before.ifaceState = ok answer) :
    (PublicCall.readHardwareAddr (p := p) (before := before) answer ran : PublicCall p before before).StepsSaw model :=
      .quiet rfl reached

#print axioms PublicCall.readHardwareAddr_steps

end StackGlue.Poll

import StackProofs.Effect.InterfaceSettings
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `setReceiveLimit` moves a reached state to a reached state. -/
theorem PublicCall.setReceiveLimit_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {limit : Usize} {next : p.Iface}
      (ran : iface.settings.InterfaceOf.set_receive_limit p.link.mem p.ip.mem before.ifaceState limit = ok next) :
    (PublicCall.setReceiveLimit (p := p) (before := before) limit next ran : PublicCall p before
    (before.withIface next)).StepsSaw model := by
  obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_receive_limit_iff.mp ran
  exact .receiveLimit (reached.receiveLimit took)

#print axioms PublicCall.setReceiveLimit_steps

end StackGlue.Poll

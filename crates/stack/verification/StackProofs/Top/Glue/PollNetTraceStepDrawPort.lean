import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `drawPort` moves a reached state to a reached state. -/
theorem PublicCall.drawPort_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {answer : U16} {next : iface.context.Context}
      (ran : iface.context.Context.draw_port before.ifaceState.cx = ok (answer, next)) :
    (PublicCall.drawPort (p := p) (before := before) answer next ran : PublicCall p before (before.withIface
    { before.ifaceState with cx := next })).StepsSaw model := by
  unfold iface.context.Context.draw_port at ran
  obtain ⟨⟨port, ports⟩, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
  exact .quiet rfl (reached.sameStack rfl rfl rfl (reached.lower.held.same_link rfl))

#print axioms PublicCall.drawPort_steps

end StackGlue.Poll

import StackProofs.Top.Glue.PollNetTraceFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `setAddressing` moves a reached state to a reached state. -/
theorem PublicCall.setAddressing_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {addressing : iface.Addressing} {next : p.Iface}
      (ran : iface.InterfaceOf.set_addressing before.ifaceState addressing = ok next) :
    (PublicCall.setAddressing (p := p) (before := before) addressing next ran : PublicCall p before
    (before.withIface next)).Steps model := by
  unfold iface.InterfaceOf.set_addressing at ran
  cases Library.ok_inj ran
  exact .quiet rfl (reached.sameStack rfl rfl rfl)

#print axioms PublicCall.setAddressing_steps

end StackGlue.Poll

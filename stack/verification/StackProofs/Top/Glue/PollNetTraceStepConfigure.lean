import StackProofs.Top.Glue.PollPublicPollJoinRoutesCall

/-! The public `configure` call moves a reached state to a reached state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `configure` moves a reached state to a reached state. -/
theorem PublicCall.configure_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {addressing : iface.Addressing} {answer : Bool} {next : p.Iface}
      (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (answer, next)) :
    (PublicCall.configure (p := p) (before := before) addressing answer next ran : PublicCall p before
    (before.withIface next)).Steps model :=
  reached.configure_steps ran

#print axioms PublicCall.configure_steps

end StackGlue.Poll

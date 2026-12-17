import StackProofs.Top.Glue.PollPublicPollJoinSetAnyIp

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `setAnyIp` moves a reached state to a reached state, whether it turns `any_ip` on or off. -/
theorem PublicCall.setAnyIp_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {on : Bool} {next : Stack p.R p.MB}
      (ran : Stack.set_any_ip before.ifaceState.stack on = ok next) :
    (PublicCall.setAnyIp (p := p) (before := before) on next ran : PublicCall p before
    (before.withStack next)).Steps model :=
  reached.any_ip_set ran rfl rfl

#print axioms PublicCall.setAnyIp_steps

end StackGlue.Poll

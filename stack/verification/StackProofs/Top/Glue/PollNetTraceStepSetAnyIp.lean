import StackProofs.Top.Glue.PollPublicPollJoinSetAnyIp

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `setAnyIp`, on or off, shows one event of IP: the setting, with what the stack read. -/
theorem PublicCall.setAnyIp_shows {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {on : Bool} {next : Stack p.R p.MB}
      (ran : Stack.set_any_ip before.ifaceState.stack on = ok next) :
    ∃ after, (PublicCall.setAnyIp (p := p) (before := before) on next ran : PublicCall p before
        (before.withStack next)).Valid p model after
          (configurationSeen [] [.evolved (.setting (.anyIp on (anyIpReadingOf before.ifaceState.stack)))]) ∧
      PublicReached p (before.withStack next) after :=
  reached.any_ip_set ran rfl rfl

#print axioms PublicCall.setAnyIp_shows

end StackGlue.Poll

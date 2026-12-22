import StackProofs.Top.Glue.PollPublicPollJoinGroups

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `leaveGroup4` shows one event of IP: the call, with its answer. -/
theorem PublicCall.leaveGroup4_shows {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {group : U32} {answer : Bool} {next : Stack p.R p.MB}
      (ran : Stack.leave_group4 before.ifaceState.stack group = ok (answer, next)) :
    ∃ after, (PublicCall.leaveGroup4 (p := p) (before := before) group answer next ran : PublicCall p before
        (before.withStack next)).Valid p model after
          (configurationSeen []
            [.evolved (.setting (.group (groupCallOf (.leave4 group) before.ifaceState.stack next answer)))]) ∧
      PublicReached p (before.withStack next) after :=
  reached.grouped (call := .leave4 group) ran (.leave4 ran) (.leave4 ran) rfl rfl (by exact nofun) rfl

#print axioms PublicCall.leaveGroup4_shows

end StackGlue.Poll

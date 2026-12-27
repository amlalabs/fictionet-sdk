import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollPublicPollJoinGroups

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `leaveGroup4` shows one event of IP: the call, with its answer. -/
theorem PublicCall.leaveGroup4_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {group : U32} {answer : Bool} {next : Stack p.R p.MB}
      (ran : Stack.leave_group4 before.ifaceState.stack group = ok (answer, next)) :
    (PublicCall.leaveGroup4 (p := p) (before := before) group answer next ran : PublicCall p before
        (before.withStack next)).StepsSaw model :=
  let ⟨valid, there⟩ := reached.grouped (call := .leave4 group) ran (.leave4 ran)
    (made := .leaveGroup4 group answer next ran) rfl rfl rfl
  .setting valid there (And.intro rfl rfl)

#print axioms PublicCall.leaveGroup4_steps

end StackGlue.Poll

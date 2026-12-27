import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollPublicPollJoinGroups

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `joinGroup6` shows one event of IP: the call, with its answer. -/
theorem PublicCall.joinGroup6_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {group : U128} {answer : Bool} {next : Stack p.R p.MB}
      (ran : Stack.join_group6 before.ifaceState.stack group = ok (answer, next)) :
    (PublicCall.joinGroup6 (p := p) (before := before) group answer next ran : PublicCall p before
        (before.withStack next)).StepsSaw model :=
  let ⟨valid, there⟩ := reached.grouped (call := .join6 group) ran (.join6 ran)
    (made := .joinGroup6 group answer next ran) rfl rfl rfl
  .setting valid there (And.intro rfl rfl)

#print axioms PublicCall.joinGroup6_steps

end StackGlue.Poll

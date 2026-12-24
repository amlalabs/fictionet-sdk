import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollPublicPollJoinGroups

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `joinGroup4` shows one event of IP: the call, with its answer. -/
theorem PublicCall.joinGroup4_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {group : U32} {answer : Bool} {next : Stack p.R p.MB}
      (ran : Stack.join_group4 before.ifaceState.stack group = ok (answer, next)) :
    (PublicCall.joinGroup4 (p := p) (before := before) group answer next ran : PublicCall p before
        (before.withStack next)).StepsSaw model :=
  let ⟨valid, there⟩ := reached.grouped (call := .join4 group) ran (.join4 ran)
    (made := .joinGroup4 group answer next ran) rfl rfl rfl
  .setting valid there (And.intro rfl rfl)

#print axioms PublicCall.joinGroup4_steps

end StackGlue.Poll

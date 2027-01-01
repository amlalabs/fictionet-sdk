import StackProofs.Effect.InterfaceSettings
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollPublicPollJoinGroups

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `joinGroup4` shows one event of IP: the call, with its answer. -/
theorem PublicCall.joinGroup4_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {group : U32} {answer : Bool} {next : p.Iface}
      (ran : iface.settings.InterfaceOf.join_group4 p.link.mem p.ip.mem before.ifaceState group = ok (answer, next)) :
    (PublicCall.joinGroup4 (p := p) (before := before) group answer next ran : PublicCall p before
        (before.withIface next)).StepsSaw model := by
  obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group4_iff.mp ran
  have ⟨_, asked, answered, valid, there⟩ := reached.grouped (call := .join4 group) took (.join4 took)
    (made := .joinGroup4 group answer _ ran) rfl rfl rfl
  exact .setting valid there ⟨_, asked, answered, rfl, rfl⟩

#print axioms PublicCall.joinGroup4_steps

end StackGlue.Poll

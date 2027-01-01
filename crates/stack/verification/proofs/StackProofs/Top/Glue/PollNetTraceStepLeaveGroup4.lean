import StackProofs.Effect.InterfaceSettings
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollPublicPollJoinGroups

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `leaveGroup4` shows one event of IP: the call, with its answer. -/
theorem PublicCall.leaveGroup4_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {group : U32} {answer : Bool} {next : p.Iface}
      (ran : iface.settings.InterfaceOf.leave_group4 p.link.mem p.ip.mem before.ifaceState group = ok (answer, next)) :
    (PublicCall.leaveGroup4 (p := p) (before := before) group answer next ran : PublicCall p before
        (before.withIface next)).StepsSaw model := by
  obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group4_iff.mp ran
  have ⟨_, asked, answered, valid, there⟩ := reached.grouped (call := .leave4 group) took (.leave4 took)
    (made := .leaveGroup4 group answer _ ran) rfl rfl rfl
  exact .setting valid there ⟨_, asked, answered, rfl, rfl⟩

#print axioms PublicCall.leaveGroup4_steps

end StackGlue.Poll

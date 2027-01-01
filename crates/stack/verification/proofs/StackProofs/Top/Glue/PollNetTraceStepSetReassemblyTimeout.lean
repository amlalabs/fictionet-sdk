import StackProofs.Effect.InterfaceSettings
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollPublicPollJoinTimeout

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `setReassemblyTimeout` shows one event of IP, the setting in whole milliseconds with its answer; the call
IP heard from above; and its refusal when the answer is no. -/
theorem PublicCall.setReassemblyTimeout_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {timeout : core.time.Duration} {answer : Bool} {next : p.Iface}
      (ran : iface.settings.InterfaceOf.set_reassembly_timeout p.link.mem p.ip.mem before.ifaceState timeout = ok (answer, next)) :
    (PublicCall.setReassemblyTimeout (p := p) (before := before) timeout answer next ran : PublicCall p before
        (before.withIface next)).StepsSaw model := by
  obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_reassembly_timeout_iff.mp ran
  have ⟨valid, there⟩ := reached.timeout_set took (made := .setReassemblyTimeout timeout answer _ ran) rfl rfl
  exact .setting valid there (And.intro rfl rfl)

#print axioms PublicCall.setReassemblyTimeout_steps

end StackGlue.Poll

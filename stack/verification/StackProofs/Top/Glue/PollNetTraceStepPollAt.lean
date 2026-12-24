import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollPublicWakeReads

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `pollAt` moves a reached state to a reached state. -/
theorem PublicCall.pollAt_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {timestamp : time.Instant} {answer : Option time.Instant} {next : p.Iface}
      (ran : iface.InterfaceOf.poll_at p.tcp p.udp before.ifaceState timestamp before.sockets = ok
      (answer, next)) :
    (PublicCall.pollAt (p := p) (before := before) timestamp answer next ran : PublicCall p before
    (before.withIface next)).StepsSaw model := by
  obtain ⟨_, same⟩ := PollAtRead.of_run ran
  exact .quiet rfl (reached.sameStack (by rw [same]) (by rw [same]) (by rw [same]))

#print axioms PublicCall.pollAt_steps

end StackGlue.Poll

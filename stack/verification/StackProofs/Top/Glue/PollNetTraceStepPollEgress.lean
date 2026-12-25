import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceStepPollQuiet

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `pollEgress` moves a reached state to a reached state, by a step that is quiet for Link and IP and on the clock
  for TCP. -/
theorem PublicCall.pollEgress_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {timestamp : time.Instant} {answer : iface.PollResult} {next : p.State}
      (ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
        before.sockets = ok (answer, next.toTuple)) :
    (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran : PublicCall p before next).StepsSaw
      model :=
  let ⟨after, seen, valid, there, kept, timed⟩ := PublicCall.pollEgress_shows reached ran
  ⟨after, seen, .poll _ rfl model after seen kept.toPublicPollQuiet kept.tcpReports kept.udpErrors
    kept.texts timed, valid, there⟩

#print axioms PublicCall.pollEgress_steps

end StackGlue.Poll

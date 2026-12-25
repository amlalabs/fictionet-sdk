import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceStepPollQuiet

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `pollMaintenance` moves a reached state to a reached state, by a step that is quiet for Link and IP and on the
  clock for TCP. -/
theorem PublicCall.pollMaintenance_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {timestamp : time.Instant} {next : p.Iface} {nextSockets : p.Sockets}
      (ran : iface.InterfaceOf.poll_maintenance p.tcp p.udp before.ifaceState timestamp before.sockets =
        ok (next, nextSockets)) :
    (PublicCall.pollMaintenance (p := p) (before := before) timestamp next nextSockets ran : PublicCall p before
    ((before.withIface next).withSockets nextSockets)).StepsSaw model :=
  let ⟨after, seen, valid, there, quiet, timed⟩ := PublicCall.pollMaintenance_shows reached ran
  ⟨after, seen, .poll _ rfl model after seen (quiet.tells fun _ => trivial) timed, valid, there⟩

#print axioms PublicCall.pollMaintenance_steps

end StackGlue.Poll

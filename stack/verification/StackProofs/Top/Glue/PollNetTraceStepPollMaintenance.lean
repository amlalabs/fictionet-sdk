import StackProofs.Top.Glue.PollPublicPollJoinCalls
import StackProofs.Top.Glue.PollPublicPollJoinLaws

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `pollMaintenance` moves a reached state to a reached state. -/
theorem PublicCall.pollMaintenance_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {timestamp : time.Instant} {next : p.Iface} {nextSockets : p.Sockets}
      (ran : iface.InterfaceOf.poll_maintenance p.tcp p.udp before.ifaceState timestamp before.sockets =
        ok (next, nextSockets)) :
    (PublicCall.pollMaintenance (p := p) (before := before) timestamp next nextSockets ran : PublicCall p before
    ((before.withIface next).withSockets nextSockets)).Steps model :=
  PublicCall.pollMaintenance_joins (public_poll_step_laws p) reached ran

#print axioms PublicCall.pollMaintenance_steps

end StackGlue.Poll

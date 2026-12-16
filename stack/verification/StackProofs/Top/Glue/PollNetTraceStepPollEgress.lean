import StackProofs.Top.Glue.PollPublicPollJoinCalls
import StackProofs.Top.Glue.PollPublicPollJoinLaws

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `pollEgress` moves a reached state to a reached state. -/
theorem PublicCall.pollEgress_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {timestamp : time.Instant} {answer : iface.PollResult} {next : p.State}
      (ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
        before.sockets = ok (answer, next.toTuple)) :
    (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran : PublicCall p before next).Steps
      model :=
  PublicCall.pollEgress_joins (public_poll_step_laws p) reached ran

#print axioms PublicCall.pollEgress_steps

end StackGlue.Poll

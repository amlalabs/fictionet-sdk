import StackProofs.Top.Glue.PollPublicPollJoinSingle
import StackProofs.Top.Glue.PollPublicPollJoinLaws

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `pollIngressSingle` moves a reached state to a reached state. -/
theorem PublicCall.pollIngressSingle_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {timestamp : time.Instant} {answer : iface.PollIngressSingleResult} {next : p.State}
      (ran : iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp before.ifaceState timestamp
        before.dev before.sockets = ok (answer, next.toTuple)) :
    (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran : PublicCall p before
      next).Steps model :=
  PublicCall.pollIngressSingle_joins (public_poll_step_laws p) reached ran

#print axioms PublicCall.pollIngressSingle_steps

end StackGlue.Poll

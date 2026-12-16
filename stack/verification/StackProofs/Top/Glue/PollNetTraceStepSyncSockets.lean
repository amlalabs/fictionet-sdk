import StackProofs.Top.Glue.PollPublicPollJoinCalls
import StackProofs.Top.Glue.PollPublicPollJoinLaws

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `syncSockets` moves a reached state to a reached state. -/
theorem PublicCall.syncSockets_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {next : p.Sockets}
      (ran : iface.InterfaceOf.sync_sockets p.tcp p.udp before.ifaceState before.sockets = ok next) :
    (PublicCall.syncSockets (p := p) (before := before) next ran : PublicCall p before
    (before.withSockets next)).Steps model :=
  PublicCall.syncSockets_joins (public_poll_step_laws p) reached ran

#print axioms PublicCall.syncSockets_steps

end StackGlue.Poll

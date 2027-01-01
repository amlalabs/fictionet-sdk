import FictionetStack.Groups.Stack_receive_limit
import StackProofs.Top.Glue.PollPublicPollJoinSingle
import StackProofs.Top.Glue.PollPublicPollJoinLaws

/-! # The polls keep the receive limit of Link

Each of the three polls returns a stack whose Link holds the receive limit it held before the call.
The fact is the field `limit` of the `PublicPollSeen` inside the `PublicPollMade` of the call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

theorem PublicCall.poll_limit {before : p.State} {model : PublicModel p} (reached : PublicReached p before model)
    {timestamp : fictionet_core.Time} {answer : iface.PollResult} {next : p.State}
    (ran : iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, next.toTuple)) :
    Stack.receive_limit p.link.mem p.ip.mem next.ifaceState.stack = Stack.receive_limit p.link.mem p.ip.mem before.ifaceState.stack := by
  have kept := congrArg ok (PublicCall.poll_made (public_poll_step_laws p) reached ran).limit
  exact kept

theorem PublicCall.pollEgress_limit {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {timestamp : fictionet_core.Time} {answer : iface.PollResult} {next : p.State}
    (ran : iface.egress.InterfaceOf.poll_egress p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)) :
    Stack.receive_limit p.link.mem p.ip.mem next.ifaceState.stack = Stack.receive_limit p.link.mem p.ip.mem before.ifaceState.stack := by
  have kept := congrArg ok (PublicCall.pollEgress_made (public_poll_step_laws p) reached ran).limit
  exact kept

theorem PublicCall.pollIngressSingle_limit {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {timestamp : fictionet_core.Time} {answer : iface.PollIngressSingleResult}
    {next : p.State}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)) :
    Stack.receive_limit p.link.mem p.ip.mem next.ifaceState.stack = Stack.receive_limit p.link.mem p.ip.mem before.ifaceState.stack := by
  have kept := congrArg ok (PublicCall.pollIngressSingle_made (public_poll_step_laws p) reached ran).limit
  exact kept

/-- So does the interface that tells its sockets of new addresses. -/
theorem PublicReached.tell_ip_addrs_limit {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {next : p.Iface} {told : p.Sockets}
    (ran : iface.InterfaceOf.tell_ip_addrs p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets = ok (next, told)) :
    Stack.receive_limit p.link.mem p.ip.mem next.stack = Stack.receive_limit p.link.mem p.ip.mem before.ifaceState.stack := by
  have kept := congrArg ok (public_told_ran (public_poll_step_laws p) reached ran).limit
  exact kept

end StackGlue.Poll

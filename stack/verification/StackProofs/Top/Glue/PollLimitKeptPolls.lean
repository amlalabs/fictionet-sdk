import FictionetStack.Groups.Stack_receive_limit
import StackProofs.Top.Glue.PollPublicPollJoinSingle
import StackProofs.Top.Glue.PollPublicPollJoinLaws

/-! # The polls keep the receive limit of Link

Each of the four polls returns a stack whose Link holds the receive limit it held before the call.
The fact is the field `limit` of the `PublicPollSeen` inside the `PublicPollMade` of the call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

theorem PublicCall.poll_limit {before : p.State} {model : PublicModel p} (reached : PublicReached p before model)
    {timestamp : time.Instant} {answer : iface.PollResult} {next : p.State}
    (ran : iface.InterfaceOf.poll p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, next.toTuple)) :
    Stack.receive_limit next.ifaceState.stack = Stack.receive_limit before.ifaceState.stack := by
  have kept := congrArg ok (PublicCall.poll_made (public_poll_step_laws p) reached ran).limit
  exact kept

theorem PublicCall.pollEgress_limit {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {timestamp : time.Instant} {answer : iface.PollResult} {next : p.State}
    (ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)) :
    Stack.receive_limit next.ifaceState.stack = Stack.receive_limit before.ifaceState.stack := by
  have kept := congrArg ok (PublicCall.pollEgress_made (public_poll_step_laws p) reached ran).limit
  exact kept

theorem PublicCall.pollIngressSingle_limit {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {timestamp : time.Instant} {answer : iface.PollIngressSingleResult}
    {next : p.State}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)) :
    Stack.receive_limit next.ifaceState.stack = Stack.receive_limit before.ifaceState.stack := by
  have kept := congrArg ok (PublicCall.pollIngressSingle_made (public_poll_step_laws p) reached ran).limit
  exact kept

theorem PublicCall.pollMaintenance_limit {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {timestamp : time.Instant} {next : p.Iface} {nextSockets : p.Sockets}
    (ran : iface.InterfaceOf.poll_maintenance p.tcp p.udp before.ifaceState timestamp before.sockets =
      ok (next, nextSockets)) :
    Stack.receive_limit next.stack = Stack.receive_limit before.ifaceState.stack := by
  have kept := congrArg ok (PublicCall.pollMaintenance_made (public_poll_step_laws p) reached ran).limit
  exact kept

end StackGlue.Poll

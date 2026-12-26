import StackProofs.Top.Glue.PollPublicPollJoinSingle
import StackProofs.Top.Glue.PollPublicPollJoinLaws

/-! # The step of each of the four public poll calls: quiet for Link and IP, on the clock for TCP

One law per call, with ONE step: the clauses of the whole-stack text are all asked of the same step.
What it added to TCP's log is on the clock the stack has after the call (`PublicOnClock`): a poll moves
the clock once, at its start, and every call it then makes of TCP is at that clock.

Each of `poll`, `pollEgress`, `pollIngressSingle`, and `pollMaintenance` emits
no IP setting event and only normal Link events, and every IP configuration
commit it emits comes from a deferred `routes_due` call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

theorem PublicCall.poll_shows {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {timestamp : time.Instant} {answer : iface.PollResult} {next : p.State}
    (ran : iface.InterfaceOf.poll p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, next.toTuple)) :
    ∃ after seen,
      (PublicCall.poll (p := p) (before := before) timestamp answer next ran :
        PublicCall p before next).Valid p model after seen ∧
      PublicReached p next after ∧
      PublicPollKept before next seen model (answer ≠ .None) ∧
      PublicOnClock next.ifaceState.stack model after next.ifaceState.stack.last_now ∧ LinkRestsOnRecord
        (PublicCall.poll (p := p) (before := before) timestamp answer next ran : PublicCall p before next).Refused
        next after :=
  let ⟨after, seen, valid, there, quiet, timed, _, rests⟩ :=
    PublicPollMade.shows_all reached (PublicCall.poll_made (public_poll_step_laws p) reached ran)
  ⟨after, seen, valid, there, quiet, timed, rests⟩

theorem PublicCall.pollEgress_shows {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {timestamp : time.Instant} {answer : iface.PollResult} {next : p.State}
    (ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)) :
    ∃ after seen,
      (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran :
        PublicCall p before next).Valid p model after seen ∧
      PublicReached p next after ∧
      PublicPollKept before next seen model (answer ≠ .None) ∧
      PublicOnClock next.ifaceState.stack model after next.ifaceState.stack.last_now ∧ LinkRestsOnRecord
        (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran : PublicCall p before next).Refused
        next after :=
  let ⟨after, seen, valid, there, quiet, timed, _, rests⟩ :=
    PublicPollMade.shows_all reached (PublicCall.pollEgress_made (public_poll_step_laws p) reached ran)
  ⟨after, seen, valid, there, quiet, timed, rests⟩

theorem PublicCall.pollIngressSingle_shows {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {timestamp : time.Instant} {answer : iface.PollIngressSingleResult} {next : p.State}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)) :
    ∃ after seen,
      (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran :
        PublicCall p before next).Valid p model after seen ∧
      PublicReached p next after ∧
      PublicPollKept before next seen model (answer ≠ .PacketProcessed) ∧
      PublicOnClock next.ifaceState.stack model after next.ifaceState.stack.last_now :=
  let ⟨after, seen, valid, there, quiet, timed, _⟩ :=
    PublicPollMade.shows_all reached (PublicCall.pollIngressSingle_made (public_poll_step_laws p) reached ran)
  ⟨after, seen, valid, there, quiet, timed⟩

theorem PublicCall.pollMaintenance_shows {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {timestamp : time.Instant} {next : p.Iface} {nextSockets : p.Sockets}
    (ran : iface.InterfaceOf.poll_maintenance p.tcp p.udp before.ifaceState timestamp before.sockets =
      ok (next, nextSockets)) :
    ∃ after seen,
      (PublicCall.pollMaintenance (p := p) (before := before) timestamp next nextSockets ran :
        PublicCall p before ((before.withIface next).withSockets nextSockets)).Valid p model after seen ∧
      PublicReached p ((before.withIface next).withSockets nextSockets) after ∧
      PublicPollKept before ((before.withIface next).withSockets nextSockets) seen model ∧
      PublicOnClock next.stack model after next.stack.last_now :=
  let ⟨after, seen, valid, there, quiet, timed, _⟩ :=
    PublicPollMade.shows_all reached (PublicCall.pollMaintenance_made (public_poll_step_laws p) reached ran)
  ⟨after, seen, valid, there, quiet, timed⟩

#print axioms PublicCall.poll_shows
#print axioms PublicCall.pollEgress_shows
#print axioms PublicCall.pollIngressSingle_shows
#print axioms PublicCall.pollMaintenance_shows

end StackGlue.Poll

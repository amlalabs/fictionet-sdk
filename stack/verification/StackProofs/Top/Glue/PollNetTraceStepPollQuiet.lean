import StackProofs.Top.Glue.PollPublicPollJoinSingle
import StackProofs.Top.Glue.PollPublicPollJoinLaws

/-! # Quiet Link and IP event laws for the four public poll calls

Each of `poll`, `pollEgress`, `pollIngressSingle`, and `pollMaintenance` emits
no IP setting event, no Link station event, and no Link neighbour event; when no
deferred configuration was pending (`before.ifaceState.changed = false`), it
emits only quiet IP events and normal Link events; and every IP configuration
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
      PublicPollQuiet before next seen :=
  let ⟨after, seen, valid, there, quiet, _⟩ :=
    PublicPollMade.shows_quiet reached (PublicCall.poll_made (public_poll_step_laws p) reached ran)
  ⟨after, seen, valid, there, quiet⟩

theorem PublicCall.pollEgress_shows {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {timestamp : time.Instant} {answer : iface.PollResult} {next : p.State}
    (ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)) :
    ∃ after seen,
      (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran :
        PublicCall p before next).Valid p model after seen ∧
      PublicReached p next after ∧
      PublicPollQuiet before next seen :=
  let ⟨after, seen, valid, there, quiet, _⟩ :=
    PublicPollMade.shows_quiet reached (PublicCall.pollEgress_made (public_poll_step_laws p) reached ran)
  ⟨after, seen, valid, there, quiet⟩

theorem PublicCall.pollIngressSingle_shows {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {timestamp : time.Instant} {answer : iface.PollIngressSingleResult} {next : p.State}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)) :
    ∃ after seen,
      (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran :
        PublicCall p before next).Valid p model after seen ∧
      PublicReached p next after ∧
      PublicPollQuiet before next seen :=
  let ⟨after, seen, valid, there, quiet, _⟩ :=
    PublicPollMade.shows_quiet reached (PublicCall.pollIngressSingle_made (public_poll_step_laws p) reached ran)
  ⟨after, seen, valid, there, quiet⟩

theorem PublicCall.pollMaintenance_shows {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {timestamp : time.Instant} {next : p.Iface} {nextSockets : p.Sockets}
    (ran : iface.InterfaceOf.poll_maintenance p.tcp p.udp before.ifaceState timestamp before.sockets =
      ok (next, nextSockets)) :
    ∃ after seen,
      (PublicCall.pollMaintenance (p := p) (before := before) timestamp next nextSockets ran :
        PublicCall p before ((before.withIface next).withSockets nextSockets)).Valid p model after seen ∧
      PublicReached p ((before.withIface next).withSockets nextSockets) after ∧
      PublicPollQuiet before ((before.withIface next).withSockets nextSockets) seen :=
  let ⟨after, seen, valid, there, quiet, _⟩ :=
    PublicPollMade.shows_quiet reached (PublicCall.pollMaintenance_made (public_poll_step_laws p) reached ran)
  ⟨after, seen, valid, there, quiet⟩

#print axioms PublicCall.poll_shows
#print axioms PublicCall.pollEgress_shows
#print axioms PublicCall.pollIngressSingle_shows
#print axioms PublicCall.pollMaintenance_shows

end StackGlue.Poll

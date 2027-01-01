import StackProofs.Top.Glue.PollAsksPoll
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderCall

/-! # The three public calls that poll: which device calls each makes

With the entries that are the `DeviceOrder` of the call. A `poll` first receives all the
device has and then only asks for room and sends. A `pollEgress` only asks for room and
sends. A `pollIngressSingle` makes one receive. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A poll: the receives, each with its release, up to the time the device had no frame,
from the device of the caller to the one the egress loop starts from. Then the calls of the
loop up to the device returned: each is an ask for room at the time of the poll. -/
theorem PublicCall.poll_asks {before next : p.State} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, next.toTuple)) (limit : Usize) :
    ∃ input frames rxEntries loopEntries loopCalls,
      pollBeforeEgress p.driver p.tcp p.udp before timestamp = ok input ∧
      RxDeviceTrace p.driver input.now before.dev frames input.state.dev ∧
      PublicDeviceOrder p.driver before.dev rxEntries
        (frames.map (.received input.now limit) ++ [.nothing input.now]) input.state.dev ∧
      PublicDeviceOrder p.driver input.state.dev loopEntries loopCalls next.dev ∧
      PublicDeviceCall.AsksOnly loopCalls ∧ (∀ call ∈ loopCalls, call.now = input.now) ∧
      (PublicCall.poll (p := p) (before := before) timestamp answer next ran).DeviceOrder
        (rxEntries ++ loopEntries) := by
  obtain ⟨input, frames, rxEntries, loopEntries, loopCalls, prepared, trace, rxOrder, loopOrder, asks, times,
    again⟩ := StackGlue.Poll.poll_asks ran limit
  exact ⟨input, frames, rxEntries, loopEntries, loopCalls, prepared, trace, rxOrder, loopOrder, asks, times, again⟩

/-- A standalone egress poll: every call is an ask for room at the time of the poll. -/
theorem PublicCall.pollEgress_asks {before next : p.State} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.poll_egress p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)) :
    ∃ eff timed cfg synced isIp entry mid changed swept entries calls,
      StandaloneEgressRun p.driver p.tcp p.udp timestamp before eff timed cfg synced isIp entry mid changed swept
        answer next ∧
      PublicDeviceOrder p.driver before.dev entries calls next.dev ∧
      PublicDeviceCall.AsksOnly calls ∧ (∀ call ∈ calls, call.now = eff) ∧
      (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran).DeviceOrder entries := by
  obtain ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, entries, calls, run, order, asks, times,
    again⟩ := StackGlue.Poll.poll_egress_asks ran
  exact ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, entries, calls, run, order, asks, times, again⟩

/-- A single ingress poll: one receive at the time of the poll. It gave the frame of the
`IngressSingleRun`, which was released, or none. The call asks for no room. -/
theorem PublicCall.pollIngressSingle_asks {before next : p.State} {timestamp : fictionet_core.Time}
    {answer : iface.PollIngressSingleResult}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)) (limit : Usize) :
    ∃ eff timed cfg acquiring active ready frame entries,
      IngressSingleRun p.driver p.tcp p.udp timestamp before eff timed cfg acquiring active ready frame answer next ∧
      PublicDeviceOrder p.driver before.dev entries
        (frame.elim [.nothing eff] fun frame => [.received eff limit frame]) next.dev ∧
      (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran).DeviceOrder entries := by
  obtain ⟨eff, timed, cfg, acquiring, active, ready, frame, entries, run, order, again⟩ :=
    StackGlue.Poll.poll_ingress_single_asks ran limit
  exact ⟨eff, timed, cfg, acquiring, active, ready, frame, entries, run, order, again⟩

#print axioms PublicCall.poll_asks
#print axioms PublicCall.pollEgress_asks
#print axioms PublicCall.pollIngressSingle_asks

end StackGlue.Poll

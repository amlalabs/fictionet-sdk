import StackProofs.Top.Glue.PollRefusedLoop
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderRead
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderReceive

/-! # The device calls of the three polls, by kind

A native `poll` first receives all the device has, up to the time it has no frame, and then
only asks for room and sends. A native `poll_egress` only asks for room and sends. A native
`poll_ingress_single` makes one receive. The entries are those the same call leaves on the
recording device from the empty list. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

/-- The native `poll`, with its egress loop by what its steps answered: the device refused none of the
calls of the loop exactly when no step of it answered Full. -/
theorem poll_answered {start out : State} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (returned : iface.InterfaceOf.poll lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (limit : Usize) :
    ∃ input mid changed swept noFull frames rxEntries loopEntries loopCalls,
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state mid input.received changed ∧
      EgressLoopAnswered driver input.now tcp udp input.isIp input.udpEmpty input.state mid input.received changed
        noFull ∧
      sockets.upper.SocketSet.end_egress_poll tcp udp mid.sockets mid.ifaceState.stack.last_now = ok (swept, out.sockets) ∧
      iface.poll_result_of (changed || swept) = ok answer ∧ mid.withSockets out.sockets = out ∧
      (PublicDeviceCall.NoneRefused loopCalls ↔ noFull = true) ∧
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧
      PublicDeviceOrder driver start.dev rxEntries
        (frames.map (.received input.now limit) ++ [.nothing input.now]) input.state.dev ∧
      PublicDeviceOrder driver input.state.dev loopEntries loopCalls out.dev ∧
      PublicDeviceCall.AsksOnly loopCalls ∧ (∀ call ∈ loopCalls, call.now = input.now) ∧
      iface.InterfaceOf.poll lm.mem im.mem (recordingDevice driver) tcp udp start.ifaceState timestamp (start.dev, [])
        start.sockets = ok (answer, (out.recorded (rxEntries ++ loopEntries)).toTuple) := by
  obtain ⟨input, mid, changed, swept, prepared, loop, sweep, result, sameIface, sameDev⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  obtain ⟨noFull, answered, more, sends, order, times, asks, refused, looped⟩ := egress_loop_answered loop
  obtain ⟨entries, _, _, _, entered⟩ := poll_before_egress_recorded prepared
  have first := entered []
  rw [List.nil_append] at first
  obtain ⟨frames, trace, _⟩ := poll_before_egress_observes_rx (recordingDevice driver) tcp udp first
  obtain ⟨plain, rx, list, rxOrder⟩ := trace.entries limit
  obtain rfl : entries = rx := list
  have sendOrder : PublicDeviceOrder driver input.state.dev more sends out.dev := sameDev ▸ order
  have state : mid.withSockets out.sockets = out := by cases out; cases sameIface; cases sameDev; rfl
  exact ⟨input, mid, changed, swept, noFull, frames, entries, more, sends, prepared, loop, answered, sweep, result, state,
    refused, plain, rxOrder, sendOrder, asks, times,
    (public_poll_run_iff (recordingDevice driver) tcp udp (start.recorded []) (out.recorded (entries ++ more))
      timestamp answer).2 ⟨input.recorded entries, mid.recorded (entries ++ more), changed, swept, first,
        looped entries, sweep, result, sameIface, congrArg (·, entries ++ more) sameDev⟩⟩

/-- The native `poll`: the receives, from the device of the caller to the one its egress
loop starts from, and then the calls of the loop, each an ask for room at the time of the
poll, up to the device returned. -/
theorem poll_asks {start out : State} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (returned : iface.InterfaceOf.poll lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (limit : Usize) :
    ∃ input frames rxEntries loopEntries loopCalls,
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧
      PublicDeviceOrder driver start.dev rxEntries
        (frames.map (.received input.now limit) ++ [.nothing input.now]) input.state.dev ∧
      PublicDeviceOrder driver input.state.dev loopEntries loopCalls out.dev ∧
      PublicDeviceCall.AsksOnly loopCalls ∧ (∀ call ∈ loopCalls, call.now = input.now) ∧
      iface.InterfaceOf.poll lm.mem im.mem (recordingDevice driver) tcp udp start.ifaceState timestamp (start.dev, [])
        start.sockets = ok (answer, (out.recorded (rxEntries ++ loopEntries)).toTuple) :=
  let ⟨input, _, _, _, _, frames, rx, sent, calls, prepared, _, _, _, _, _, _, rest⟩ := poll_answered returned limit
  ⟨input, frames, rx, sent, calls, prepared, rest⟩

/-- The native `poll_egress`, with its egress loop by what its steps answered. -/
theorem poll_egress_answered {start out : State} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (returned : iface.egress.InterfaceOf.poll_egress lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) :
    ∃ eff timed cfg synced isIp entry mid changed swept noFull entries calls,
      StandaloneEgressRun driver tcp udp timestamp start eff timed cfg synced isIp entry mid changed swept answer
        out ∧
      EgressLoopAnswered driver eff tcp udp isIp false entry mid false changed noFull ∧
      (PublicDeviceCall.NoneRefused calls ↔ noFull = true) ∧
      PublicDeviceOrder driver start.dev entries calls out.dev ∧
      PublicDeviceCall.AsksOnly calls ∧ (∀ call ∈ calls, call.now = eff) ∧
      iface.egress.InterfaceOf.poll_egress lm.mem im.mem (recordingDevice driver) tcp udp start.ifaceState timestamp
        (start.dev, []) start.sockets = ok (answer, (out.recorded entries).toTuple) := by
  obtain ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, run⟩ :=
    (standalone_egress_run_iff driver tcp udp).1 returned
  obtain ⟨noFull, answered, entries, calls, order, times, asks, refused, looped⟩ := egress_loop_answered run.loop
  have same : out.dev = mid.dev := by rw [run.final]
  rw [run.device, ← same] at order
  have again := looped []
  rw [List.nil_append] at again
  refine ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, noFull, entries, calls, run, answered, refused,
    order, asks, times, ?_⟩
  refine (standalone_egress_run_iff (recordingDevice driver) tcp udp (start := start.recorded [])
    (out := out.recorded entries)).2 ⟨eff, timed, cfg, synced, isIp, entry.recorded [], mid.recorded entries, changed,
      swept, ?_⟩
  exact ⟨run.advance, run.routes, run.entered, congrArg (·, []) run.device, run.medium, again, run.sweep, run.answer,
    by rw [run.final]⟩

/-- The native `poll_egress`: every call is an ask for room at the time of the poll. -/
theorem poll_egress_asks {start out : State} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (returned : iface.egress.InterfaceOf.poll_egress lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) :
    ∃ eff timed cfg synced isIp entry mid changed swept entries calls,
      StandaloneEgressRun driver tcp udp timestamp start eff timed cfg synced isIp entry mid changed swept answer
        out ∧
      PublicDeviceOrder driver start.dev entries calls out.dev ∧
      PublicDeviceCall.AsksOnly calls ∧ (∀ call ∈ calls, call.now = eff) ∧
      iface.egress.InterfaceOf.poll_egress lm.mem im.mem (recordingDevice driver) tcp udp start.ifaceState timestamp
        (start.dev, []) start.sockets = ok (answer, (out.recorded entries).toTuple) :=
  let ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, _, entries, calls, run, _, _, rest⟩ :=
    poll_egress_answered returned
  ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, entries, calls, run, rest⟩

/-- The native `poll_ingress_single`: one receive at the time of the poll, of the frame of
its `IngressSingleRun`, released, or of none. It asks for no room. -/
theorem poll_ingress_single_asks {start out : State} {timestamp : fictionet_core.Time}
    {answer : iface.PollIngressSingleResult}
    (returned : iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) (limit : Usize) :
    ∃ eff timed cfg acquiring active ready frame entries,
      IngressSingleRun driver tcp udp timestamp start eff timed cfg acquiring active ready frame answer out ∧
      PublicDeviceOrder driver start.dev entries
        (frame.elim [.nothing eff] fun frame => [.received eff limit frame]) out.dev ∧
      iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem (recordingDevice driver) tcp udp start.ifaceState timestamp
        (start.dev, []) start.sockets = ok (answer, (out.recorded entries).toTuple) := by
  obtain ⟨_, whole, _, _, _, all⟩ := poll_ingress_single_recorded returned
  have again := all []
  rw [List.nil_append] at again
  obtain ⟨_, _, _, _, _, ready', _, native'⟩ :=
    (ingress_single_run_iff (start := start.recorded []) (out := out.recorded whole)).1 again
  obtain ⟨_, _, _, _, _, ready, _, native⟩ := ingress_single_run_iff.1 returned
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native'.advance.symm.trans native.advance)
  have from_ : ready'.dev = (start.dev, []) := native'.device
  obtain rfl := native'.receive.same_frame native.receive (by rw [from_, native.device])
  obtain ⟨entries, list, order⟩ := native'.receive.entries limit
  rw [from_] at list order
  obtain rfl : whole = entries := list
  exact ⟨_, _, _, _, _, _, _, whole, native, order, again⟩

#print axioms poll_asks
#print axioms poll_egress_asks
#print axioms poll_ingress_single_asks

end StackGlue.Poll

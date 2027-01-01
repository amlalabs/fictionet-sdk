import StackProofs.Effect.Iface.ImplNow
import StackProofs.Top.Accept.DeviceShown
import StackProofs.Top.Glue.PollEgressLowerReadiness
import StackProofs.Top.Glue.PollNetTraceIpBeforeRan
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollNetTraceReached

/-! # The whole-stack statement, `StepOf.device`: the clock a poll asks the device with is the one it leaves

`advance_time` answers the clock it wrote, the poll asks the device with that answer, and nothing
after it in the same poll writes the interface's clock. So the clock the interface shows after a
poll (`StepOf.device` reads it there) is the one of its device calls, and the device part of
`StepOf` holds of what the run took and wrote.

A step is not fixed by the call: `Sends` has the lengths the stack asked for, and two runs of
lengths can leave the same device. The theorems here give the step of the run the trace theorem
recorded (`PublicCall.DeviceCalls`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

open StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

/-- After `advance_time` and the configure the interface owes, the clock is the one answered. -/
theorem entry_clock {before timed cfg : ifaceOn! lm im} {timestamp eff : fictionet_core.Time}
    (ready : LowerStackReady before.stack)
    (advance : iface.InterfaceOf.advance_time lm.mem im.mem before timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due lm.mem im.mem timed else ok timed) = ok cfg) :
    LowerStackReady cfg.stack ∧ cfg.now = eff := by
  obtain ⟨timedReady, -, timedNow⟩ := advance_time_keeps_ready advance ready
  split at routes
  · obtain ⟨cfgReady, -, same⟩ := routes_due_keeps_ready routes timedReady
    exact ⟨cfgReady, same.trans timedNow⟩
  · obtain rfl := Library.ok_inj routes
    exact ⟨timedReady, timedNow⟩

/-- **`poll`.** -/
theorem poll_clock {p : PublicProfile} {start out : p.State} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    {input : PollEgressInput p.link p.ip p.D p.TM p.UM p.TE p.UE p.B p.G p.C p.O p.U p.P p.Rows p.Addr}
    (ready : LowerStackReady start.ifaceState.stack)
    (run : iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple))
    (began : pollBeforeEgress p.driver p.tcp p.udp start timestamp = ok input) :
    out.ifaceState.now = input.now := by
  obtain ⟨input', mid, _, _, before, loop, _, _, last, _⟩ :=
    (public_poll_run_iff p.driver p.tcp p.udp start out timestamp answer).mp run
  obtain rfl : input' = input := Library.ok_inj (before.symm.trans began)
  obtain ⟨eff, timed, cfg, acquiring, first, _, advance, owed, -, receive, -⟩ := poll_before_egress_steps began
  obtain ⟨cfgReady, cfgNow⟩ := entry_clock ready advance owed
  have received : LowerStackReady input'.state.ifaceState.stack ∧ input'.state.ifaceState.now = cfg.now ∧
      input'.now = eff := by
    cases receive with
    | regular medium firstPull first_ ran taken pulled pull_ =>
      obtain ⟨r1, -, n1⟩ := pull_phase_keeps_ready p.tcp p.udp firstPull cfgReady
      obtain ⟨r2, -, n2⟩ := receive_frames_keeps_ready _ _ p.driver p.tcp p.udp ran r1
      obtain ⟨r3, -, n3⟩ := pull_phase_keeps_ready p.tcp p.udp pulled r2
      exact ⟨r3, n3.trans (n2.trans n1), rfl⟩
    | acquiring firstPull first_ prepare enter ran taken leave lastPull last_ medium =>
      obtain ⟨r1, -, n1⟩ := pull_phase_keeps_ready p.tcp p.udp firstPull cfgReady
      obtain ⟨r2, -⟩ := set_acquiring4_keeps_ready enter r1
      obtain ⟨r3, -, n3⟩ := receive_frames_keeps_ready _ _ p.driver p.tcp p.udp ran r2
      obtain ⟨r4, -⟩ := set_acquiring4_keeps_ready leave r3
      obtain ⟨r5, -, n5⟩ := pull_phase_keeps_ready p.tcp p.udp lastPull r4
      exact ⟨r5, n5.trans (n3.trans n1), rfl⟩
  obtain ⟨-, kept, -⟩ := egress_loop_keeps_ready loop received.1
  rw [← last, kept, received.2.1, cfgNow, received.2.2]

/-- **`poll_egress`.** -/
theorem poll_egress_clock {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {start out : State} {timestamp eff : fictionet_core.Time}
    {timed : ifaceOn! lm im} {answer : iface.PollResult}
    (ready : LowerStackReady start.ifaceState.stack)
    (run : iface.egress.InterfaceOf.poll_egress lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple))
    (advanced : iface.InterfaceOf.advance_time lm.mem im.mem start.ifaceState timestamp = ok (eff, timed)) :
    out.ifaceState.now = eff := by
  obtain ⟨eff', timed', cfg, synced, isIp, entry, mid, changed, swept, native⟩ :=
    (standalone_egress_run_iff driver tcp udp).mp run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.advance.symm.trans advanced)
  obtain ⟨cfgReady, cfgNow⟩ := entry_clock ready native.advance native.routes
  have entered : LowerStackReady entry.ifaceState.stack ∧ entry.ifaceState.now = cfg.now := by
    cases native.entered with
    | matched _ pull => obtain ⟨r, -, n⟩ := pull_phase_keeps_ready tcp udp pull cfgReady; exact ⟨r, n⟩
    | regular _ _ _ pull => obtain ⟨r, -, n⟩ := pull_phase_keeps_ready tcp udp pull cfgReady; exact ⟨r, n⟩
    | acquiring _ _ _ _ _ pull _ => obtain ⟨r, -, n⟩ := pull_phase_keeps_ready tcp udp pull cfgReady; exact ⟨r, n⟩
  obtain ⟨-, kept, -⟩ := egress_loop_keeps_ready native.loop entered.1
  rw [native.final]
  show mid.ifaceState.now = _
  rw [kept, entered.2, cfgNow]

/-- The mark a frame is taken under, set or left as it was. -/
theorem marked_ready {st st' : stackOn! lm im} {acquiring active : Bool}
    (ran : (if acquiring then Stack.set_acquiring4 lm.mem im.mem st active else ok st) = ok st')
    (ready : LowerStackReady st) : LowerStackReady st' := by
  split at ran
  · exact (set_acquiring4_keeps_ready ran ready).1
  · obtain rfl := Library.ok_inj ran
    exact ready

/-- **`poll_ingress_single`.** -/
theorem poll_one_clock {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {start out : State} {timestamp eff : fictionet_core.Time}
    {timed : ifaceOn! lm im} {answer : iface.PollIngressSingleResult}
    (ready : LowerStackReady start.ifaceState.stack)
    (run : iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple))
    (advanced : iface.InterfaceOf.advance_time lm.mem im.mem start.ifaceState timestamp = ok (eff, timed)) :
    out.ifaceState.now = eff := by
  obtain ⟨eff', timed', cfg, acquiring, active, prepared, frame, native⟩ := ingress_single_run_iff.mp run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.advance.symm.trans advanced)
  obtain ⟨cfgReady, cfgNow⟩ := entry_clock ready native.advance native.routes
  have entered : LowerStackReady prepared.ifaceState.stack ∧ prepared.ifaceState.now = cfg.now := by
    cases native.entry with
    | matched _ pull => obtain ⟨r, -, n⟩ := pull_phase_keeps_ready tcp udp pull cfgReady; exact ⟨r, n⟩
    | regular _ _ _ pull => obtain ⟨r, -, n⟩ := pull_phase_keeps_ready tcp udp pull cfgReady; exact ⟨r, n⟩
    | acquiring _ _ _ pull _ => obtain ⟨r, -, n⟩ := pull_phase_keeps_ready tcp udp pull cfgReady; exact ⟨r, n⟩
  have taken : out.ifaceState.now = prepared.ifaceState.now := by
    cases native.receive with
    | empty _ => rfl
    | frame _ _ enter deliver leave _ pull _ _ =>
      have r1 := marked_ready enter entered.1
      obtain ⟨r2, -⟩ := deliver_frame_keeps_ready (socketUpper tcp udp) deliver r1
      have r3 := marked_ready leave r2
      exact (pull_phase_keeps_ready tcp udp pull r3).2.2
  rw [taken, entered.2, cfgNow]

/-- The device part of `StepOf`, for the step of a poll's own run: the clock the interface shows
after the call, with what the run took from the device and gave it. `events` are the device
calls the trace theorem holds for the call (`PublicCall.Valid.device`). -/
theorem poll_device_shown {p : PublicProfile} {before next : p.State} {m : PublicModel p}
    {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    {ran : iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, next.toTuple)}
    {events : List (PublicDeviceEvent p.D)}
    (reached : PublicReached p before m)
    (calls : (PublicCall.poll (p := p) (before := before) timestamp answer next ran).DeviceCalls events) :
    ∃ (rx : List (Slice U8)) (tx : List (DeviceTransmitFrame p.D)) (refused : List Nat),
      events = rx.map .received ++ tx.map .transmitted ∧
      ∃ clock, iface.InterfaceOf.impl.now p.link.mem p.ip.mem next.ifaceState = ok clock ∧
        OnTheDevice (PublicCall.poll (p := p) (before := before) timestamp answer next ran) clock
          (rx.map (·.val)) refused (tx.map (·.operation.emitted.val)) := by
  obtain ⟨input, rx, tx, refused, began, shown, device⟩ := poll_on_the_device calls
  refine ⟨rx, tx, refused, shown, next.ifaceState.now, StackEffect.impl_now_eq _, ?_⟩
  rw [poll_clock reached.lower.ready ran began]
  exact device

theorem poll_egress_device_shown {p : PublicProfile} {before next : p.State} {m : PublicModel p}
    {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    {ran : iface.egress.InterfaceOf.poll_egress p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)}
    {events : List (PublicDeviceEvent p.D)}
    (reached : PublicReached p before m)
    (calls : (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran).DeviceCalls events) :
    ∃ (tx : List (DeviceTransmitFrame p.D)) (refused : List Nat),
      events = tx.map .transmitted ∧
      ∃ clock, iface.InterfaceOf.impl.now p.link.mem p.ip.mem next.ifaceState = ok clock ∧
        OnTheDevice (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran) clock
          [] refused (tx.map (·.operation.emitted.val)) := by
  obtain ⟨eff, timed, tx, refused, advanced, shown, device⟩ := poll_egress_on_the_device calls
  refine ⟨tx, refused, shown, next.ifaceState.now, StackEffect.impl_now_eq _, ?_⟩
  rw [poll_egress_clock reached.lower.ready ran advanced]
  exact device

theorem poll_one_device_shown {p : PublicProfile} {before next : p.State} {m : PublicModel p}
    {timestamp : fictionet_core.Time} {answer : iface.PollIngressSingleResult}
    {ran : iface.ingress.InterfaceOf.poll_ingress_single p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp
      before.dev before.sockets = ok (answer, next.toTuple)}
    {events : List (PublicDeviceEvent p.D)}
    (reached : PublicReached p before m)
    (calls : (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran).DeviceCalls
      events) :
    ∃ (frame : Option (Slice U8)), events = frame.toList.map .received ∧
      ∃ clock, iface.InterfaceOf.impl.now p.link.mem p.ip.mem next.ifaceState = ok clock ∧
        OnTheDevice (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran) clock
          (frame.toList.map (·.val)) [] [] := by
  obtain ⟨eff, timed, frame, advanced, shown, device⟩ := poll_one_on_the_device calls
  refine ⟨frame, shown, next.ifaceState.now, StackEffect.impl_now_eq _, ?_⟩
  rw [poll_one_clock reached.lower.ready ran advanced]
  exact device

#print axioms poll_device_shown
#print axioms poll_egress_device_shown
#print axioms poll_one_device_shown

end StackAccept

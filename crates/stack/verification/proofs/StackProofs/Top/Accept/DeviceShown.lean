import StackProofs.Acceptance.ProgramCall
import StackProofs.Top.Glue.PollNetTraceReplay

/-! # The whole-stack statement, `StepOf.device`: what the device saw of a poll is what its run took and wrote

The text reads a call on the device with `Receives` and `Sends` (Acceptance/Device.lean,
`OnTheDevice`); the trace theorem holds the same run as `RxDeviceTrace` and `TxGrantTrace`
(`PublicCall.DeviceCalls`). This file reads the one as the other, for each of the three polls: the
frames read are the frames of the run, the frames written are the octets its writes emitted, and
a length is refused where the run was lent no room or too little.

The clock is the one the run asked the device with (`input.now`, `eff`). That the interface shows
that clock after the call (`StepOf.device` reads it there) is NOT proved here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {D : Type} {driver : device.Device D} {now : fictionet_core.Time}

/-- The frames a run received and released are frames the device gave, one after the other. -/
theorem receives_of_trace {dev after : D} {frames : List (Slice U8)}
    (trace : RxDeviceTrace driver now dev frames after) :
    Receives driver now dev (frames.map (·.val)) after := by
  induction trace with
  | none asked => exact .none asked
  | frame asked released _ ih => exact .frame asked released ih

/-- The writes of a run are frames the stack sent in room the device lent; where the device lent
none or too little, the length is refused. -/
theorem sends_of_trace {dev after : D} {ops : List (GrantFrameOp D)}
    (trace : TxGrantTrace driver now dev ops after) :
    ∃ refused, Sends driver now dev refused (ops.map (·.emitted.val)) after := by
  induction trace with
  | nil dev => exact ⟨[], .nothing dev⟩
  | @denied dev done len raw back frames asked unavailable _ ih =>
    obtain ⟨refused, rest⟩ := ih
    refine ⟨len.val :: refused, .refused asked ?_ rest⟩
    intro buf lent
    rcases unavailable with none_ | ⟨buf', some_, less⟩
    · rw [none_] at lent; cases lent
    · rw [some_] at lent; cases lent; exact less
  | @sent dev done taken len buf emitted written back frames asked enough long writeback gave _ ih =>
    obtain ⟨refused, rest⟩ := ih
    have fit : emitted.length ≤ buf.length := by scalar_tac
    have same : emitted.length = len.val := by scalar_tac
    refine ⟨refused, .sent asked enough long ?_ gave rest⟩
    rw [writeback, grantWriteback_val fit, same]

/-- `poll`: it reads all the device has, then writes. -/
theorem poll_on_the_device {p : PublicProfile} {before next : p.State} {timestamp : fictionet_core.Time}
    {answer : iface.PollResult}
    {ran : iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, next.toTuple)}
    {events : List (PublicDeviceEvent p.D)}
    (calls : (PublicCall.poll (p := p) (before := before) timestamp answer next ran).DeviceCalls events) :
    ∃ (input : _) (rx : List (Slice U8)) (tx : List (DeviceTransmitFrame p.D)) (refused : _), pollBeforeEgress p.driver p.tcp p.udp before timestamp = ok input ∧
      events = rx.map .received ++ tx.map .transmitted ∧
      OnTheDevice (PublicCall.poll (p := p) (before := before) timestamp answer next ran) input.now
        (rx.map (·.val)) refused (tx.map (·.operation.emitted.val)) := by
  obtain ⟨input, frames, writes, began, taken, written, shown⟩ := calls
  obtain ⟨refused, sends⟩ := sends_of_trace written
  rw [List.map_map] at sends
  exact ⟨input, frames, writes, refused, began, shown, input.state.dev, receives_of_trace taken, sends⟩

/-- `poll_egress`: it reads nothing, and writes. -/
theorem poll_egress_on_the_device {p : PublicProfile} {before next : p.State} {timestamp : fictionet_core.Time}
    {answer : iface.PollResult}
    {ran : iface.egress.InterfaceOf.poll_egress p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)}
    {events : List (PublicDeviceEvent p.D)}
    (calls : (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran).DeviceCalls events) :
    ∃ (eff : _) (timed : _) (tx : List (DeviceTransmitFrame p.D)) (refused : _), iface.InterfaceOf.advance_time p.link.mem p.ip.mem before.ifaceState timestamp = ok (eff, timed) ∧
      events = tx.map .transmitted ∧
      OnTheDevice (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran) eff
        [] refused (tx.map (·.operation.emitted.val)) := by
  obtain ⟨eff, timed, writes, advanced, written, shown⟩ := calls
  obtain ⟨refused, sends⟩ := sends_of_trace written
  rw [List.map_map] at sends
  exact ⟨eff, timed, writes, refused, advanced, shown, rfl, sends⟩

/-- `poll_ingress_single`: it reads one frame or none, and writes nothing. -/
theorem poll_one_on_the_device {p : PublicProfile} {before next : p.State} {timestamp : fictionet_core.Time}
    {answer : iface.PollIngressSingleResult}
    {ran : iface.ingress.InterfaceOf.poll_ingress_single p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp
      before.dev before.sockets = ok (answer, next.toTuple)}
    {events : List (PublicDeviceEvent p.D)}
    (calls : (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran).DeviceCalls
      events) :
    ∃ (eff : _) (timed : _) (frame : Option (Slice U8)), iface.InterfaceOf.advance_time p.link.mem p.ip.mem before.ifaceState timestamp = ok (eff, timed) ∧
      events = frame.toList.map .received ∧
      OnTheDevice (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran) eff
        (frame.toList.map (·.val)) [] [] := by
  obtain ⟨eff, timed, cfg, acquiring, active, ready, frame, run, shown⟩ := calls
  refine ⟨eff, timed, frame, run.advance, shown, rfl, rfl, ?_⟩
  have device := run.device
  cases run.receive with
  | empty receive => exact .inl ⟨device ▸ receive, rfl⟩
  | frame receive _ _ _ _ release _ _ _ => exact .inr ⟨_, _, device ▸ receive, release, rfl⟩

#print axioms poll_on_the_device
#print axioms poll_egress_on_the_device
#print axioms poll_one_on_the_device

end StackAccept

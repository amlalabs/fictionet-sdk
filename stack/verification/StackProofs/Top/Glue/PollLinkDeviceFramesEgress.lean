import StackProofs.Top.Glue.PollLinkDeviceFramesSend
import StackProofs.Top.Glue.PollEgressPhase

/-! # Device-sensitive Link history through actual native egress loops

Each frame receipt grows the same Link history that results from running the
concrete scheduler. Non-transmitting native calls can advance the reached
invariant without adding device frames.
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

/-- The reached invariant reads the original Link history plus precisely the
suffix produced by the actual device execution. -/
def EgressLinkDeviceReached
    (driver : device.Device D) (now : time.Instant)
    (live : State → List PollLinkEv → Prop) (start out : State) (history : List PollLinkEv) : Prop :=
  ∃ added frames, live out (history ++ added) ∧
    LinkDeviceTransmitTrace driver now start.dev out.dev added frames

variable {live : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → List PollLinkEv → Prop}

theorem EgressLinkDeviceReached.then
    {start middle out : State} {history : List PollLinkEv}
    (first : EgressLinkDeviceReached driver now live start middle history)
    (next : ∀ h, live middle h → EgressLinkDeviceReached driver now live middle out h) :
    EgressLinkDeviceReached driver now live start out history := by
  obtain ⟨firstEvents, firstFrames, atMiddle, firstTrace⟩ := first
  obtain ⟨nextEvents, nextFrames, atOut, nextTrace⟩ := next _ atMiddle
  exact ⟨firstEvents ++ nextEvents, firstFrames ++ nextFrames,
    by simpa only [List.append_assoc] using atOut, firstTrace.append nextTrace⟩

theorem EgressLinkDeviceReached.withoutFrames
    {start out : State} {history : List PollLinkEv}
    (sameDev : out.dev = start.dev) (atOut : live out history) :
    EgressLinkDeviceReached driver now live start out history :=
  ⟨[], [], by simpa using atOut, by rw [sameDev]; exact ⟨.nil _, rfl⟩⟩

/-- A single lower transition updates the interface stack and device and
keeps its exact socket set. The per-step receipt can be supplied by any
checked native Link/IP replay with the same output. -/
def EgressLowerLinkDeviceStep
    (driver : device.Device D) (now : time.Instant) (live : State → List PollLinkEv → Prop) : Prop :=
  ∀ {base : iface.InterfaceOf R MB} {before after : Stack R MB}
    {dev dev' : D} {set : Sockets} {went : iface.Went} {history : List PollLinkEv},
    iface.egress.InterfaceOf.lower_step driver before now dev = ok (went, after, dev') →
    live ⟨{base with stack := before}, dev, set⟩ history →
    EgressLinkDeviceReached driver now live
      ⟨{base with stack := before}, dev, set⟩ ⟨{base with stack := after}, dev', set⟩ history

/-- The actual lower drain concatenates all denied and granted device leases
alongside the same Link crossing suffix. -/
theorem lowerDrain_link_device_reached
    (step : EgressLowerLinkDeviceStep driver now live)
    {base : iface.InterfaceOf R MB} {before after : Stack R MB}
    {dev dev' : D} {set : Sockets} {prior continues changed : Bool} {history : List PollLinkEv}
    (run : LowerDrain driver now before dev prior after dev' continues changed)
    (initial : live ⟨{base with stack := before}, dev, set⟩ history) :
    EgressLinkDeviceReached driver now live
      ⟨{base with stack := before}, dev, set⟩ ⟨{base with stack := after}, dev', set⟩ history := by
  induction run generalizing history with
  | idle returned | retry returned | blocked returned => exact step returned initial
  | sent returned rest ih =>
    exact (step (base := base) returned initial).then fun _ middleLive => ih middleLive

/-- Exact local correspondence for the egress scheduler. The round law is
used only at successful native equations, and may be assembled from reached
lower, transport and UDP pull receipts. -/
structure EgressLinkDeviceLaws
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty : Bool) (live : State → List PollLinkEv → Prop) : Prop where
  lower : EgressLowerLinkDeviceStep driver now live
  /-- The reassemblies past their deadline end when the device refuses a frame of the drain. -/
  expire : ∀ {start : State} {ip : StackEffect.StackIp R MB} {history : List PollLinkEv},
    fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) start.ifaceState.stack.ip start.ifaceState.stack.last_now = ok ip →
    live start history → live (start.withIp ip) history
  round : ∀ idle {start : State} {prior : Bool} {result : EgressAdvance State} {history : List PollLinkEv},
    egressRound isIp udpEmpty idle driver now tcp udp start prior = ok result →
    live start history →
    match result with
    | .next next _ => EgressLinkDeviceReached driver now live start next history
    | .stop out _ _ => EgressLinkDeviceReached driver now live start out history
  pull : ∀ {start : State} {set : Sockets} {history : List PollLinkEv},
    udpPulled udp start = ok set → live start history →
    live {start with sockets := set} history
  textWaits : ∀ {history : List PollLinkEv}, TextWaitsKept tcp (live · history)
  sweep : ∀ {start : State} {set : Sockets} {swept : Bool} {history : List PollLinkEv},
    sockets.upper.SocketSet.finish_egress_poll tcp udp start.sockets = ok (swept, set) →
    live start history → live {start with sockets := set} history

variable (laws : EgressLinkDeviceLaws (R := R) (MB := MB) driver now tcp udp isIp udpEmpty live)
include laws

theorem until_run_link_device_reached
    {start out : State} {prior changed : Bool} {ended : EgressEnd} {history : List PollLinkEv}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp)
      start prior out changed ended)
    (initial : live start history) :
    EgressLinkDeviceReached driver now live start out history := by
  induction run generalizing history with
  | stop done => exact laws.round tcpIdle done initial
  | next advanced _ ih =>
    have reached := laws.round tcpIdle advanced initial
    exact reached.then fun _ middleLive => ih middleLive

theorem until_blocked_link_device_reached
    {start out : State} {prior changed resume : Bool} {history : List PollLinkEv}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start prior out changed resume)
    (initial : live start history) :
    EgressLinkDeviceReached driver now live start out history := by
  refine run.keeps (fun run => ?_) fun called reached => reached.then fun _ live =>
    .withoutFrames rfl (laws.textWaits called live)
  cases run with
  | full lower ended =>
    exact (lowerDrain_link_device_reached laws.lower lower (base := start.ifaceState) initial).then fun _ lowerLive =>
      EgressLinkDeviceReached.withoutFrames rfl (laws.expire ended lowerLive)
  | ready lower turns =>
    have first := lowerDrain_link_device_reached laws.lower lower (base := start.ifaceState) initial
    exact first.then fun _ lowerLive => until_run_link_device_reached laws turns lowerLive

theorem resume_run_link_device_reached
    {start out : State} {history : List PollLinkEv}
    (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle start out)
    (initial : live start history) :
    EgressLinkDeviceReached driver now live start out history := by
  induction run generalizing history with
  | @stop start finish set changed pulled phase =>
    have afterPull := laws.pull pulled initial
    have reached := until_blocked_link_device_reached laws
      (egress_phase_to_run (start := {start with sockets := set}) phase) afterPull
    exact reached
  | @again start middle finish set changed pulled phase rest ih =>
    have first := until_blocked_link_device_reached laws
      (egress_phase_to_run (start := {start with sockets := set}) phase) (laws.pull pulled initial)
    exact first.then fun _ middleLive => ih middleLive

/-- The actual scheduler's device trace is ordered by its selected turns and
all its native lower and resume transitions. -/
theorem egress_loop_link_device_reached
    {start out : State} {prior changed : Bool} {history : List PollLinkEv}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out prior changed)
    (initial : live start history) :
    EgressLinkDeviceReached driver now live start out history := by
  obtain ⟨idle, middle, resume, _, phase, rest⟩ := run
  have first := until_blocked_link_device_reached laws phase initial
  cases resume with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at rest
    subst rest
    exact first
  | true =>
    simp only [↓reduceIte] at rest
    exact first.then fun _ middleLive => resume_run_link_device_reached laws rest middleLive

/-- Obtain the full transmitted frames at the literal finished frame-cycle
return and the matching reached Link suffix. -/
theorem finish_frame_cycle_link_device_reached
    {start out : State} {received : Bool} {answer : iface.PollResult} {history : List PollLinkEv}
    (run : iface.InterfaceOf.finish_frame_cycle isIp driver tcp udp
      start.ifaceState now start.dev start.sockets received udpEmpty = ok (answer, out.toTuple))
    (initial : live start history) :
    EgressLinkDeviceReached driver now live start out history := by
  obtain ⟨mid, _, _, egress, sweep, _, ifaceEq, devEq⟩ := finish_frame_cycle_iff.mp run
  obtain ⟨added, frames, midLive, trace⟩ := egress_loop_link_device_reached laws egress initial
  have finalLive := laws.sweep sweep midLive
  have outEq : {mid with sockets := out.sockets} = out := by
    cases out
    simp only [EgressState.mk.injEq]
    exact ⟨ifaceEq, devEq, trivial⟩
  rw [outEq] at finalLive
  exact ⟨added, frames, finalLive, devEq ▸ trace⟩

#print axioms EgressLinkDeviceReached.then
#print axioms lowerDrain_link_device_reached
#print axioms until_run_link_device_reached
#print axioms until_blocked_link_device_reached
#print axioms resume_run_link_device_reached
#print axioms egress_loop_link_device_reached
#print axioms finish_frame_cycle_link_device_reached

end StackGlue.Poll

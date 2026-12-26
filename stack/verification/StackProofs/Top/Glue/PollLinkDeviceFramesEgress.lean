import StackProofs.Top.Glue.PollLinkDeviceFramesSend
import StackProofs.Top.Glue.PollEgressPhase

/-! # Link's history and the device's frames through a step of the egress

Each frame receipt grows the same Link history that results from the step. Calls that send nothing
can advance the reached invariant without adding device frames. -/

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

#print axioms EgressLinkDeviceReached.then
#print axioms lowerDrain_link_device_reached

end StackGlue.Poll

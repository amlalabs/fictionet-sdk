import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingResumeFinish
import StackProofs.Top.Glue.PollLinkDeviceFramesEgress

/-! # One Link and device history through the egress loop while cold wildcards wait

`live` describes a state together with the Link history that reached it, and
`turn` is what a transport turn needs besides. A continuing lower drain gives
`turn`, and so does a round after which the scheduler goes on. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Seen" => ColdWildcardResolvingSeen R MB D TM UM TE UE B G C O U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {ready turnReady : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}
variable {Round : Bool → EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Bool → ColdWildcardResolvingHistory →
  EgressAdvance (EgressState R MB D TM UM TE UE B G C O U P Rows Addr) → ColdWildcardResolvingHistory → List Ab → Prop}
variable {Pull : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → ColdWildcardResolvingHistory →
  sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → ColdWildcardResolvingHistory → List Ab → Prop}

variable {live turn : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → List PollLinkEv → Prop}

/-- `s` was reached from `origin` with the Link history `links`, the events since,
and the device writes that match them. -/
local notation "Linked" => fun (live : State → List PollLinkEv → Prop) (origin : State) (links : List PollLinkEv)
  (s : State) => EgressLinkDeviceReached driver now live origin s links

/-- Keep the physical device trace and the indexed native call list of the
same frame cycle, including the sweep and the final UDP history. Each call's
reports occur in the list at that call's reached input and output. -/
theorem coldWildcardResolving_finish_frame_cycle_link_device_calls
    {start out : State} {links : List PollLinkEv}
    (laws : ColdWildcardResolvingResumeLaws driver now tcp udp isIp udpEmpty c₀ facts₀ n (Linked live start links)
      (Linked (fun s h => live s h ∧ turn s h) start links) Round Pull)
    {received : Bool} {answer : iface.PollResult}
    (returned : iface.InterfaceOf.finish_frame_cycle isIp driver tcp udp
      start.ifaceState now start.dev start.sockets received udpEmpty = ok (answer, out.toTuple))
    {history : ColdWildcardResolvingHistory}
    (startLive : live start links) (initial : history.At udp c₀ facts₀ n start.sockets) :
    ∃ mid changed swept idle calls final added frames,
      EgressLoopRun driver now tcp udp isIp udpEmpty start mid received changed ∧
      EgressQueueChoice tcp start udpEmpty idle ∧
      ColdWildcardResolvingCalls driver now tcp udp isIp udpEmpty idle c₀ facts₀ n (Linked live start links)
        (Linked (fun s h => live s h ∧ turn s h) start links) Round Pull
        (.drain received) start history calls .ended mid final ∧
      sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets) ∧
      EgressPollSwept tcp mid.sockets swept out.sockets ∧
      answer = (if changed || swept then .SocketStateChanged else .None) ∧
      out = { mid with sockets := { mid.sockets with tcp := out.sockets.tcp, arrived_changed := false } } ∧
      live out (links ++ added) ∧
      LinkDeviceTransmitTrace driver now start.dev out.dev added frames ∧
      final.At udp c₀ facts₀ n out.sockets ∧ history.Reaches udp c₀ facts₀ n out.sockets := by
  obtain ⟨mid, changed, swept, idle, calls, final, run, choice, callsRan, _, _, finish, sweep,
    result, returnedState, ⟨added, frames, outLive, device⟩, finalAt, reaches⟩ :=
    coldWildcardResolving_finish_frame_cycle laws returned (.withoutFrames rfl startLive) initial
  exact ⟨mid, changed, swept, idle, calls, final, added, frames, run, choice, callsRan,
    finish, sweep, result, returnedState, outLive, device, finalAt, reaches⟩

/-- The frame cycle from `start` with the Link history `links`. The device writes
are the ones of the events added to it, and the sweep adds none. -/
theorem coldWildcardResolving_finish_frame_cycle_link_device
    {start out : State} {links : List PollLinkEv}
    (laws : ColdWildcardResolvingResumeLaws driver now tcp udp isIp udpEmpty c₀ facts₀ n (Linked live start links)
      (Linked (fun s h => live s h ∧ turn s h) start links) Round Pull)
    {received : Bool} {answer : iface.PollResult}
    (returned : iface.InterfaceOf.finish_frame_cycle isIp driver tcp udp
      start.ifaceState now start.dev start.sockets received udpEmpty = ok (answer, out.toTuple))
    {history : ColdWildcardResolvingHistory}
    (startLive : live start links) (initial : history.At udp c₀ facts₀ n start.sockets) :
    ∃ added frames, live out (links ++ added) ∧
      LinkDeviceTransmitTrace driver now start.dev out.dev added frames ∧ history.Reaches udp c₀ facts₀ n out.sockets := by
  obtain ⟨_, _, _, _, _, _, added, frames, _, _, _, _, _, _, _, outLive, device, _, reaches⟩ :=
    coldWildcardResolving_finish_frame_cycle_link_device_calls laws returned startLive initial
  exact ⟨added, frames, outLive, device, reaches⟩

#print axioms coldWildcardResolving_finish_frame_cycle_link_device_calls
#print axioms coldWildcardResolving_finish_frame_cycle_link_device

end StackGlue.Poll

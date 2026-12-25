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

/-- The laws of the loop from the Link and device receipts of its native calls.
`round` and `pull` are the ones given for the same two conditions. -/
theorem ColdWildcardResolvingResumeLaws.of_link_device {origin : State} {links : List PollLinkEv}
    (drain : ∀ {start : State} {stack : Stack R MB} {dev : D} {before continues changed : Bool} {h : List PollLinkEv},
      LowerDrain driver now start.ifaceState.stack start.dev before stack dev continues changed → live start h →
      EgressLinkDeviceReached driver now (fun s h => live s h ∧ (continues = true → turn s h)) start
        { start with ifaceState := { start.ifaceState with stack }, dev } h)
    (expire : ∀ {start : State} {ip : StackEffect.StackIp R MB} {h : List PollLinkEv},
      fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) start.ifaceState.stack.ip start.ifaceState.stack.last_now = ok ip →
      live start h → live (start.withIp ip) h)
    (textWaits : ∀ {h : List PollLinkEv}, TextWaitsKept tcp (live · h))
    (sweep : ∀ {start : State} {set : Sockets} {swept : Bool} {h : List PollLinkEv},
      sockets.upper.SocketSet.finish_egress_poll tcp udp start.sockets = ok (swept, set) → live start h →
      live { start with sockets := set } h)
    (round : ∀ idle {start : State} {before : Bool} {result : EgressAdvance State}
        {history : ColdWildcardResolvingHistory},
      egressRound isIp udpEmpty idle driver now tcp udp start before = ok result →
      Linked live origin links start → Linked (fun s h => live s h ∧ turn s h) origin links start →
      history.At udp c₀ facts₀ n start.sockets →
      ∃ final reports, Round idle start before history result final reports ∧
        (match result with
          | .next mid _ => Linked live origin links mid ∧ Linked (fun s h => live s h ∧ turn s h) origin links mid ∧
              final.At udp c₀ facts₀ n mid.sockets
          | .stop out _ _ => Linked live origin links out ∧ final.At udp c₀ facts₀ n out.sockets) ∧
        ∃ added lookupAdded, final.base.events = history.base.events.append added ∧
          final.log = history.log ++ lookupAdded)
    (pull : ∀ {start : State} {set : Sockets} {history : ColdWildcardResolvingHistory},
      udpPulled udp start = ok set → Linked live origin links start → history.At udp c₀ facts₀ n start.sockets →
      ∃ final reports, Pull start history set final reports ∧ Linked live origin links { start with sockets := set } ∧
        final.At udp c₀ facts₀ n set ∧
        ∃ added lookupAdded, final.base.events = history.base.events.append added ∧
          final.log = history.log ++ lookupAdded) :
    ColdWildcardResolvingResumeLaws driver now tcp udp isIp udpEmpty c₀ facts₀ n (Linked live origin links)
      (Linked (fun s h => live s h ∧ turn s h) origin links) Round Pull := by
  refine ⟨fun run reached => ?_, fun ended reached => ?_, round, pull, fun called reached => reached.then fun _ live =>
    .withoutFrames rfl (textWaits called live), fun run reached => ?_⟩
  · obtain ⟨added, frames, startLive, device⟩ := reached
    obtain ⟨more, moreFrames, ⟨outLive, outTurn⟩, rest⟩ := drain run startLive
    rw [List.append_assoc] at outLive outTurn
    exact ⟨⟨_, _, outLive, device.append rest⟩, fun goes => ⟨_, _, ⟨outLive, outTurn goes⟩, device.append rest⟩⟩
  · obtain ⟨added, frames, startLive, device⟩ := reached
    exact ⟨added, frames, expire ended startLive, device⟩
  · obtain ⟨added, frames, startLive, device⟩ := reached
    exact ⟨added, frames, sweep run startLive, device⟩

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

#print axioms ColdWildcardResolvingResumeLaws.of_link_device
#print axioms coldWildcardResolving_finish_frame_cycle_link_device_calls
#print axioms coldWildcardResolving_finish_frame_cycle_link_device

end StackGlue.Poll

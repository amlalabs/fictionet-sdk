import StackProofs.Top.Glue.PollLinkDeviceFramesEgressSchedule
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn

/-! # Ordered Link and device evidence through native transport turns -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSockets" => sockets.tcp.TcpSockets TM TE B G C O

/-- Exact native transport step receipts. TCP's wake and completion calls
only write back TCP and preserve the Link suffix and device. -/
structure EgressTransportLinkDeviceLaws
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (live : State → List PollLinkEv → Prop) : Prop where
  tcpStep : ∀ {start : State} {s' : iface.InterfaceOf R MB} {dev' : D}
    {set' : Sockets} {went : iface.Went} {history : List PollLinkEv},
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets =
      ok (went, s', dev', set') →
    live start history → EgressLinkDeviceReached driver now live start ⟨s', dev', set'⟩ history
  udpStep : ∀ {start : State} {s' : iface.InterfaceOf R MB} {dev' : D}
    {set' : Sockets} {went : iface.Went} {history : List PollLinkEv},
    iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets =
      ok (went, s', dev', set') →
    live start history → EgressLinkDeviceReached driver now live start ⟨s', dev', set'⟩ history
  tcpWake : ∀ {start : State} {wake : U64} {history : List PollLinkEv},
    fictionet_layer_tcp.Tcp.single_row_idle_wake tcp.fictionet_layer_tcpmemoryMemoryInst
      start.sockets.tcp.host = ok wake →
    wake ≠ 0#u64 → live start history →
    live {start with sockets := {start.sockets with tcp := {start.sockets.tcp with due_at := wake}}}
      history
  tcpDone : ∀ {start : State} {after : TcpSockets} {active : Bool} {history : List PollLinkEv},
    sockets.tcp.TcpSockets.egress_done tcp start.sockets.tcp active = ok after →
    live start history → live {start with sockets := {start.sockets with tcp := after}} history

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp : Bool}
variable {live : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → List PollLinkEv → Prop}

theorem tcp_turn_run_link_device_of_native_steps
    (laws : EgressTransportLinkDeviceLaws driver now tcp udp isIp live)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {udpMay sent finalSent : Bool} {went : iface.Went} {history : List PollLinkEv}
    (run : TcpTurnRun isIp driver tcp udp now udpMay s dev set sent s' dev' set' finalSent went)
    (initial : live ⟨s, dev, set⟩ history) :
    EgressLinkDeviceReached driver now live ⟨s, dev, set⟩ ⟨s', dev', set'⟩ history := by
  induction run generalizing history with
  | stop _ step | sentYield step _ _ => exact laws.tcpStep step initial
  | @sentIdle s s' dev dev' set set' sent wake step readWake nonzero future
  | @sentYieldWake s s' dev dev' set set' sent wake step readWake nonzero due yields =>
    have afterStep := laws.tcpStep (start := ⟨s, dev, set⟩) step initial
    exact afterStep.then fun _ atStep =>
      EgressLinkDeviceReached.withoutFrames rfl (laws.tcpWake (start := ⟨s', dev', set'⟩)
        readWake nonzero atStep)
  | @sentMoreWake s mid s' dev midDev dev' set midSet set' sent finalSent wake went
      step readWake nonzero due noYield rest ih =>
    have afterStep := laws.tcpStep (start := ⟨s, dev, set⟩) step initial
    exact afterStep.then fun _ atStep =>
      ih (laws.tcpWake (start := ⟨mid, midDev, midSet⟩) readWake nonzero atStep)
  | sentMore step _ _ _ ih =>
    exact (laws.tcpStep step initial).then fun _ after => ih after

theorem tcp_turn_link_device_of_native_steps
    (laws : EgressTransportLinkDeviceLaws driver now tcp udp isIp live)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {udpMay changed marked : Bool} {went : iface.Went} {history : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s now dev set udpMay changed =
      ok (went, s', dev', set', marked))
    (initial : live ⟨s, dev, set⟩ history) :
    EgressLinkDeviceReached driver now live ⟨s, dev, set⟩ ⟨s', dev', set'⟩ history := by
  obtain ⟨_, _, _, finite, completed, rfl, _⟩ := tcp_turn_to_run run
  exact (tcp_turn_run_link_device_of_native_steps laws finite initial).then fun _ after =>
    EgressLinkDeviceReached.withoutFrames rfl (laws.tcpDone completed after)

theorem udp_turn_run_link_device_of_native_steps
    (laws : EgressTransportLinkDeviceLaws driver now tcp udp isIp live)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {tcpDue sent finalSent : Bool} {went : iface.Went} {history : List PollLinkEv}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue s dev set sent s' dev' set' finalSent went)
    (initial : live ⟨s, dev, set⟩ history) :
    EgressLinkDeviceReached driver now live ⟨s, dev, set⟩ ⟨s', dev', set'⟩ history := by
  induction run generalizing history with
  | stop _ step | sentYield step _ => exact laws.udpStep step initial
  | sentMore step _ _ ih =>
    exact (laws.udpStep step initial).then fun _ after => ih after

theorem udp_turn_link_device_of_native_steps
    (laws : EgressTransportLinkDeviceLaws driver now tcp udp isIp live)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {tcpDue changed marked : Bool} {went : iface.Went} {history : List PollLinkEv}
    (run : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s now dev set tcpDue changed =
      ok (went, s', dev', set', marked))
    (initial : live ⟨s, dev, set⟩ history) :
    EgressLinkDeviceReached driver now live ⟨s, dev, set⟩ ⟨s', dev', set'⟩ history := by
  obtain ⟨_, finite, _⟩ := udp_turn_to_run run
  exact udp_turn_run_link_device_of_native_steps laws finite initial

/-- The actual native priority and fallback at Nothing supply the guarded
whole-transport-turn law. -/
theorem EgressTransportLinkDeviceLaws.turn
    (laws : EgressTransportLinkDeviceLaws driver now tcp udp isIp live)
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D}
    {set' : Sockets} {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now start.dev
      start.sockets (tcpDue, udpMay) changed = ok (went, s', dev', set', marked))
    {history : List PollLinkEv} (initial : live start history) :
    EgressLinkDeviceReached driver now live start ⟨s', dev', set'⟩ history := by
  unfold iface.egress.InterfaceOf.turn at run
  obtain ⟨tcpFirst, _, run⟩ := Library.bind_ok_inv run
  cases tcpFirst with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨iface1, dev1, set1, _, result1⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have afterFirst : EgressLinkDeviceReached driver now live start ⟨iface1, dev1, set1⟩ history := by
      cases tcpDue with
      | true =>
        simp only [↓reduceIte] at first
        obtain ⟨⟨_, _, _, _, _⟩, turned, first⟩ := Library.bind_ok_inv first
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, rfl, rfl, -, -⟩ := first
        exact tcp_turn_link_device_of_native_steps laws turned initial
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, rfl, rfl, -, -⟩ := first
        exact EgressLinkDeviceReached.withoutFrames rfl initial
    cases result1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨-, rfl, rfl, rfl, -⟩ := run
      exact afterFirst
    | Nothing =>
      cases udpMay with
      | true =>
        simp only [↓reduceIte] at run
        exact afterFirst.then fun _ atMiddle =>
          udp_turn_link_device_of_native_steps laws run atMiddle
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
        obtain ⟨-, rfl, rfl, rfl, -⟩ := run
        exact afterFirst
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨iface1, dev1, set1, _, result1⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have afterFirst : EgressLinkDeviceReached driver now live start ⟨iface1, dev1, set1⟩ history := by
      cases udpMay with
      | true =>
        simp only [↓reduceIte] at first
        obtain ⟨⟨_, _, _, _, _⟩, turned, first⟩ := Library.bind_ok_inv first
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, rfl, rfl, -, -⟩ := first
        exact udp_turn_link_device_of_native_steps laws turned initial
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, rfl, rfl, -, -⟩ := first
        exact EgressLinkDeviceReached.withoutFrames rfl initial
    cases result1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨-, rfl, rfl, rfl, -⟩ := run
      exact afterFirst
    | Nothing =>
      cases tcpDue with
      | true =>
        simp only [↓reduceIte] at run
        exact afterFirst.then fun _ atMiddle =>
          tcp_turn_link_device_of_native_steps laws run atMiddle
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
        obtain ⟨-, rfl, rfl, rfl, -⟩ := run
        exact afterFirst

#print axioms tcp_turn_run_link_device_of_native_steps
#print axioms tcp_turn_link_device_of_native_steps
#print axioms udp_turn_run_link_device_of_native_steps
#print axioms udp_turn_link_device_of_native_steps
#print axioms EgressTransportLinkDeviceLaws.turn

end StackGlue.Poll

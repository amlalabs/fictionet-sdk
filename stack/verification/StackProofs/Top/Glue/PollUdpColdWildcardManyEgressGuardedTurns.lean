import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedSchedule
import StackProofs.Top.Glue.PollRankUdpFrame
import StackProofs.Top.Glue.PollUdpTurn

/-! # Reached stack invariants through exact native transport steps

Fold the actual TCP and UDP turn runs, then use the native priority and
fallback rules. TCP steps, clock bookkeeping, and turn completion preserve the
exact UDP wrapper. Only UDP steps append an indexed UDP history here.
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSockets" => sockets.tcp.TcpSockets TM TE B G C O

/-- Local correspondence at actual transport step results and TCP
bookkeeping. The indexed history component is needed only on UDP steps. -/
structure ColdWildcardEgressGuardedTransportLaws
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (ready : State → Prop) : Prop where
  tcpStep : ∀ {start : State} {s' : iface.InterfaceOf R MB} {dev' : D}
    {set' : Sockets} {went : iface.Went},
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets =
      ok (went, s', dev', set') →
    ready start → ready ⟨s', dev', set'⟩
  udpStep : ∀ {start : State} {s' : iface.InterfaceOf R MB} {dev' : D}
    {set' : Sockets} {went : iface.Went} {history : ColdWildcardEgressHistory},
    iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets =
      ok (went, s', dev', set') →
    ready start → history.At udp c₀ facts₀ n start.sockets →
    history.ReachesGuarded ready udp c₀ facts₀ n ⟨s', dev', set'⟩
  tcpWake : ∀ {start : State} {wake : U64},
    fictionet_layer_tcp.Tcp.single_row_idle_wake tcp.fictionet_layer_tcpmemoryMemoryInst
      start.sockets.tcp.host = ok wake →
    wake ≠ 0#u64 → ready start →
    ready { start with sockets := { start.sockets with tcp := { start.sockets.tcp with due_at := wake } } }
  tcpDone : ∀ {start : State} {after : TcpSockets} {active : Bool},
    sockets.tcp.TcpSockets.egress_done tcp start.sockets.tcp active = ok after →
    ready start → ready { start with sockets := { start.sockets with tcp := after } }

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {ready : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}

theorem coldWildcardMany_guarded_tcp_turn_run
    (laws : ColdWildcardEgressGuardedTransportLaws driver now tcp udp isIp c₀ facts₀ n ready)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {udpMay sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay s dev set sent s' dev' set' finalSent went)
    (initial : ready ⟨s, dev, set⟩) :
    ready ⟨s', dev', set'⟩ := by
  induction run with
  | stop _ step | sentYield step _ _ =>
    exact laws.tcpStep step initial
  | @sentIdle s s' dev dev' set set' sent wake step readWake nonzero future
  | @sentYieldWake s s' dev dev' set set' sent wake step readWake nonzero due yields =>
    have afterStep := laws.tcpStep (start := ⟨s, dev, set⟩) step initial
    exact laws.tcpWake (start := ⟨s', dev', set'⟩) readWake nonzero afterStep
  | @sentMoreWake s mid s' dev midDev dev' set midSet set' sent finalSent wake went
      step readWake nonzero due noYield rest ih =>
    have afterStep := laws.tcpStep (start := ⟨s, dev, set⟩) step initial
    exact ih (laws.tcpWake (start := ⟨mid, midDev, midSet⟩) readWake nonzero afterStep)
  | sentMore step _ _ _ ih =>
    exact ih (laws.tcpStep step initial)

theorem coldWildcardMany_guarded_tcp_turn_of_native_steps
    (laws : ColdWildcardEgressGuardedTransportLaws driver now tcp udp isIp c₀ facts₀ n ready)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {udpMay changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s now dev set udpMay changed =
      ok (went, s', dev', set', marked))
    {history : ColdWildcardEgressHistory}
    (startReady : ready ⟨s, dev, set⟩) (initial : history.At udp c₀ facts₀ n set) :
    history.ReachesGuarded ready udp c₀ facts₀ n ⟨s', dev', set'⟩ := by
  have sameUdp := (tcp_turn_keeps_udp isIp driver tcp udp run).1
  obtain ⟨_, _, _, finite, completed, rfl, _⟩ := tcp_turn_to_run run
  have afterFinite := coldWildcardMany_guarded_tcp_turn_run laws finite startReady
  refine ⟨laws.tcpDone completed afterFinite, ColdWildcardEgressHistory.reaches_self ?_⟩
  unfold ColdWildcardEgressHistory.At at *
  rw [sameUdp]
  exact initial

theorem coldWildcardMany_guarded_udp_turn_run
    (laws : ColdWildcardEgressGuardedTransportLaws driver now tcp udp isIp c₀ facts₀ n ready)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {tcpDue sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue s dev set sent s' dev' set' finalSent went)
    {history : ColdWildcardEgressHistory}
    (startReady : ready ⟨s, dev, set⟩) (initial : history.At udp c₀ facts₀ n set) :
    history.ReachesGuarded ready udp c₀ facts₀ n ⟨s', dev', set'⟩ := by
  induction run generalizing history with
  | stop _ step | sentYield step _ =>
    exact laws.udpStep step startReady initial
  | sentMore step _ _ ih =>
    exact coldWildcardGuarded_reach_then (laws.udpStep step startReady initial)
      fun _ middleReady atMiddle => ih middleReady atMiddle

theorem coldWildcardMany_guarded_udp_turn_of_native_steps
    (laws : ColdWildcardEgressGuardedTransportLaws driver now tcp udp isIp c₀ facts₀ n ready)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {tcpDue changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s now dev set tcpDue changed =
      ok (went, s', dev', set', marked))
    {history : ColdWildcardEgressHistory}
    (startReady : ready ⟨s, dev, set⟩) (initial : history.At udp c₀ facts₀ n set) :
    history.ReachesGuarded ready udp c₀ facts₀ n ⟨s', dev', set'⟩ := by
  obtain ⟨_, finite, _⟩ := udp_turn_to_run run
  exact coldWildcardMany_guarded_udp_turn_run laws finite startReady initial

/-- The actual native priority and fallback at Nothing supply the guarded
whole-transport-turn law. -/
theorem ColdWildcardEgressGuardedTransportLaws.turn
    (laws : ColdWildcardEgressGuardedTransportLaws driver now tcp udp isIp c₀ facts₀ n ready)
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D}
    {set' : Sockets} {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now start.dev
      start.sockets (tcpDue, udpMay) changed = ok (went, s', dev', set', marked))
    {history : ColdWildcardEgressHistory}
    (startReady : ready start) (initial : history.At udp c₀ facts₀ n start.sockets) :
    history.ReachesGuarded ready udp c₀ facts₀ n ⟨s', dev', set'⟩ := by
  unfold iface.egress.InterfaceOf.turn at run
  obtain ⟨tcpFirst, _, run⟩ := Library.bind_ok_inv run
  cases tcpFirst with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨iface1, dev1, set1, _, result1⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have afterFirst : history.ReachesGuarded ready udp c₀ facts₀ n ⟨iface1, dev1, set1⟩ := by
      cases tcpDue with
      | true =>
        simp only [↓reduceIte] at first
        obtain ⟨⟨_, _, _, _, _⟩, turned, first⟩ := Library.bind_ok_inv first
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, rfl, rfl, -, -⟩ := first
        exact coldWildcardMany_guarded_tcp_turn_of_native_steps laws turned startReady initial
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, rfl, rfl, -, -⟩ := first
        exact ⟨startReady, ColdWildcardEgressHistory.reaches_self initial⟩
    cases result1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨-, rfl, rfl, rfl, -⟩ := run
      exact afterFirst
    | Nothing =>
      cases udpMay with
      | true =>
        simp only [↓reduceIte] at run
        exact coldWildcardGuarded_reach_then afterFirst fun _ middleReady atMiddle =>
          coldWildcardMany_guarded_udp_turn_of_native_steps laws run middleReady atMiddle
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
        obtain ⟨-, rfl, rfl, rfl, -⟩ := run
        exact afterFirst
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨iface1, dev1, set1, _, result1⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have afterFirst : history.ReachesGuarded ready udp c₀ facts₀ n ⟨iface1, dev1, set1⟩ := by
      cases udpMay with
      | true =>
        simp only [↓reduceIte] at first
        obtain ⟨⟨_, _, _, _, _⟩, turned, first⟩ := Library.bind_ok_inv first
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, rfl, rfl, -, -⟩ := first
        exact coldWildcardMany_guarded_udp_turn_of_native_steps laws turned startReady initial
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, rfl, rfl, -, -⟩ := first
        exact ⟨startReady, ColdWildcardEgressHistory.reaches_self initial⟩
    cases result1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨-, rfl, rfl, rfl, -⟩ := run
      exact afterFirst
    | Nothing =>
      cases tcpDue with
      | true =>
        simp only [↓reduceIte] at run
        exact coldWildcardGuarded_reach_then afterFirst fun _ middleReady atMiddle =>
          coldWildcardMany_guarded_tcp_turn_of_native_steps laws run middleReady atMiddle
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
        obtain ⟨-, rfl, rfl, rfl, -⟩ := run
        exact afterFirst

#print axioms coldWildcardMany_guarded_tcp_turn_run
#print axioms coldWildcardMany_guarded_tcp_turn_of_native_steps
#print axioms coldWildcardMany_guarded_udp_turn_run
#print axioms coldWildcardMany_guarded_udp_turn_of_native_steps
#print axioms ColdWildcardEgressGuardedTransportLaws.turn

end StackGlue.Poll

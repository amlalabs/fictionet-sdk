import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressSchedule
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn

/-! # Indexed UDP evidence through native transport turns

The exact transport-step returns give the UDP evidence. The native turn loops
order these steps and may refresh TCP wake bookkeeping. The outer selector
takes the other transport's turn only when the first returned Nothing and the
other is enabled.
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The correspondence for each exact native step result. A TCP step can
change UDP state through the lower stack, so it supplies its own receipt. -/
structure ColdWildcardEgressTransportLaws
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) : Prop where
  tcpStep : ∀ {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {went : iface.Went} {history : ColdWildcardEgressHistory},
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
      ok (went, s', dev', set') →
    history.At udp c₀ facts₀ n set →
    history.Reaches udp c₀ facts₀ n set'
  udpStep : ∀ {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {went : iface.Went} {history : ColdWildcardEgressHistory},
    iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set =
      ok (went, s', dev', set') →
    history.At udp c₀ facts₀ n set →
    history.Reaches udp c₀ facts₀ n set'

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

private theorem coldWildcardEgress_chain
    {history : ColdWildcardEgressHistory} {middle finish : Sockets}
    (first : history.Reaches udp c₀ facts₀ n middle)
    (second : ∀ after : ColdWildcardEgressHistory,
      after.At udp c₀ facts₀ n middle → after.Reaches udp c₀ facts₀ n finish) :
    history.Reaches udp c₀ facts₀ n finish := by
  obtain ⟨middleHistory, firstEvents, atMiddle, firstEq⟩ := first
  obtain ⟨finishHistory, secondEvents, atFinish, secondEq⟩ := second middleHistory atMiddle
  refine ⟨finishHistory, firstEvents.append secondEvents, atFinish, ?_⟩
  rw [secondEq, firstEq, ColdWildcardEgressEvents.append_assoc]

theorem coldWildcardMany_tcp_turn_run_of_native_steps
    (laws : ColdWildcardEgressTransportLaws (R := R) (MB := MB) driver now tcp udp isIp c₀ facts₀ n)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {udpMay sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay s dev set sent s' dev' set' finalSent went)
    {history : ColdWildcardEgressHistory} (initial : history.At udp c₀ facts₀ n set) :
    history.Reaches udp c₀ facts₀ n set' := by
  induction run generalizing history with
  | stop _ step | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ | sentYield step _ _ =>
    have afterStep := laws.tcpStep step initial
    exact afterStep
  | sentMoreWake step idle nz due noYield rest ih | sentMore step idle noYield rest ih =>
    exact coldWildcardEgress_chain (laws.tcpStep step initial) fun _ after => ih after

theorem coldWildcardMany_udp_turn_run_of_native_steps
    (laws : ColdWildcardEgressTransportLaws (R := R) (MB := MB) driver now tcp udp isIp c₀ facts₀ n)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {tcpDue sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue s dev set sent s' dev' set' finalSent went)
    {history : ColdWildcardEgressHistory} (initial : history.At udp c₀ facts₀ n set) :
    history.Reaches udp c₀ facts₀ n set' := by
  induction run generalizing history with
  | stop _ step | sentYield step _ =>
    exact laws.udpStep step initial
  | sentMore step noYield rest ih =>
    exact coldWildcardEgress_chain (laws.udpStep step initial) fun _ after => ih after

theorem coldWildcardMany_tcp_turn_of_native_steps
    (laws : ColdWildcardEgressTransportLaws (R := R) (MB := MB) driver now tcp udp isIp c₀ facts₀ n)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {udpMay changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s now dev set udpMay changed =
      ok (went, s', dev', set', marked))
    {history : ColdWildcardEgressHistory} (initial : history.At udp c₀ facts₀ n set) :
    history.Reaches udp c₀ facts₀ n set' := by
  obtain ⟨_, _, _, finite, _, rfl, _⟩ := tcp_turn_to_run run
  exact coldWildcardMany_tcp_turn_run_of_native_steps laws finite initial

theorem coldWildcardMany_udp_turn_of_native_steps
    (laws : ColdWildcardEgressTransportLaws (R := R) (MB := MB) driver now tcp udp isIp c₀ facts₀ n)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {tcpDue changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s now dev set tcpDue changed =
      ok (went, s', dev', set', marked))
    {history : ColdWildcardEgressHistory} (initial : history.At udp c₀ facts₀ n set) :
    history.Reaches udp c₀ facts₀ n set' := by
  obtain ⟨_, finite, _⟩ := udp_turn_to_run run
  exact coldWildcardMany_udp_turn_run_of_native_steps laws finite initial

/-- Discharge the native scheduler's whole transport turn law from the two
exact transport step laws. The native selector determines order and whether
a second transport was reached. -/
theorem ColdWildcardEgressTransportLaws.turn
    (laws : ColdWildcardEgressTransportLaws (R := R) (MB := MB) driver now tcp udp isIp c₀ facts₀ n)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp driver tcp udp s now dev set (tcpDue, udpMay) changed =
      ok (went, s', dev', set', marked))
    {history : ColdWildcardEgressHistory} (initial : history.At udp c₀ facts₀ n set) :
    history.Reaches udp c₀ facts₀ n set' := by
  unfold iface.egress.InterfaceOf.turn at run
  obtain ⟨tcpFirst, _, run⟩ := Library.bind_ok_inv run
  cases tcpFirst with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨iface1, dev1, set1, changed1, result1⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have afterFirst : history.Reaches udp c₀ facts₀ n set1 := by
      cases tcpDue with
      | true =>
        simp only [↓reduceIte] at first
        obtain ⟨⟨_, _, _, _, _⟩, turned, first⟩ := Library.bind_ok_inv first
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨-, -, rfl, -, -⟩ := first
        exact coldWildcardMany_tcp_turn_of_native_steps laws turned initial
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨-, -, rfl, -, -⟩ := first
        exact ColdWildcardEgressHistory.reaches_self initial
    cases result1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨-, -, -, rfl, -⟩ := run
      exact afterFirst
    | Nothing =>
      cases udpMay with
      | true =>
        simp only [↓reduceIte] at run
        exact coldWildcardEgress_chain afterFirst fun _ atMiddle =>
          coldWildcardMany_udp_turn_of_native_steps laws run atMiddle
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
        obtain ⟨-, -, -, rfl, -⟩ := run
        exact afterFirst
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨iface1, dev1, set1, changed1, result1⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have afterFirst : history.Reaches udp c₀ facts₀ n set1 := by
      cases udpMay with
      | true =>
        simp only [↓reduceIte] at first
        obtain ⟨⟨_, _, _, _, _⟩, turned, first⟩ := Library.bind_ok_inv first
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨-, -, rfl, -, -⟩ := first
        exact coldWildcardMany_udp_turn_of_native_steps laws turned initial
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨-, -, rfl, -, -⟩ := first
        exact ColdWildcardEgressHistory.reaches_self initial
    cases result1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨-, -, -, rfl, -⟩ := run
      exact afterFirst
    | Nothing =>
      cases tcpDue with
      | true =>
        simp only [↓reduceIte] at run
        exact coldWildcardEgress_chain afterFirst fun _ atMiddle =>
          coldWildcardMany_tcp_turn_of_native_steps laws run atMiddle
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
        obtain ⟨-, -, -, rfl, -⟩ := run
        exact afterFirst

#print axioms coldWildcardMany_tcp_turn_run_of_native_steps
#print axioms coldWildcardMany_udp_turn_run_of_native_steps
#print axioms coldWildcardMany_tcp_turn_of_native_steps
#print axioms coldWildcardMany_udp_turn_of_native_steps
#print axioms ColdWildcardEgressTransportLaws.turn

end StackGlue.Poll

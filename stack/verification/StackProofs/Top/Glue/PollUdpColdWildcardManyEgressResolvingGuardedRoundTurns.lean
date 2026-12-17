import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingGuardedRoundPath
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOrdinaryStep
import StackProofs.Top.Glue.PollRankUdpFrame
import StackProofs.Top.Glue.PollUdpTurn

/-! # The native transport turn while cold wildcards wait for a lookup

The caller supplies what each native step does to the whole-stack condition.
The UDP history at each state comes from the step itself. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSockets" => sockets.tcp.TcpSockets TM TE B G C O

/-- The whole-stack condition across each native transport call. `udpStep` may
use the resolving history at the sockets the step was called on. What the step
does to that history is proved, not assumed. -/
structure ColdWildcardResolvingGuardedTransportLaws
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
    {set' : Sockets} {went : iface.Went} {history : ColdWildcardResolvingHistory},
    iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets =
      ok (went, s', dev', set') →
    ready start → history.At udp c₀ facts₀ n start.sockets → ready ⟨s', dev', set'⟩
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

local notation "Path" => ColdWildcardResolvingGuardedPath driver now tcp udp isIp c₀ facts₀ n ready

theorem coldWildcardResolving_guarded_tcp_turn_run
    (laws : ColdWildcardResolvingGuardedTransportLaws driver now tcp udp isIp c₀ facts₀ n ready)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {udpMay sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay s dev set sent s' dev' set' finalSent went)
    {history : ColdWildcardResolvingHistory}
    (startReady : ready ⟨s, dev, set⟩) (initial : history.At udp c₀ facts₀ n set) :
    Path ⟨s, dev, set⟩ history ⟨s', dev', set'⟩ history := by
  have one : ∀ {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets} {went : iface.Went},
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set') →
      ready ⟨s, dev, set⟩ → history.At udp c₀ facts₀ n set →
      Path ⟨s, dev, set⟩ history ⟨s', dev', set'⟩ history := fun step r a =>
    .tcpStep (.here r a) step (laws.tcpStep step r) (a.of_udp_eq (tcp_step_keeps_udp isIp driver tcp udp step).1)
  have wake : ∀ {a : State} {s : iface.InterfaceOf R MB} {dev : D} {set : Sockets} {wake : U64},
      fictionet_layer_tcp.Tcp.single_row_idle_wake tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host = ok wake →
      wake ≠ 0#u64 → Path a history ⟨s, dev, set⟩ history →
      Path a history ⟨s, dev, { set with tcp := { set.tcp with due_at := wake } }⟩ history := fun read nz path =>
    .tcpWake path read nz (laws.tcpWake (start := ⟨_, _, _⟩) read nz path.reached.1) (path.reached.2.1.of_udp_eq rfl)
  induction run with
  | stop _ step | sentYield step _ _ => exact one step startReady initial
  | sentIdle step read nz _ | sentYieldWake step read nz _ _ => exact wake read nz (one step startReady initial)
  | sentMoreWake step read nz _ _ _ ih =>
    have path := wake read nz (one step startReady initial)
    exact path.trans (ih path.reached.1 path.reached.2.1)
  | sentMore step _ _ _ ih =>
    have path := one step startReady initial
    exact path.trans (ih path.reached.1 path.reached.2.1)

theorem coldWildcardResolving_guarded_tcp_turn
    (laws : ColdWildcardResolvingGuardedTransportLaws driver now tcp udp isIp c₀ facts₀ n ready)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {udpMay changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s now dev set udpMay changed =
      ok (went, s', dev', set', marked))
    {history : ColdWildcardResolvingHistory}
    (startReady : ready ⟨s, dev, set⟩) (initial : history.At udp c₀ facts₀ n set) :
    Path ⟨s, dev, set⟩ history ⟨s', dev', set'⟩ history := by
  obtain ⟨_, _, _, finite, completed, rfl, _⟩ := tcp_turn_to_run run
  have path := coldWildcardResolving_guarded_tcp_turn_run laws finite startReady initial
  exact .tcpDone path completed (laws.tcpDone (start := ⟨_, _, _⟩) completed path.reached.1)
    (path.reached.2.1.of_udp_eq rfl)

theorem coldWildcardResolving_guarded_udp_turn_run
    (laws : ColdWildcardResolvingGuardedTransportLaws driver now tcp udp isIp c₀ facts₀ n ready)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {tcpDue sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue s dev set sent s' dev' set' finalSent went)
    {history : ColdWildcardResolvingHistory}
    (startReady : ready ⟨s, dev, set⟩) (initial : history.At udp c₀ facts₀ n set) :
    ∃ final, Path ⟨s, dev, set⟩ history ⟨s', dev', set'⟩ final := by
  have one : ∀ {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets} {went : iface.Went}
      {h : ColdWildcardResolvingHistory},
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set') →
      ready ⟨s, dev, set⟩ → h.At udp c₀ facts₀ n set → ∃ h', Path ⟨s, dev, set⟩ h ⟨s', dev', set'⟩ h' := by
    intro _ _ _ _ _ _ _ _ step r a
    obtain ⟨h', at_, extend⟩ := ColdWildcardResolvingHistory.reaches_iff.mp
      (coldWildcardResolving_udp_step_reaches storage sendFacts step a)
    exact ⟨h', .udpStep (.here r a) step (laws.udpStep step r a) at_ extend⟩
  induction run generalizing history with
  | stop _ step | sentYield step _ => exact one step startReady initial
  | sentMore step _ _ ih =>
    obtain ⟨h, path⟩ := one step startReady initial
    obtain ⟨final, rest⟩ := ih path.reached.1 path.reached.2.1
    exact ⟨final, path.trans rest⟩

theorem coldWildcardResolving_guarded_udp_turn
    (laws : ColdWildcardResolvingGuardedTransportLaws driver now tcp udp isIp c₀ facts₀ n ready)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {tcpDue changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s now dev set tcpDue changed =
      ok (went, s', dev', set', marked))
    {history : ColdWildcardResolvingHistory}
    (startReady : ready ⟨s, dev, set⟩) (initial : history.At udp c₀ facts₀ n set) :
    ∃ final, Path ⟨s, dev, set⟩ history ⟨s', dev', set'⟩ final := by
  obtain ⟨_, finite, _⟩ := udp_turn_to_run run
  exact coldWildcardResolving_guarded_udp_turn_run laws storage sendFacts finite startReady initial

/-- The whole native turn, with the transport it tries first and the other one
when that answers `Nothing`. -/
theorem ColdWildcardResolvingGuardedTransportLaws.turn
    (laws : ColdWildcardResolvingGuardedTransportLaws driver now tcp udp isIp c₀ facts₀ n ready)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D}
    {set' : Sockets} {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now start.dev
      start.sockets (tcpDue, udpMay) changed = ok (went, s', dev', set', marked))
    {history : ColdWildcardResolvingHistory}
    (startReady : ready start) (initial : history.At udp c₀ facts₀ n start.sockets) :
    ∃ final, Path start history ⟨s', dev', set'⟩ final := by
  unfold iface.egress.InterfaceOf.turn at run
  obtain ⟨tcpFirst, _, run⟩ := Library.bind_ok_inv run
  cases tcpFirst with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨iface1, dev1, set1, _, result1⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have afterFirst : Path start history ⟨iface1, dev1, set1⟩ history := by
      cases tcpDue with
      | true =>
        simp only [↓reduceIte] at first
        obtain ⟨⟨_, _, _, _, _⟩, turned, first⟩ := Library.bind_ok_inv first
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, rfl, rfl, -, -⟩ := first
        exact coldWildcardResolving_guarded_tcp_turn laws turned startReady initial
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, rfl, rfl, -, -⟩ := first
        exact .here startReady initial
    cases result1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨-, rfl, rfl, rfl, -⟩ := run
      exact ⟨_, afterFirst⟩
    | Nothing =>
      cases udpMay with
      | true =>
        simp only [↓reduceIte] at run
        obtain ⟨final, rest⟩ := coldWildcardResolving_guarded_udp_turn laws storage sendFacts run
          afterFirst.reached.1 afterFirst.reached.2.1
        exact ⟨final, afterFirst.trans rest⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
        obtain ⟨-, rfl, rfl, rfl, -⟩ := run
        exact ⟨_, afterFirst⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨iface1, dev1, set1, _, result1⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have afterFirst : ∃ middle, Path start history ⟨iface1, dev1, set1⟩ middle := by
      cases udpMay with
      | true =>
        simp only [↓reduceIte] at first
        obtain ⟨⟨_, _, _, _, _⟩, turned, first⟩ := Library.bind_ok_inv first
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, rfl, rfl, -, -⟩ := first
        exact coldWildcardResolving_guarded_udp_turn laws storage sendFacts turned startReady initial
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, rfl, rfl, -, -⟩ := first
        exact ⟨_, .here startReady initial⟩
    obtain ⟨middle, afterFirst⟩ := afterFirst
    cases result1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨-, rfl, rfl, rfl, -⟩ := run
      exact ⟨_, afterFirst⟩
    | Nothing =>
      cases tcpDue with
      | true =>
        simp only [↓reduceIte] at run
        exact ⟨_, afterFirst.trans (coldWildcardResolving_guarded_tcp_turn laws run
          afterFirst.reached.1 afterFirst.reached.2.1)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
        obtain ⟨-, rfl, rfl, rfl, -⟩ := run
        exact ⟨_, afterFirst⟩

#print axioms coldWildcardResolving_guarded_tcp_turn
#print axioms coldWildcardResolving_guarded_udp_turn
#print axioms ColdWildcardResolvingGuardedTransportLaws.turn

end StackGlue.Poll

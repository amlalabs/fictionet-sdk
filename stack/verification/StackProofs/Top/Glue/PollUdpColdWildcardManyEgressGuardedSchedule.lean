import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuarded

/-! # Reached invariants through the native egress scheduler branches

The guarded iteration laws follow from local laws at clock writeback, lower
step, transport turn, pull, and final sweep. Lower drains use the actual finite
sequence of lower steps. The scheduler supplies each exact successful result.
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The actual calls that move the ambient stack/device invariant and the
transport histories within a scheduler round. -/
structure ColdWildcardEgressGuardedNativeLaws
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (ready : State → Prop) : Prop where
  clock : ∀ {start : State} {tick : U64},
    Stack.impl.last_now start.ifaceState.stack = ok tick →
    ready start →
    ready { start with sockets := { start.sockets with tcp := { start.sockets.tcp with now := tick } } }
  lowerStep : ∀ {base : iface.InterfaceOf R MB} {before after : Stack R MB}
    {dev dev' : D} {set : Sockets} {went : iface.Went},
    iface.egress.InterfaceOf.lower_step driver before now dev = ok (went, after, dev') →
    ready ⟨{ base with stack := before }, dev, set⟩ →
    ready ⟨{ base with stack := after }, dev', set⟩
  /-- The reassemblies past their deadline end when the device refuses a frame of the drain. -/
  expire : ∀ {start : State} {ip : StackEffect.StackIp R MB},
    fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) start.ifaceState.stack.ip start.ifaceState.stack.last_now = ok ip →
    ready start → ready (start.withIp ip)
  turn : ∀ {start : State} {s' : iface.InterfaceOf R MB} {dev' : D}
    {set' : Sockets} {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    {history : ColdWildcardEgressHistory},
    iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now start.dev
      start.sockets (tcpDue, udpMay) changed = ok (went, s', dev', set', marked) →
    ready start → history.At udp c₀ facts₀ n start.sockets →
    history.ReachesGuarded ready udp c₀ facts₀ n ⟨s', dev', set'⟩
  pullAll : ∀ {start : State} {after : UdpSockets} {tick : U64}
    {history : ColdWildcardEgressHistory} {handed : Bool},
    Stack.impl.last_now start.ifaceState.stack = ok tick →
    sockets.udp.UdpSockets.pull_all udp start.sockets.udp tick = ok (handed, after) →
    ready start → history.At udp c₀ facts₀ n start.sockets →
    history.ReachesGuarded ready udp c₀ facts₀ n { start with sockets := { start.sockets with udp := after } }
  textWaits : TextWaitsKept tcp ready
  finish : ∀ {start : State} {set : Sockets} {swept : Bool},
    sockets.upper.SocketSet.finish_egress_poll tcp udp start.sockets = ok (swept, set) →
    ready start → ready { start with sockets := set }

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {ready : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}

theorem ColdWildcardEgressGuardedNativeLaws.lowerDrain
    (laws : ColdWildcardEgressGuardedNativeLaws driver now tcp udp isIp c₀ facts₀ n ready)
    {before after : Stack R MB} {dev dev' : D} {changed continues finalChanged : Bool}
    (run : LowerDrain driver now before dev changed after dev' continues finalChanged)
    {base : iface.InterfaceOf R MB} {set : Sockets}
    (initial : ready ⟨{ base with stack := before }, dev, set⟩) :
    ready ⟨{ base with stack := after }, dev', set⟩ := by
  induction run with
  | idle step | retry step | blocked step =>
    exact laws.lowerStep step initial
  | sent step rest ih =>
    exact ih (laws.lowerStep step initial)

/-- TCP clock writeback, transport dispatch and all exact lower retry
branches preserve the single guarded history through their native states. -/
theorem coldWildcardMany_guarded_egress_round_of_native_calls
    (laws : ColdWildcardEgressGuardedNativeLaws driver now tcp udp isIp c₀ facts₀ n ready)
    {start : State} {before : Bool} {result : EgressAdvance State}
    (run : egressRound isIp udpEmpty tcpIdle driver now tcp udp start before = ok result)
    {history : ColdWildcardEgressHistory}
    (startReady : ready start) (initial : history.At udp c₀ facts₀ n start.sockets) :
    match result with
    | .next next _ => history.ReachesGuarded ready udp c₀ facts₀ n next
    | .stop out _ _ => history.ReachesGuarded ready udp c₀ facts₀ n out := by
  unfold egressRound egressRoundBody at run
  obtain ⟨tick, readClock, run⟩ := Library.bind_ok_inv run
  obtain ⟨due, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨udpState, waits⟩, waiting, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have udpEq : udpState = start.sockets.udp := by
    cases udpEmpty with
    | true =>
      simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at waiting
      exact waiting.1.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at waiting
      obtain ⟨_, _, waiting⟩ := Library.bind_ok_inv waiting
      simp only [ok.injEq, Prod.mk.injEq] at waiting
      exact waiting.1.symm
  subst udpState
  have clockReady := laws.clock readClock startReady
  by_cases active : (due || waits) = true
  · rw [ite_eq_left active] at run
    obtain ⟨⟨went, iface1, dev1, sockets1, marked1⟩, turned, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have ⟨turnReady, reached⟩ := laws.turn turned clockReady initial
    cases went with
    | Sent | Full =>
      cases Library.ok_inj run
      exact ⟨turnReady, reached⟩
    | Nothing =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact ⟨turnReady, reached⟩
    | Retry =>
      obtain ⟨⟨lower, stack2, dev2⟩, lowerRun, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      have lowerReady := laws.lowerStep (base := iface1) lowerRun turnReady
      cases lower with
      | Retry | Nothing =>
        cases Library.ok_inj run
        exact ⟨lowerReady, reached⟩
      | Full =>
        obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, clock, pull, rfl⟩
        · (cases Library.ok_inj run; exact ⟨lowerReady, reached⟩)
        · cases Library.ok_inj run
          have through : history.ReachesGuarded ready udp c₀ facts₀ n _ := ⟨lowerReady, reached⟩
          exact coldWildcardGuarded_reach_then through fun _ atReady atSockets => laws.pullAll clock pull atReady atSockets
      | Sent =>
        obtain ⟨⟨continues, iface3, dev3, marked3⟩, drained, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        have drain := lower_drain_to_run drained
        have frame : { iface1 with stack := iface3.stack } = iface3 := by
          have same := Library.ok_inj ((lower_drain_of_run drain).symm.trans drained)
          exact congrArg (fun r => r.2.1) same
        have drainReady : ready ⟨iface3, dev3, sockets1⟩ := by
          rw [← frame]
          exact laws.lowerDrain drain lowerReady
        obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, clock, pull, rfl⟩
        · cases continues <;> (cases Library.ok_inj run; exact ⟨drainReady, reached⟩)
        · cases continues <;> (
            cases Library.ok_inj run
            have through : history.ReachesGuarded ready udp c₀ facts₀ n _ := ⟨drainReady, reached⟩
            exact coldWildcardGuarded_reach_then through fun _ atReady atSockets => laws.pullAll clock pull atReady atSockets)
  · rw [ite_eq_right active] at run
    cases Library.ok_inj run
    exact ⟨clockReady, ColdWildcardEgressHistory.reaches_self initial⟩

theorem coldWildcardMany_guarded_pulled_of_native_calls
    (laws : ColdWildcardEgressGuardedNativeLaws driver now tcp udp isIp c₀ facts₀ n ready)
    {start : State} {set : Sockets} (run : udpPulled udp start = ok set)
    {history : ColdWildcardEgressHistory}
    (startReady : ready start) (initial : history.At udp c₀ facts₀ n start.sockets) :
    history.ReachesGuarded ready udp c₀ facts₀ n { start with sockets := set } := by
  obtain ⟨_, _, _, clock, pulled, rfl⟩ := udpPulled_ran run
  exact laws.pullAll clock pulled startReady initial

/-- The actual local operations discharge the guarded scheduler assumptions. -/
theorem ColdWildcardEgressGuardedNativeLaws.toIterationLaws
    (laws : ColdWildcardEgressGuardedNativeLaws driver now tcp udp isIp c₀ facts₀ n ready) :
    ColdWildcardEgressGuardedLaws driver now tcp udp isIp udpEmpty c₀ facts₀ n ready where
  lower := by
    intro start stack dev before continues changed run startReady
    exact laws.lowerDrain run (base := start.ifaceState) startReady
  expire := laws.expire
  round := by
    intro idle start before result history run startReady initial
    cases result <;> exact coldWildcardMany_guarded_egress_round_of_native_calls laws run startReady initial
  pull := by
    intro start set history run startReady initial
    exact coldWildcardMany_guarded_pulled_of_native_calls laws run startReady initial
  textWaits := laws.textWaits
  finish := laws.finish

#print axioms ColdWildcardEgressGuardedNativeLaws.lowerDrain
#print axioms coldWildcardMany_guarded_egress_round_of_native_calls
#print axioms coldWildcardMany_guarded_pulled_of_native_calls
#print axioms ColdWildcardEgressGuardedNativeLaws.toIterationLaws

end StackGlue.Poll

import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLoop

/-! # Egress iteration with a reached interface and device invariant

One ambient predicate accompanies the indexed UDP histories. Each law advances
it along one actual local transition, including the initial lower-only drain,
the round's native retry/lower paths, pre-pull on resumption, and final sweep.
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {ready : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}

/-- Both components describe the same returned state. -/
def ColdWildcardEgressHistory.ReachesGuarded
    (history : ColdWildcardEgressHistory) (ready : State → Prop)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (out : State) : Prop :=
  ready out ∧ history.Reaches udp c₀ facts₀ n out.sockets

theorem coldWildcardGuarded_reach_then
    {history : ColdWildcardEgressHistory} {middle out : State}
    (first : history.ReachesGuarded ready udp c₀ facts₀ n middle)
    (next : ∀ h : ColdWildcardEgressHistory,
      ready middle → h.At udp c₀ facts₀ n middle.sockets →
      h.ReachesGuarded ready udp c₀ facts₀ n out) :
    history.ReachesGuarded ready udp c₀ facts₀ n out := by
  obtain ⟨middleReady, first⟩ := first
  obtain ⟨middleHistory, firstEvents, atMiddle, firstEq⟩ := first
  obtain ⟨outReady, second⟩ := next middleHistory middleReady atMiddle
  obtain ⟨outHistory, nextEvents, atOut, nextEq⟩ := second
  refine And.intro outReady ⟨outHistory, firstEvents.append nextEvents, atOut, ?_⟩
  rw [nextEq, firstEq, ColdWildcardEgressEvents.append_assoc]

/-- Local correspondence at actual run boundaries. The round law can use the
full reached interface/device invariant and receives the actual complete
native round result, including any lower transitions and retry pull. -/
structure ColdWildcardEgressGuardedLaws
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty : Bool) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (ready : State → Prop) : Prop where
  lower : ∀ {start : State} {stack : Stack R MB} {dev : D} {before continues changed : Bool},
    LowerDrain driver now start.ifaceState.stack start.dev before stack dev continues changed →
    ready start → ready { start with ifaceState := { start.ifaceState with stack }, dev }
  /-- The reassemblies past their deadline end when the device refuses a frame of the drain. -/
  expire : ∀ {start : State} {ip : StackEffect.StackIp R MB},
    fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) start.ifaceState.stack.ip start.ifaceState.stack.last_now = ok ip →
    ready start → ready (start.withIp ip)
  round : ∀ idle {start : State} {before : Bool} {result : EgressAdvance State}
    {history : ColdWildcardEgressHistory},
    egressRound isIp udpEmpty idle driver now tcp udp start before = ok result →
    ready start → history.At udp c₀ facts₀ n start.sockets →
    match result with
    | .next next _ => history.ReachesGuarded ready udp c₀ facts₀ n next
    | .stop out _ _ => history.ReachesGuarded ready udp c₀ facts₀ n out
  pull : ∀ {start : State} {set : Sockets} {history : ColdWildcardEgressHistory},
    udpPulled udp start = ok set →
    ready start → history.At udp c₀ facts₀ n start.sockets →
    history.ReachesGuarded ready udp c₀ facts₀ n { start with sockets := set }
  textWaits : TextWaitsKept tcp ready
  finish : ∀ {start : State} {set : Sockets} {swept : Bool},
    sockets.upper.SocketSet.finish_egress_poll tcp udp start.sockets = ok (swept, set) →
    ready start → ready { start with sockets := set }

variable (laws : ColdWildcardEgressGuardedLaws (R := R) (MB := MB)
  driver now tcp udp isIp udpEmpty c₀ facts₀ n ready)

include laws

theorem coldWildcardMany_guarded_until_run
    {start out : State} {before changed : Bool} {ended : EgressEnd}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp)
      start before out changed ended)
    {history : ColdWildcardEgressHistory}
    (startReady : ready start) (initial : history.At udp c₀ facts₀ n start.sockets) :
    history.ReachesGuarded ready udp c₀ facts₀ n out := by
  induction run generalizing history with
  | stop done =>
    exact laws.round tcpIdle done startReady initial
  | next advanced _ ih =>
    have advancedReady := laws.round tcpIdle advanced startReady initial
    apply coldWildcardGuarded_reach_then advancedReady
    intro _ middleReady atMiddle
    exact ih middleReady atMiddle

theorem coldWildcardMany_guarded_until_blocked_run
    {start out : State} {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    {history : ColdWildcardEgressHistory}
    (startReady : ready start) (initial : history.At udp c₀ facts₀ n start.sockets) :
    history.ReachesGuarded ready udp c₀ facts₀ n out := by
  refine run.keeps (fun run => ?_) fun called kept => ⟨laws.textWaits called kept.1, kept.2⟩
  cases run with
  | full lower ended =>
    exact ⟨laws.expire ended (laws.lower lower startReady), ColdWildcardEgressHistory.reaches_self initial⟩
  | ready lower turns =>
    exact coldWildcardMany_guarded_until_run laws turns (laws.lower lower startReady) initial

theorem coldWildcardMany_guarded_resume_run
    {start out : State} (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle start out)
    {history : ColdWildcardEgressHistory}
    (startReady : ready start) (initial : history.At udp c₀ facts₀ n start.sockets) :
    history.ReachesGuarded ready udp c₀ facts₀ n out := by
  induction run generalizing history with
  | @stop start finish set changed pulled phase =>
    exact coldWildcardGuarded_reach_then (laws.pull pulled startReady initial)
      fun _ pulledReady atPulled => coldWildcardMany_guarded_until_blocked_run laws
        (egress_phase_to_run (start := { start with sockets := set }) phase) pulledReady atPulled
  | @again start middle finish set changed pulled phase rest ih =>
    have pulledState := laws.pull pulled startReady initial
    have throughPhase : history.ReachesGuarded ready udp c₀ facts₀ n middle :=
      coldWildcardGuarded_reach_then pulledState fun _ pulledReady atPulled =>
        coldWildcardMany_guarded_until_blocked_run laws
          (egress_phase_to_run (start := { start with sockets := set }) phase) pulledReady atPulled
    exact coldWildcardGuarded_reach_then throughPhase fun _ middleReady atMiddle =>
      ih middleReady atMiddle

/-- The native egress reaches one returned state with both the indexed UDP
history and the ambient interface/device invariant. -/
theorem coldWildcardMany_guarded_egress_loop_run
    {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed)
    {history : ColdWildcardEgressHistory}
    (startReady : ready start) (initial : history.At udp c₀ facts₀ n start.sockets) :
    history.ReachesGuarded ready udp c₀ facts₀ n out := by
  obtain ⟨idle, middle, resume, _, phase, rest⟩ := run
  have throughPhase := coldWildcardMany_guarded_until_blocked_run laws phase startReady initial
  cases resume with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at rest
    subst rest
    exact throughPhase
  | true =>
    simp only [↓reduceIte] at rest
    exact coldWildcardGuarded_reach_then throughPhase fun _ middleReady atMiddle =>
      coldWildcardMany_guarded_resume_run laws rest middleReady atMiddle

/-- The actual frame-cycle return transports the ambient witness across the
exact TCP sweep. The indexed UDP post comes from the same egress run and the
literal preservation of its whole UDP wrapper by that sweep. -/
theorem coldWildcardMany_guarded_finish_frame_cycle
    {start out : State} {received : Bool} {answer : iface.PollResult}
    (returned : iface.InterfaceOf.finish_frame_cycle isIp driver tcp udp
      start.ifaceState now start.dev start.sockets received udpEmpty = ok (answer, out.toTuple))
    {history : ColdWildcardEgressHistory}
    (startReady : ready start) (initial : history.At udp c₀ facts₀ n start.sockets) :
    ∃ mid changed swept,
      EgressLoopRun driver now tcp udp isIp udpEmpty start mid received changed ∧
      sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets) ∧
      iface.poll_result_of (changed || swept) = ok answer ∧
      mid.ifaceState = out.ifaceState ∧ mid.dev = out.dev ∧
      out.sockets.udp = mid.sockets.udp ∧ ready mid ∧
      history.ReachesGuarded ready udp c₀ facts₀ n out := by
  obtain ⟨mid, changed, swept, run, finish, result, ifaceEq, devEq⟩ :=
    finish_frame_cycle_iff.mp returned
  have sameUdp := coldWildcard_finish_egress_poll_udp finish
  obtain ⟨midReady, final, added, atFinal, historyEq⟩ :=
    coldWildcardMany_guarded_egress_loop_run laws run startReady initial
  have outReady := laws.finish finish midReady
  have outEq : { mid with sockets := out.sockets } = out := by
    cases out
    simp only [EgressState.mk.injEq]
    exact ⟨ifaceEq, devEq, trivial⟩
  rw [outEq] at outReady
  refine ⟨mid, changed, swept, run, finish, result, ifaceEq, devEq, sameUdp,
    midReady, outReady, final, added, ?_, historyEq⟩
  unfold ColdWildcardEgressHistory.At at *
  rw [sameUdp]
  exact atFinal

#print axioms coldWildcardMany_guarded_until_run
#print axioms coldWildcardMany_guarded_until_blocked_run
#print axioms coldWildcardMany_guarded_resume_run
#print axioms coldWildcardMany_guarded_egress_loop_run
#print axioms coldWildcardMany_guarded_finish_frame_cycle

end StackGlue.Poll

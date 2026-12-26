import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingResumeCalls

/-! # The finite native egress runs as a list of calls while cold wildcards wait

Each theorem takes the finite run of the native loop and gives its calls in
order, from the reached history to the one at the returned sockets. -/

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

variable (laws : ColdWildcardResolvingResumeLaws (R := R) (MB := MB)
  driver now tcp udp isIp udpEmpty c₀ facts₀ n ready turnReady Round Pull)

include laws

/-- Rounds until one stops. -/
theorem coldWildcardResolving_until_run
    {start out : State} {before changed : Bool} {ended : EgressEnd}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) start before out changed ended)
    {history : ColdWildcardResolvingHistory}
    (startReady : ready start) (startTurn : turnReady start) (initial : history.At udp c₀ facts₀ n start.sockets) :
    ∃ calls final,
      ColdWildcardResolvingCalls driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready turnReady Round Pull
        (.turns before) start history calls (.afterStop ended) out final ∧
      ready out ∧ final.At udp c₀ facts₀ n out.sockets := by
  induction run generalizing history with
  | stop done =>
    obtain ⟨final, reports, round, ⟨outReady, atOut⟩, added, lookupAdded, events, log⟩ :=
      laws.round tcpIdle done startReady startTurn initial
    refine ⟨[_], final, .step (.stop (added := added) (lookupAdded := lookupAdded) done round)
      ⟨outReady, fun c h => ?_, atOut, events, log⟩ (.done _ _ _), outReady, atOut⟩
    unfold EgressLoopAt.afterStop at h
    split at h
    · cases h
    · split at h <;> cases h
  | next advanced _ ih =>
    obtain ⟨middle, reports, round, ⟨midReady, midTurn, atMid⟩, added, lookupAdded, events, log⟩ :=
      laws.round tcpIdle advanced startReady startTurn initial
    obtain ⟨calls, final, rest, outReady, atOut⟩ := ih midReady midTurn atMid
    exact ⟨_ :: calls, final, .step (.next (added := added) (lookupAdded := lookupAdded) advanced round)
      ⟨midReady, fun _ _ => midTurn, atMid, events, log⟩ rest, outReady, atOut⟩

/-- A lower drain and, when it lets the scheduler go on, the rounds after it. -/
theorem coldWildcardResolving_until_blocked_run
    {start out : State} {before changed : Bool} {ended : EgressEnd}
    (run : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed ended)
    {history : ColdWildcardResolvingHistory}
    (startReady : ready start) (initial : history.At udp c₀ facts₀ n start.sockets) :
    ∃ calls final,
      ColdWildcardResolvingCalls driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready turnReady Round Pull
        (.drain before) start history calls (.afterStop ended) out final ∧
      ready out ∧ final.At udp c₀ facts₀ n out.sockets := by
  have same := (ColdWildcardEgressEvents.append_empty history.base.events).symm
  cases run with
  | full lower ended =>
    have next := laws.expire ended (laws.drain lower startReady).1
    exact ⟨[_], history, .step (.full lower ended)
      ⟨next, fun _ h => (by cases h), initial, same, (List.append_nil _).symm⟩ (.done _ _ _), next, initial⟩
  | ready lower turns =>
    obtain ⟨next, turn⟩ := laws.drain lower startReady
    obtain ⟨calls, final, rest, outReady, atOut⟩ :=
      coldWildcardResolving_until_run laws turns next (turn rfl) initial
    exact ⟨_ :: calls, final, .step (.drain lower)
      ⟨next, fun _ _ => turn rfl, initial, same, (List.append_nil _).symm⟩ rest, outReady, atOut⟩

/-- A phase: its drain and rounds, and after a full device the wait of the text TCP holds back. -/
theorem coldWildcardResolving_phase_run
    {start out : State} {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    {history : ColdWildcardResolvingHistory}
    (startReady : ready start) (initial : history.At udp c₀ facts₀ n start.sockets) :
    ∃ calls final,
      ColdWildcardResolvingCalls driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready turnReady Round Pull
        (.drain before) start history calls (.afterStop (.quiet resume)) out final ∧
      ready out ∧ final.At udp c₀ facts₀ n out.sockets := by
  obtain ⟨mid, ended, run, settled, rfl⟩ := run
  obtain ⟨calls, final, first, midReady, atMid⟩ :=
    coldWildcardResolving_until_blocked_run laws run startReady initial
  cases ended with
  | quiet =>
    obtain rfl := Library.ok_inj settled
    exact ⟨calls, final, first, midReady, atMid⟩
  | full =>
    have kept : ready out ∧ final.At udp c₀ facts₀ n out.sockets := by
      obtain ⟨-, rfl⟩ | ⟨_, _, called, rfl⟩ := EgressEnd.settle_cases settled
      · exact ⟨midReady, atMid⟩
      · exact ⟨laws.textWaits called midReady, atMid⟩
    exact ⟨_, final, first.append (.step (.textWaits settled) ⟨kept.1, nofun, kept.2,
      (ColdWildcardEgressEvents.append_empty _).symm, (List.append_nil _).symm⟩ (.done _ _ _)), kept⟩

/-- Every resume up to the last, each with its pull, its drain and its rounds. -/
theorem coldWildcardResolving_resume_run
    {start out : State} (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle start out)
    {history : ColdWildcardResolvingHistory}
    (startReady : ready start) (initial : history.At udp c₀ facts₀ n start.sockets) :
    ∃ calls final,
      ColdWildcardResolvingCalls driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready turnReady Round Pull
        .pull start history calls .ended out final ∧
      ready out ∧ final.At udp c₀ facts₀ n out.sockets := by
  induction run generalizing history with
  | @stop start finish set changed pulled phase =>
    obtain ⟨middle, reports, pull, midReady, atMid, added, lookupAdded, events, log⟩ :=
      laws.pull pulled startReady initial
    obtain ⟨calls, final, rest, outReady, atOut⟩ := coldWildcardResolving_phase_run laws
      (egress_phase_to_run (start := { start with sockets := set }) phase) midReady atMid
    exact ⟨_ :: calls, final, .step (.pull (added := added) (lookupAdded := lookupAdded) pulled pull)
      ⟨midReady, fun _ h => (by cases h), atMid, events, log⟩ rest, outReady, atOut⟩
  | @again start mid finish set changed pulled phase _ ih =>
    obtain ⟨middle, reports, pull, midReady, atMid, added, lookupAdded, events, log⟩ :=
      laws.pull pulled startReady initial
    obtain ⟨calls, h, first, nextReady, atNext⟩ := coldWildcardResolving_phase_run laws
      (egress_phase_to_run (start := { start with sockets := set }) phase) midReady atMid
    obtain ⟨more, final, rest, outReady, atOut⟩ := ih nextReady atNext
    exact ⟨_ :: (calls ++ more), final, .step (.pull (added := added) (lookupAdded := lookupAdded) pulled pull)
      ⟨midReady, fun _ h => (by cases h), atMid, events, log⟩ (first.append rest), outReady, atOut⟩

/-- The whole native egress loop. The transports were chosen at its start. -/
theorem coldWildcardResolving_egress_loop_run
    {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed)
    {history : ColdWildcardResolvingHistory}
    (startReady : ready start) (initial : history.At udp c₀ facts₀ n start.sockets) :
    ∃ tcpIdle calls final, EgressQueueChoice tcp start udpEmpty tcpIdle ∧
      ColdWildcardResolvingCalls driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready turnReady Round Pull
        (.drain before) start history calls .ended out final ∧
      ready out ∧ final.At udp c₀ facts₀ n out.sockets := by
  obtain ⟨tcpIdle, middle, resume, chosen, phase, rest⟩ := run
  obtain ⟨calls, h, first, midReady, atMid⟩ := coldWildcardResolving_phase_run laws phase startReady initial
  cases resume with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at rest
    subst rest
    exact ⟨tcpIdle, calls, h, chosen, first, midReady, atMid⟩
  | true =>
    simp only [↓reduceIte] at rest
    obtain ⟨more, final, after, outReady, atOut⟩ := coldWildcardResolving_resume_run laws rest midReady atMid
    exact ⟨tcpIdle, calls ++ more, final, chosen, first.append after, outReady, atOut⟩

#print axioms coldWildcardResolving_until_run
#print axioms coldWildcardResolving_until_blocked_run
#print axioms coldWildcardResolving_phase_run
#print axioms coldWildcardResolving_resume_run
#print axioms coldWildcardResolving_egress_loop_run

end StackGlue.Poll

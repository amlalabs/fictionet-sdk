import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedOutcome

/-! # Ordered indexed UDP evidence through native egress

The step laws apply to successful native round and retry-pull equations. The
iteration consumes the native finite run, including its stopping round and each
pre-pull before resumption. The initial lower drain and final TCP sweep require
no UDP step laws.
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- Ordered additions to the ordinary run, native pulls and wildcard events. -/
structure ColdWildcardEgressEvents where
  ordinary : List RetainedUdpEvent
  pulls : List UdpPullHistoryItem
  wildcards : List ColdWildcardEvent

def ColdWildcardEgressEvents.empty : ColdWildcardEgressEvents := ⟨[], [], []⟩

def ColdWildcardEgressEvents.append (left right : ColdWildcardEgressEvents) :
    ColdWildcardEgressEvents :=
  ⟨left.ordinary ++ right.ordinary, left.pulls ++ right.pulls,
    left.wildcards ++ right.wildcards⟩

@[simp] theorem ColdWildcardEgressEvents.append_empty (events : ColdWildcardEgressEvents) :
    events.append .empty = events := by
  cases events
  simp [append, empty]

theorem ColdWildcardEgressEvents.append_assoc (a b c : ColdWildcardEgressEvents) :
    (a.append b).append c = a.append (b.append c) := by
  cases a
  cases b
  cases c
  simp [append, List.append_assoc]

/-- The current tracker and refusal at a native state, with all three histories. -/
structure ColdWildcardEgressHistory where
  events : ColdWildcardEgressEvents
  tracked : List ColdWildcardTracked
  refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Resolution failure with a report already owed can reach the owing state.
The wildcard log is carried at both stages. Its additions are supplied by the
native step law, including steps that change between the two stages. -/
def ColdWildcardEgressHistory.At (history : ColdWildcardEgressHistory)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (set : Sockets) : Prop :=
  let mem := udp.fictionet_layer_udpmemoryMemoryInst
  set.udp.count = n ∧
    (ColdWildcardManyRel mem c₀ facts₀ n set.udp.udp history.events.ordinary
        history.events.pulls history.tracked history.refusal history.events.wildcards ∨
      ∃ q tagged, ColdWildcardManyOwingState mem c₀ facts₀ n set.udp.udp
        history.events.ordinary history.events.pulls q tagged history.tracked history.refusal)

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- An exact chronological extension at a returned socket set. -/
def ColdWildcardEgressHistory.Reaches (history : ColdWildcardEgressHistory)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (set : Sockets) : Prop :=
  ∃ (after : ColdWildcardEgressHistory) (added : ColdWildcardEgressEvents), after.At udp c₀ facts₀ n set ∧
    after.events = history.events.append added

theorem ColdWildcardEgressHistory.reaches_self {history : ColdWildcardEgressHistory}
    {set : Sockets} (initial : history.At udp c₀ facts₀ n set) :
    history.Reaches udp c₀ facts₀ n set :=
  ⟨history, .empty, initial, (ColdWildcardEgressEvents.append_empty _).symm⟩

private theorem ColdWildcardEgressHistory.append_eq
    {before middle finish : ColdWildcardEgressHistory}
    {first second : ColdWildcardEgressEvents}
    (firstEq : middle.events = before.events.append first)
    (secondEq : finish.events = middle.events.append second) :
    finish.events = before.events.append (first.append second) := by
  rw [secondEq, firstEq, ColdWildcardEgressEvents.append_assoc]

/-- The only staged assumptions: each actual scheduler round and each resumed
UDP pre-pull give their own ordered UDP updates at their precise writeback. -/
structure ColdWildcardEgressStepLaws
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty : Bool) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) : Prop where
  round : ∀ tcpIdle {start : State} {marked : Bool} {result : EgressAdvance State}
    {history : ColdWildcardEgressHistory},
    egressRound isIp udpEmpty tcpIdle driver now tcp udp start marked = ok result →
    history.At udp c₀ facts₀ n start.sockets →
    match result with
    | .next next _ => history.Reaches udp c₀ facts₀ n next.sockets
    | .stop finish _ _ => history.Reaches udp c₀ facts₀ n finish.sockets
  pull : ∀ {start : State} {ready : Sockets} {history : ColdWildcardEgressHistory},
    udpPulled udp start = ok ready →
    history.At udp c₀ facts₀ n start.sockets →
    history.Reaches udp c₀ facts₀ n ready

variable (laws : ColdWildcardEgressStepLaws (R := R) (MB := MB)
  driver now tcp udp isIp udpEmpty c₀ facts₀ n)

include laws

theorem coldWildcardMany_until_run
    {start out : State} {before changed : Bool} {ended : EgressEnd}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp)
      start before out changed ended)
    {history : ColdWildcardEgressHistory} (initial : history.At udp c₀ facts₀ n start.sockets) :
    history.Reaches udp c₀ facts₀ n out.sockets := by
  induction run generalizing history with
  | stop done => exact laws.round tcpIdle done initial
  | next advanced _ ih =>
    obtain ⟨middle, first, atMiddle, firstEq⟩ := laws.round tcpIdle advanced initial
    obtain ⟨finish, second, atFinish, secondEq⟩ := ih atMiddle
    exact ⟨finish, first.append second, atFinish, ColdWildcardEgressHistory.append_eq firstEq secondEq⟩

/-- Native lower egress replaces the IP stack and device, leaving sockets
intact both at an immediate Full stop and before the first transport round. -/
theorem coldWildcardMany_until_blocked_run
    {start out : State} {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    {history : ColdWildcardEgressHistory} (initial : history.At udp c₀ facts₀ n start.sockets) :
    history.Reaches udp c₀ facts₀ n out.sockets := by
  refine run.keeps (fun run => ?_) fun _ kept => kept
  cases run with
  | full lower => exact ColdWildcardEgressHistory.reaches_self initial
  | ready lower turns => exact coldWildcardMany_until_run laws turns initial

theorem coldWildcardMany_resume_run
    {start out : State} (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle start out)
    {history : ColdWildcardEgressHistory} (initial : history.At udp c₀ facts₀ n start.sockets) :
    history.Reaches udp c₀ facts₀ n out.sockets := by
  induction run generalizing history with
  | @stop start finish ready changed pulled phase =>
    obtain ⟨middle, first, atMiddle, firstEq⟩ := laws.pull pulled initial
    obtain ⟨final, second, atFinal, secondEq⟩ := coldWildcardMany_until_blocked_run laws
      (egress_phase_to_run (start := { start with sockets := ready }) phase) atMiddle
    exact ⟨final, first.append second, atFinal, ColdWildcardEgressHistory.append_eq firstEq secondEq⟩
  | @again start mid finish ready changed pulled phase rest ih =>
    obtain ⟨prepared, pullEvents, atPrepared, pullEq⟩ := laws.pull pulled initial
    obtain ⟨middle, phaseEvents, atMiddle, phaseEq⟩ := coldWildcardMany_until_blocked_run laws
      (egress_phase_to_run (start := { start with sockets := ready }) phase) atPrepared
    obtain ⟨final, restEvents, atFinal, restEq⟩ := ih atMiddle
    exact ⟨final, (pullEvents.append phaseEvents).append restEvents, atFinal,
      ColdWildcardEgressHistory.append_eq (ColdWildcardEgressHistory.append_eq pullEq phaseEq) restEq⟩

/-- The selected native egress loop, including any number of resumptions,
reaches the live indexed UDP state with logs in its execution order. -/
theorem coldWildcardMany_egress_loop_run
    {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed)
    {history : ColdWildcardEgressHistory} (initial : history.At udp c₀ facts₀ n start.sockets) :
    history.Reaches udp c₀ facts₀ n out.sockets := by
  obtain ⟨idle, middle, resume, _, phase, rest⟩ := run
  obtain ⟨middleHistory, first, atMiddle, firstEq⟩ :=
    coldWildcardMany_until_blocked_run laws phase initial
  cases resume with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at rest
    subst rest
    exact ⟨middleHistory, first, atMiddle, firstEq⟩
  | true =>
    simp only [↓reduceIte] at rest
    obtain ⟨finish, second, atFinish, secondEq⟩ := coldWildcardMany_resume_run laws rest atMiddle
    exact ⟨finish, first.append second, atFinish, ColdWildcardEgressHistory.append_eq firstEq secondEq⟩

omit laws

/-- Native closing paths write back TCP only, including a touched TCP set with
a pending settling pass. -/
theorem coldWildcard_finish_egress_poll_udp {before after : Sockets} {swept : Bool}
    (finish : sockets.upper.SocketSet.finish_egress_poll tcp udp before = ok (swept, after)) :
    after.udp = before.udp := by
  unfold sockets.upper.SocketSet.finish_egress_poll at finish
  cases touched : before.tcp.touched with
  | false =>
    rw [touched, ite_eq_right Bool.false_ne_true] at finish
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj finish)
    rfl
  | true =>
    rw [touched, ite_eq_left rfl] at finish
    obtain ⟨⟨_, _, _⟩, _, finish⟩ := Library.bind_ok_inv finish
    simp only [Std.uncurry_apply_pair] at finish
    cases pending : before.tcp.pending with
    | false =>
      rw [pending, ite_eq_right Bool.false_ne_true] at finish
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj finish)
      rfl
    | true =>
      rw [pending, ite_eq_left rfl] at finish
      obtain ⟨⟨_, _⟩, _, finish⟩ := Library.bind_ok_inv finish
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj finish)
      rfl

include laws

/-- The actual frame-cycle result preserves the exact egress history through
its native final sweep and returns the result classified by the native bits. -/
theorem coldWildcardMany_finish_frame_cycle
    {start out : State} {received : Bool} {answer : iface.PollResult}
    (returned : iface.InterfaceOf.finish_frame_cycle isIp driver tcp udp
      start.ifaceState now start.dev start.sockets received udpEmpty = ok (answer, out.toTuple))
    {history : ColdWildcardEgressHistory} (initial : history.At udp c₀ facts₀ n start.sockets) :
    ∃ mid changed swept,
      EgressLoopRun driver now tcp udp isIp udpEmpty start mid received changed ∧
      sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets) ∧
      iface.poll_result_of (changed || swept) = ok answer ∧
      mid.ifaceState = out.ifaceState ∧ mid.dev = out.dev ∧
      out.sockets.udp = mid.sockets.udp ∧ history.Reaches udp c₀ facts₀ n out.sockets := by
  obtain ⟨mid, changed, swept, run, finish, result, ifaceEq, devEq⟩ :=
    finish_frame_cycle_iff.mp returned
  have sameUdp := coldWildcard_finish_egress_poll_udp finish
  obtain ⟨final, added, atFinal, historyEq⟩ := coldWildcardMany_egress_loop_run laws run initial
  refine ⟨mid, changed, swept, run, finish, result, ifaceEq, devEq, sameUdp,
    final, added, ?_, historyEq⟩
  unfold ColdWildcardEgressHistory.At at *
  rw [sameUdp]
  exact atFinal

#print axioms coldWildcardMany_until_run
#print axioms coldWildcardMany_until_blocked_run
#print axioms coldWildcardMany_resume_run
#print axioms coldWildcardMany_egress_loop_run
#print axioms coldWildcard_finish_egress_poll_udp
#print axioms coldWildcardMany_finish_frame_cycle

end StackGlue.Poll

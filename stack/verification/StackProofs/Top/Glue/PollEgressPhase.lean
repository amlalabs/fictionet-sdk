import FictionetStack.Groups.iface_InterfaceOf_finish_frame_cycle
import Library
import StackProofs.Effect.Tx.Memory
import StackProofs.Lemmas.StackMemory
import StackProofs.Top.Glue.LowerDrain
import StackProofs.Top.Glue.PollEgressRun
import StackProofs.Top.Glue.PollEgressResume

/-! Egress starts by draining lower output. Only a continuing lower drain
can enter the transport scheduler. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

/-- The state with IP's part replaced. -/
abbrev EgressState.withIp (s : EgressState R MB D TM UM TE UE B G C O U P Rows Addr)
    (ip : StackEffect.StackIp R MB) : EgressState R MB D TM UM TE UE B G C O U P Rows Addr :=
  { s with ifaceState := { s.ifaceState with stack := { s.ifaceState.stack with ip } } }

/-- The initial lower drain either ends the phase or feeds the scheduler.
The lower phase does not touch the typed socket set. -/
inductive UntilBlockedRun
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool) :
    EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Bool →
      EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Bool → Bool → Prop
  /-- The device was full. IP is not asked when it refused the link's own frame, so the
  reassemblies past their deadline end here. -/
  | full {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      {stack : Stack R MB} {ip : StackEffect.StackIp R MB} {dev : D} {before changed : Bool}
      (lower : LowerDrain driver now start.ifaceState.stack start.dev before stack dev false changed)
      (ended : fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) stack.ip stack.last_now = ok ip) :
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before
        { start with ifaceState := { start.ifaceState with stack := { stack with ip } }, dev } changed false
  | ready {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      {stack : Stack R MB} {dev : D} {before after changed resume : Bool}
      (lower : LowerDrain driver now start.ifaceState.stack start.dev before stack dev true after)
      (turns : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp)
        { start with ifaceState := { start.ifaceState with stack }, dev } after out changed resume) :
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume

theorem egress_phase_of_run
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {before changed resume : Bool}
    (run : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    iface.egress.InterfaceOf.egress_until_blocked isIp udpEmpty tcpIdle driver tcp udp
      start.ifaceState now start.dev start.sockets before = ok ((changed, resume), out.toTuple) := by
  unfold iface.egress.InterfaceOf.egress_until_blocked
  cases run with
  | full lower ended =>
    simp only [lower_drain_of_run lower, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true,
      ↓reduceIte, EgressState.toTuple]
    exact (congrArg (· >>= _) ended).trans (Std.bind_ok ..)
  | ready lower turns =>
    simp only [lower_drain_of_run lower, Std.bind_ok, uncurry_apply_pair, ↓reduceIte,
      egress_until_blocked_of_run turns, EgressState.toTuple]

theorem egress_phase_to_run
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {before changed resume : Bool}
    (returned : iface.egress.InterfaceOf.egress_until_blocked isIp udpEmpty tcpIdle driver tcp udp
      start.ifaceState now start.dev start.sockets before = ok ((changed, resume), out.toTuple)) :
    UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume := by
  unfold iface.egress.InterfaceOf.egress_until_blocked at returned
  obtain ⟨⟨continues, state, dev, marked⟩, read, rest⟩ := Library.bind_ok_inv returned
  have lower := lower_drain_to_run read
  have frame : { start.ifaceState with stack := state.stack } = state := by
    have same := Library.ok_inj ((lower_drain_of_run lower).symm.trans read)
    exact congrArg (fun result => result.2.1) same
  cases continues with
  | false =>
    obtain ⟨ip, ended, rest⟩ := Library.bind_ok_inv rest
    have same := Library.ok_inj rest
    have bits := congrArg Prod.fst same
    have tail := congrArg Prod.snd same
    have stateEq : { start with ifaceState := { start.ifaceState with stack := { state.stack with ip } }, dev } = out := by
      rw [show ({ start.ifaceState with stack := { state.stack with ip } } : iface.InterfaceOf R MB) =
        { state with stack := { state.stack with ip } } from
          congrArg (fun s : iface.InterfaceOf R MB => { s with stack := { state.stack with ip } }) frame]
      cases out
      simp only [EgressState.toTuple, Prod.mk.injEq] at tail
      obtain ⟨rfl, rfl, rfl⟩ := tail
      rfl
    have ⟨rfl, rfl⟩ := Prod.mk.inj bits
    rw [← stateEq]
    exact .full lower ended
  | true =>
    change iface.egress.InterfaceOf.egress_until_blocked_loop isIp udpEmpty tcpIdle driver tcp udp
      state now dev start.sockets marked = _ at rest
    refine .ready lower ?_
    have run := egress_until_blocked_to_run state dev start.sockets marked _ rest
    rw [frame]
    cases out
    exact run

/-- Each resume pre-pull is followed by a blocking phase. Only a returned
resume bit requires a smaller rank, and the last phase retains its writeback. -/
theorem ResumeRun.of_progress
    {Rank : Type} {below : Rank → Rank → Prop} (wf : WellFounded below)
    (inv : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop)
    (rank : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Rank)
    (progress : ∀ start, inv start →
      ∃ ready out changed resume, pullAfterRetry udp start = ok ready ∧
        UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle { start with sockets := ready }
          true out changed resume ∧ inv out ∧ (resume = true → below (rank out) (rank start)))
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} (live : inv start) :
    ∃ out, ResumeRun driver now tcp udp isIp udpEmpty tcpIdle start out ∧ inv out := by
  suffices ∀ r state, rank state = r → inv state →
      ∃ out, ResumeRun driver now tcp udp isIp udpEmpty tcpIdle state out ∧ inv out from
    this _ start rfl live
  intro r
  induction r using wf.induction with
  | h r ih =>
    intro state atRank live
    obtain ⟨ready, out, changed, resume, pulled, phase, preserved, smaller⟩ := progress state live
    have result := egress_phase_of_run phase
    cases resume with
    | false =>
      exact ⟨out, .stop pulled result, preserved⟩
    | true =>
      obtain ⟨final, rest, kept⟩ := ih _ (atRank ▸ smaller rfl) out rfl preserved
      exact ⟨final, .again pulled result rest, kept⟩

#print axioms ResumeRun.of_progress

/-- A queue-specialized egress call has an initial blocking phase and, if
asked by that phase, the subsequent resume run. It returns the changed
bit of the first phase even when it resumes. -/
theorem egress_for_queues_iff
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {before changed : Bool} :
    iface.egress.InterfaceOf.egress_for_queues isIp udpEmpty tcpIdle driver tcp udp
      start.ifaceState now start.dev start.sockets before = ok (changed, out.toTuple) ↔
    ∃ mid resume, UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before mid changed resume ∧
      if resume then ResumeRun driver now tcp udp isIp udpEmpty tcpIdle mid out else out = mid := by
  unfold iface.egress.InterfaceOf.egress_for_queues
  constructor
  · intro returned
    obtain ⟨⟨⟨marked, resume⟩, state, dev, sockets⟩, phase, rest⟩ := Library.bind_ok_inv returned
    let mid := (⟨state, dev, sockets⟩ : EgressState R MB D TM UM TE UE B G C O U P Rows Addr)
    have rounds := egress_phase_to_run (out := mid) phase
    cases resume with
    | false =>
      change ok (marked, mid.toTuple) = ok (changed, out.toTuple) at rest
      have same := Library.ok_inj rest
      have hmarked : marked = changed := congrArg Prod.fst same
      have hstate : out = mid := by
        cases out
        simp only [mid, EgressState.toTuple, Prod.mk.injEq] at same
        obtain ⟨_, rfl, rfl, rfl⟩ := same
        rfl
      exact ⟨mid, false, hmarked ▸ rounds, hstate⟩
    | true =>
      change Std.bind (iface.egress.InterfaceOf.resume_egress_loop isIp udpEmpty tcpIdle driver tcp udp
        state now dev sockets) _ = _ at rest
      obtain ⟨⟨state', dev', sockets'⟩, resumed, result⟩ := Library.bind_ok_inv rest
      have same : (marked, state', dev', sockets') = (changed, out.toTuple) := Library.ok_inj result
      simp only [EgressState.toTuple, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same
      refine ⟨mid, true, rounds, ?_⟩
      have run := resume_egress_to_run state dev sockets _ resumed
      cases out
      exact run
  · rintro ⟨mid, resume, rounds, finished⟩
    rw [egress_phase_of_run rounds, Std.bind_ok, uncurry_apply_pair]
    cases resume with
    | false =>
      cases finished
      rfl
    | true =>
      have resumed := resume_egress_of_run finished
      simp only [EgressState.toTuple, uncurry_apply_pair, ↓reduceIte,
        iface.egress.InterfaceOf.resume_egress, resumed, Std.bind_ok]

#print axioms egress_for_queues_iff

/-- Queue selection records the TCP readiness read only when UDP is active. -/
def EgressQueueChoice
    (tcp : sockets.TcpMemory TM TE B G C O)
    (start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr)
    (udpEmpty tcpIdle : Bool) : Prop :=
  if udpEmpty then tcpIdle = false
  else ∃ tick, Stack.impl.last_now start.ifaceState.stack = ok tick ∧
    sockets.tcp.TcpSockets.egress_due tcp start.sockets.tcp tick = ok (!tcpIdle)

/-- The initial lower drain, scheduler and optional resume at the selected queues. -/
def EgressLoopRun
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty : Bool)
    (start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr)
    (before changed : Bool) : Prop :=
  ∃ tcpIdle mid resume, EgressQueueChoice tcp start udpEmpty tcpIdle ∧
    UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before mid changed resume ∧
    if resume then ResumeRun driver now tcp udp isIp udpEmpty tcpIdle mid out else out = mid

theorem egress_loop_iff
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {before changed : Bool} :
    iface.egress.InterfaceOf.egress_loop isIp driver tcp udp
      start.ifaceState now start.dev start.sockets before udpEmpty = ok (changed, out.toTuple) ↔
    EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed := by
  unfold iface.egress.InterfaceOf.egress_loop EgressLoopRun
  cases udpEmpty with
  | true =>
    simp only [↓reduceIte, EgressQueueChoice, egress_for_queues_iff]
    constructor
    · rintro ⟨mid, resume, phase, finish⟩
      exact ⟨false, mid, resume, rfl, phase, finish⟩
    · rintro ⟨idle, mid, resume, rfl, phase, finish⟩
      exact ⟨mid, resume, phase, finish⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, EgressQueueChoice]
    constructor
    · intro returned
      obtain ⟨tick, clock, rest⟩ := Library.bind_ok_inv returned
      obtain ⟨due, read, rest⟩ := Library.bind_ok_inv rest
      cases due with
      | false =>
        obtain ⟨mid, resume, phase, finish⟩ := egress_for_queues_iff.mp rest
        exact ⟨true, mid, resume, ⟨tick, clock, read⟩, phase, finish⟩
      | true =>
        obtain ⟨mid, resume, phase, finish⟩ := egress_for_queues_iff.mp rest
        exact ⟨false, mid, resume, ⟨tick, clock, read⟩, phase, finish⟩
    · rintro ⟨idle, mid, resume, ⟨tick, clock, read⟩, phase, finish⟩
      rw [clock, Std.bind_ok, read, Std.bind_ok]
      cases idle <;> exact egress_for_queues_iff.mpr ⟨mid, resume, phase, finish⟩

theorem finish_frame_cycle_iff
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {received : Bool} {answer : iface.PollResult} :
    iface.InterfaceOf.finish_frame_cycle isIp driver tcp udp
      start.ifaceState now start.dev start.sockets received udpEmpty = ok (answer, out.toTuple) ↔
    ∃ mid changed swept,
      EgressLoopRun driver now tcp udp isIp udpEmpty start mid received changed ∧
      sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets) ∧
      iface.poll_result_of (changed || swept) = ok answer ∧
      mid.ifaceState = out.ifaceState ∧ mid.dev = out.dev := by
  unfold iface.InterfaceOf.finish_frame_cycle
  constructor
  · intro returned
    obtain ⟨⟨changed, state, dev, sockets⟩, loop, rest⟩ := Library.bind_ok_inv returned
    obtain ⟨⟨swept, sockets'⟩, sweep, rest⟩ := Library.bind_ok_inv rest
    obtain ⟨result, read, rest⟩ := Library.bind_ok_inv rest
    have same := Library.ok_inj rest
    simp only [EgressState.toTuple, Prod.mk.injEq] at same
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same
    exact ⟨⟨_, _, sockets⟩, changed, swept, egress_loop_iff.mp loop, sweep, read, rfl, rfl⟩
  · rintro ⟨mid, changed, swept, loop, sweep, read, state, dev⟩
    simp only [egress_loop_iff.mpr loop, EgressState.toTuple, Std.bind_ok, uncurry_apply_pair,
      sweep, read, state, dev]

#print axioms egress_loop_iff
#print axioms finish_frame_cycle_iff

end StackGlue.Poll

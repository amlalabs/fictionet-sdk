import StackProofs.Effect.Stack.LastNow
import FictionetStack.Groups.iface_InterfaceOf_finish_frame_cycle
import Library
import StackProofs.Top.Glue.PollEgressResume

/-! # The whole egress loop

A phase over the queues that were chosen, and the phases it asks to take again. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

/-- A queue-specialized egress call has an initial blocking phase and, if
asked by that phase, the subsequent resume run. It returns the changed
bit of the first phase even when it resumes. -/
theorem egress_for_queues_iff
    {start out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
    {before changed : Bool} :
    iface.egress.InterfaceOf.egress_for_queues isIp udpEmpty tcpIdle lm.mem im.mem driver tcp udp
      start.ifaceState now start.dev start.sockets before = ok (changed, out.toTuple) ↔
    ∃ mid resume, PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before mid changed resume ∧
      if resume then ResumeRun driver now tcp udp isIp mid out else out = mid := by
  unfold iface.egress.InterfaceOf.egress_for_queues
  constructor
  · intro returned
    obtain ⟨⟨⟨marked, resume⟩, state, dev, sockets⟩, phase, rest⟩ := Library.bind_ok_inv returned
    let mid := (⟨state, dev, sockets⟩ : EgressState lm im D TM UM TE UE B G C O U P Rows Addr)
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
      change Std.bind (iface.egress.InterfaceOf.resume_egress_loop isIp lm.mem im.mem driver tcp udp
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
    (start : EgressState lm im D TM UM TE UE B G C O U P Rows Addr)
    (udpEmpty tcpIdle : Bool) : Prop :=
  if udpEmpty then tcpIdle = false
  else ∃ tick, Stack.impl.last_now lm.mem im.mem start.ifaceState.stack = ok tick ∧
    sockets.tcp.TcpSockets.egress_due tcp start.sockets.tcp tick = ok (!tcpIdle)

/-- The state the loop's first phase starts in: in this egress no packet has stayed inside
the host yet, and the device took no frame. -/
abbrev EgressState.begun (start : EgressState lm im D TM UM TE UE B G C O U P Rows Addr) :
    EgressState lm im D TM UM TE UE B G C O U P Rows Addr :=
  { start with ifaceState := { start.ifaceState with local_turns := 0#u8, stack.sent := false } }

/-- The initial lower drain, scheduler and optional resume at the selected queues. -/
def EgressLoopRun
    (driver : device.Device D) (now : fictionet_core.Time)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty : Bool)
    (start out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr)
    (before changed : Bool) : Prop :=
  ∃ tcpIdle mid resume, EgressQueueChoice tcp start udpEmpty tcpIdle ∧
    PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start.begun before mid changed resume ∧
    if resume then ResumeRun driver now tcp udp isIp mid out else out = mid

/-- What every pull phase and every phase of egress keeps, the loop keeps. -/
theorem EgressLoopRun.keeps
    {Rel : EgressState lm im D TM UM TE UE B G C O U P Rows Addr → EgressState lm im D TM UM TE UE B G C O U P Rows Addr → Prop}
    (trans : ∀ {a b c}, Rel a b → Rel b c → Rel a c)
    (pull : ∀ {s : EgressState lm im D TM UM TE UE B G C O U P Rows Addr} {quiet face set},
      iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s.ifaceState s.sockets = ok (quiet, face, set) → Rel s ⟨face, s.dev, set⟩)
    (phase : ∀ {empty idle : Bool} {a b : EgressState lm im D TM UM TE UE B G C O U P Rows Addr} {before changed resume},
      PhaseRun driver now tcp udp isIp empty idle a before b changed resume → Rel a b)
    {start out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) : Rel start.begun out := by
  obtain ⟨_, _, resume, _, first, rest⟩ := run
  cases resume with
  | false => cases rest; exact phase first
  | true => exact trans (phase first) (rest.keeps (Rel := Rel) trans pull phase)

theorem egress_loop_iff
    {start out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
    {before changed : Bool} :
    iface.egress.InterfaceOf.egress_loop isIp lm.mem im.mem driver tcp udp
      start.ifaceState now start.dev start.sockets before udpEmpty = ok (changed, out.toTuple) ↔
    EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed := by
  unfold iface.egress.InterfaceOf.egress_loop EgressLoopRun
  cases udpEmpty with
  | true =>
    simp only [↓reduceIte, EgressQueueChoice]
    constructor
    · intro returned
      obtain ⟨mid, resume, phase, finish⟩ := (egress_for_queues_iff (start := start.begun)).mp returned
      exact ⟨false, mid, resume, rfl, phase, finish⟩
    · rintro ⟨idle, mid, resume, rfl, phase, finish⟩
      exact (egress_for_queues_iff (start := start.begun)).mpr ⟨mid, resume, phase, finish⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, EgressQueueChoice]
    constructor
    · intro returned
      obtain ⟨tick, clock, rest⟩ := Library.bind_ok_inv returned
      obtain ⟨due, read, rest⟩ := Library.bind_ok_inv rest
      cases due with
      | false =>
        obtain ⟨mid, resume, phase, finish⟩ := (egress_for_queues_iff (start := start.begun)).mp rest
        exact ⟨true, mid, resume, ⟨tick, clock, read⟩, phase, finish⟩
      | true =>
        obtain ⟨mid, resume, phase, finish⟩ := (egress_for_queues_iff (start := start.begun)).mp rest
        exact ⟨false, mid, resume, ⟨tick, clock, read⟩, phase, finish⟩
    · rintro ⟨idle, mid, resume, ⟨tick, clock, read⟩, phase, finish⟩
      obtain rfl := Library.ok_inj ((StackEffect.last_now_eq _).symm.trans clock)
      rw [StackEffect.last_now_eq, Std.bind_ok, read, Std.bind_ok]
      cases idle <;> exact (egress_for_queues_iff (start := start.begun)).mpr ⟨mid, resume, phase, finish⟩

theorem finish_frame_cycle_iff
    {start out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
    {received : Bool} {answer : iface.PollResult} :
    iface.InterfaceOf.finish_frame_cycle isIp lm.mem im.mem driver tcp udp
      start.ifaceState now start.dev start.sockets received udpEmpty = ok (answer, out.toTuple) ↔
    ∃ mid changed swept,
      EgressLoopRun driver now tcp udp isIp udpEmpty start mid received changed ∧
      sockets.upper.SocketSet.end_egress_poll tcp udp mid.sockets mid.ifaceState.stack.last_now =
        ok (swept, out.sockets) ∧
      iface.poll_result_of (changed || swept) = ok answer ∧
      mid.ifaceState = out.ifaceState ∧ mid.dev = out.dev := by
  unfold iface.InterfaceOf.finish_frame_cycle
  constructor
  · intro returned
    obtain ⟨⟨changed, state, dev, sockets⟩, loop, rest⟩ := Library.bind_ok_inv returned
    obtain ⟨_, clock, rest⟩ := Library.bind_ok_inv rest
    obtain rfl := Library.ok_inj ((StackEffect.last_now_eq _).symm.trans clock)
    obtain ⟨⟨swept, sockets'⟩, sweep, rest⟩ := Library.bind_ok_inv rest
    obtain ⟨result, read, rest⟩ := Library.bind_ok_inv rest
    have same := Library.ok_inj rest
    simp only [EgressState.toTuple, Prod.mk.injEq] at same
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same
    exact ⟨⟨_, _, sockets⟩, changed, swept, egress_loop_iff.mp loop, sweep, read, rfl, rfl⟩
  · rintro ⟨mid, changed, swept, loop, sweep, read, state, dev⟩
    rw [state] at sweep
    simp only [egress_loop_iff.mpr loop, EgressState.toTuple, Std.bind_ok, uncurry_apply_pair,
      StackEffect.last_now_eq, sweep, read, state, dev]

#print axioms egress_loop_iff
#print axioms finish_frame_cycle_iff

end StackGlue.Poll

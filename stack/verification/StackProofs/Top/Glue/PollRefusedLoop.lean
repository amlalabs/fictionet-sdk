import StackProofs.Top.Glue.PollRefusedRoundCalls
import StackProofs.Top.Glue.PollRefusedLoopRun

/-! # No refused ask in the egress loop, exactly when no step answered Full

Round by round over the literal `EgressLoopRun`: the run has its `EgressLoopAnswered`, and
with the entries its recorded run leaves, none of the calls is `.noRoom` exactly when that
says no lower step, no drain and no turn answered Full. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

theorem egress_rounds_answered {start out : State} {before changed : Bool} {ended : EgressEnd}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) start before out changed ended) :
    ∃ noFull, EgressRoundsAnswered isIp udpEmpty tcpIdle driver now tcp udp start before out changed ended noFull ∧
      PublicAnsweredRun driver now start.dev out.dev (noFull = true) fun a b =>
        UntilRun (egressRound isIp udpEmpty tcpIdle (recordingDevice driver) now tcp udp) (start.recorded a) before
          (out.recorded b) changed ended := by
  induction run with
  | stop done =>
    obtain ⟨noFull, round, calls⟩ := egress_round_answered done
    exact ⟨noFull, .stop round, calls.imp Iff.rfl fun _ _ => .stop⟩
  | next advanced _ ih =>
    obtain ⟨noFull, round, calls⟩ := egress_round_answered advanced
    obtain ⟨later, rounds, more⟩ := ih
    exact ⟨noFull && later, .next round rounds, calls.then more noFull_and fun _ _ _ => .next⟩

theorem until_blocked_answered {start out : State} {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    ∃ noFull, EgressPhaseAnswered driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume noFull ∧
      PublicAnsweredRun driver now start.dev out.dev (noFull = true) fun a b =>
        PhaseRun (recordingDevice driver) now tcp udp isIp udpEmpty tcpIdle (start.recorded a) before
          (out.recorded b) changed resume := by
  obtain ⟨mid, ended, run, settled, rfl⟩ := run
  rw [EgressEnd.settle_dev settled]
  cases run with
  | full lower ended =>
    exact ⟨false, .full lower ended settled, (lower_drain_answered lower).imp Iff.rfl
      fun a b again => ⟨_, _, .full (start := start.recorded a) again ended, EgressEnd.settle_recorded settled b, rfl⟩⟩
  | ready lower turns =>
    obtain ⟨noFull, rounds, calls⟩ := egress_rounds_answered turns
    exact ⟨noFull, .ready lower rounds settled, (lower_drain_answered lower).then calls ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
      fun a _ b again rest =>
        ⟨_, _, .ready (start := start.recorded a) again rest, EgressEnd.settle_recorded settled b, rfl⟩⟩

private theorem pulled_on_recording {start : State}
    {ready : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (pulled : udpPulled udp start = ok ready) (l : List (PublicDeviceEntry D)) :
    udpPulled udp (start.recorded l) = ok ready := pulled

theorem resume_answered {start out : State} (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle start out) :
    ∃ noFull, EgressResumeAnswered driver now tcp udp isIp udpEmpty tcpIdle start out noFull ∧
      PublicAnsweredRun driver now start.dev out.dev (noFull = true) fun a b =>
        ResumeRun (recordingDevice driver) now tcp udp isIp udpEmpty tcpIdle (start.recorded a) (out.recorded b) := by
  have phased {start finish : State} {ready : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {changed resume : Bool}
      (phase : iface.egress.InterfaceOf.egress_until_blocked isIp udpEmpty tcpIdle driver tcp udp
        start.ifaceState now start.dev ready true = ok ((changed, resume), finish.toTuple)) :
      ∃ noFull, EgressPhaseAnswered driver now tcp udp isIp udpEmpty tcpIdle { start with sockets := ready } true
          finish changed resume noFull ∧
        PublicAnsweredRun driver now start.dev finish.dev (noFull = true) fun a b =>
          iface.egress.InterfaceOf.egress_until_blocked isIp udpEmpty tcpIdle (recordingDevice driver) tcp udp
            start.ifaceState now (start.dev, a) ready true = ok ((changed, resume), (finish.recorded b).toTuple) := by
    obtain ⟨noFull, answered, calls⟩ :=
      until_blocked_answered (egress_phase_to_run (start := { start with sockets := ready }) phase)
    exact ⟨noFull, answered, calls.imp Iff.rfl fun _ _ again => egress_phase_of_run again⟩
  induction run with
  | stop pulled phase =>
    obtain ⟨noFull, answered, calls⟩ := phased phase
    exact ⟨noFull, .stop pulled answered, calls.imp Iff.rfl
      fun a _ again => .stop (pulled_on_recording pulled a) again⟩
  | again pulled phase _ ih =>
    obtain ⟨noFull, answered, calls⟩ := phased phase
    obtain ⟨later, more, rest⟩ := ih
    exact ⟨noFull && later, .again pulled answered more, calls.then rest noFull_and
      fun a _ _ again rest => .again (pulled_on_recording pulled a) again rest⟩

/-- The whole egress loop. With the entries its recorded run leaves: none of the calls is
`.noRoom` exactly when no lower step, no drain and no turn of the loop answered Full. -/
theorem egress_loop_answered {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    ∃ noFull, EgressLoopAnswered driver now tcp udp isIp udpEmpty start out before changed noFull ∧
      PublicAnsweredRun driver now start.dev out.dev (noFull = true) fun a b =>
        EgressLoopRun (recordingDevice driver) now tcp udp isIp udpEmpty (start.recorded a) (out.recorded b) before
          changed := by
  obtain ⟨tcpIdle, mid, resume, choice, blocking, tail⟩ := run
  obtain ⟨noFull, phase, first⟩ := until_blocked_answered blocking
  cases resume with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at tail
    subst tail
    exact ⟨noFull, .once choice phase,
      first.imp Iff.rfl fun _ b again => ⟨tcpIdle, out.recorded b, false, choice, again, rfl⟩⟩
  | true =>
    obtain ⟨later, resumed, rest⟩ := resume_answered tail
    exact ⟨noFull && later, .resumed choice phase resumed, first.then rest noFull_and
      fun _ b _ again more => ⟨tcpIdle, mid.recorded b, true, choice, again, more⟩⟩

#print axioms egress_rounds_answered
#print axioms until_blocked_answered
#print axioms resume_answered
#print axioms egress_loop_answered

end StackGlue.Poll

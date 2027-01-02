import StackProofs.Top.Glue.PollRefusedDrain
import StackProofs.Top.Glue.PollRefusedRoundCalls
import StackProofs.Top.Glue.PollRefusedLoopRun

/-! # No refused ask in the egress loop, exactly when its run says so

Round by round over the literal `EgressLoopRun`: the run has its `EgressLoopAnswered`, and
with the entries its recorded run leaves, none of the calls is `.noRoom` exactly when that
says so. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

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

/-- The middle of a phase, and with what comes before and after it the phase. -/
theorem until_blocked_run_answered {begins mid : State} {before marked : Bool} {ended : EgressEnd}
    (run : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle begins before mid marked ended) :
    ∃ noFull, (∀ {start out changed resume}, PhaseSettles tcp udp start begins →
        ended.settle tcp udp mid marked = ok ((changed, resume), out) →
        EgressPhaseAnswered driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume noFull) ∧
      PublicAnsweredRun driver now begins.dev mid.dev (noFull = true) fun a b =>
        UntilBlockedRun (recordingDevice driver) now tcp udp isIp udpEmpty tcpIdle (begins.recorded a) before
          (mid.recorded b) marked ended := by
  cases run with
  | full lower =>
    obtain ⟨noFull, -, place, calls⟩ := lower_drain_answered lower
    refine ⟨noFull, fun begins settled => ?_, calls.imp Iff.rfl fun _ _ => .full⟩
    obtain rfl := EgressEnd.full_stops settled
    exact .full begins lower (place · rfl) settled
  | again lower =>
    exact ⟨true, (.again · lower), ((lower_drain_answered lower).unrefused nofun).imp ⟨fun _ => rfl, fun _ => trivial⟩
      fun _ _ => .again⟩
  | ready lower turns =>
    obtain ⟨noFull, rounds, calls⟩ := egress_rounds_answered turns
    exact ⟨noFull, (.ready · lower rounds), ((lower_drain_answered lower).unrefused nofun).then calls
      ⟨And.right, fun h => ⟨trivial, h⟩⟩ fun _ _ _ => .ready⟩

theorem until_blocked_answered {start out : State} {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    ∃ noFull, EgressPhaseAnswered driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume noFull ∧
      PublicAnsweredRun driver now start.dev out.dev (noFull = true) fun a b =>
        PhaseRun (recordingDevice driver) now tcp udp isIp udpEmpty tcpIdle (start.recorded a) before
          (out.recorded b) changed resume := by
  obtain ⟨_, _, _, _, ⟨call⟩, run, settled⟩ := run
  obtain ⟨noFull, phase, calls⟩ := until_blocked_run_answered run
  rw [(EgressEnd.settle_beside settled).1]
  exact ⟨noFull, phase ⟨call⟩ settled, calls.imp Iff.rfl fun a b again =>
    ⟨_, _, _, _, .mk (start := start.recorded a) call, again, EgressEnd.settle_recorded settled b⟩⟩

theorem resume_answered {start out : State} (run : ResumeRun driver now tcp udp isIp start out) :
    ∃ noFull, EgressResumeAnswered driver now tcp udp isIp start out noFull ∧
      PublicAnsweredRun driver now start.dev out.dev (noFull = true) fun a b =>
        ResumeRun (recordingDevice driver) now tcp udp isIp (start.recorded a) (out.recorded b) := by
  induction run with
  | @stop start _ _ _ _ _ pulled phase =>
    obtain ⟨noFull, answered, calls⟩ := until_blocked_answered phase
    exact ⟨noFull, .stop pulled answered, calls.imp Iff.rfl
      fun a _ again => .stop (start := start.recorded a) pulled again⟩
  | @again start _ _ _ _ _ _ pulled phase _ ih =>
    obtain ⟨noFull, answered, calls⟩ := until_blocked_answered phase
    obtain ⟨later, more, rest⟩ := ih
    exact ⟨noFull && later, .again pulled answered more, calls.then rest noFull_and
      fun a _ _ again rest => .again (start := start.recorded a) pulled again rest⟩

/-- The whole egress loop. With the entries its recorded run leaves: none of the calls is
`.noRoom` exactly when the answered loop says that the device refused nothing. -/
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

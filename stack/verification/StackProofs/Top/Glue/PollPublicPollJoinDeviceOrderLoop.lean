import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderTurn
import StackProofs.Top.Glue.PollEgressPhase

/-! # The device calls of the egress loop

Round by round, over the literal `EgressLoopRun`: its first drain, its rounds, and the
phases it resumes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- The state with this list beside the device. -/
abbrev EgressState.recorded (state : State) (entries : List (PublicDeviceEntry D)) :
    EgressState R MB (D × List (PublicDeviceEntry D)) TM UM TE UE B G C O U P Rows Addr :=
  ⟨state.ifaceState, (state.dev, entries), state.sockets⟩

/-- The same for what a round leaves. -/
private abbrev advanceRecorded (entries : List (PublicDeviceEntry D)) : EgressAdvance State →
    EgressAdvance (EgressState R MB (D × List (PublicDeviceEntry D)) TM UM TE UE B G C O U P Rows Addr)
  | .next state changed => .next (state.recorded entries) changed
  | .stop state changed resume => .stop (state.recorded entries) changed resume

private abbrev advanceDev : EgressAdvance State → D
  | .next state _ | .stop state _ _ => state.dev

private theorem lower_drain_call_recorded {state state' : iface.InterfaceOf R MB} {dev dev' : D}
    {before continues changed : Bool}
    (returned : iface.egress.InterfaceOf.lower_drain driver state now dev before =
      ok (continues, state', dev', changed)) :
    PublicRecordedRun driver now dev dev' fun a b =>
      iface.egress.InterfaceOf.lower_drain (recordingDevice driver) state now (dev, a) before =
        ok (continues, state', (dev', b), changed) := by
  have run := lower_drain_to_run returned
  have frame : { state with stack := state'.stack } = state' := by
    have same := Library.ok_inj ((lower_drain_of_run run).symm.trans returned)
    exact congrArg (fun result => result.2.1) same
  exact (lower_drain_recorded run).imp fun _ _ again => by rw [lower_drain_of_run again, frame]

/-- One native round of the scheduler. -/
theorem egress_round_recorded {start : State} {prior : Bool} {result : EgressAdvance State}
    (returned : egressRound isIp udpEmpty tcpIdle driver now tcp udp start prior = ok result) :
    PublicRecordedRun driver now start.dev (advanceDev result) fun a b =>
      egressRound isIp udpEmpty tcpIdle (recordingDevice driver) now tcp udp (start.recorded a) prior =
        ok (advanceRecorded b result) := by
  unfold egressRound egressRoundBody at returned ⊢
  obtain ⟨tick, clock, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨due, isDue, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨udpState, waits⟩, waiting, returned⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at returned
  simp only [clock, isDue, waiting, Std.bind_ok, uncurry_apply_pair]
  by_cases enabled : (due || waits) = true
  · simp only [enabled, ↓reduceIte] at returned ⊢
    obtain ⟨⟨went, _, _, _, _⟩, turn, returned⟩ := Library.bind_ok_inv returned
    have turned := turn_recorded turn
    simp only [uncurry_apply_pair] at returned
    cases went with
    | Sent | Full =>
      cases Library.ok_inj returned
      exact turned.imp fun _ _ again => by simp only [again, Std.bind_ok, uncurry_apply_pair]
    | Nothing =>
      obtain ⟨_, goes, returned⟩ := Library.bind_ok_inv returned
      cases Library.ok_inj returned
      exact turned.imp fun _ _ again => by simp only [again, goes, Std.bind_ok, uncurry_apply_pair]
    | Retry =>
      obtain ⟨⟨lower, _, _⟩, step, returned⟩ := Library.bind_ok_inv returned
      have lowered := turned.then (whole := fun x z => ∃ y, _ ∧ _) (lower_step_run step)
        fun _ y _ first second => ⟨y, first, second⟩
      simp only [uncurry_apply_pair] at returned
      cases lower with
      | Nothing | Retry =>
        cases Library.ok_inj returned
        exact lowered.imp fun _ _ ⟨_, first, second⟩ => by
          simp only [first, second, Std.bind_ok, uncurry_apply_pair]
      | Full =>
        obtain ⟨_, pulled, returned⟩ := Library.bind_ok_inv returned
        cases Library.ok_inj returned
        exact lowered.imp fun _ _ ⟨_, first, second⟩ => by
          simp only [first, second, Std.bind_ok, uncurry_apply_pair]
          exact pullAfterRetry_then pulled rfl
      | Sent =>
        obtain ⟨⟨continues, _, _, _⟩, drain, returned⟩ := Library.bind_ok_inv returned
        have drained := lower_drain_call_recorded drain
        simp only [uncurry_apply_pair] at returned
        obtain ⟨_, pulled, returned⟩ := Library.bind_ok_inv returned
        have whole := lowered.then (whole := fun x z => ∃ y, _ ∧ _) drained fun _ y _ first second => ⟨y, first, second⟩
        cases continues <;>
        · cases Library.ok_inj returned
          exact whole.imp fun _ _ ⟨_, ⟨_, first, second⟩, third⟩ => by
            simp only [first, second, third, Std.bind_ok, uncurry_apply_pair]
            exact pullAfterRetry_then pulled rfl
  · simp only [enabled] at returned ⊢
    cases Library.ok_inj returned
    exact .still fun _ => rfl

theorem egress_rounds_recorded {start out : State} {before changed : Bool} {ended : EgressEnd}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) start before out changed ended) :
    PublicRecordedRun driver now start.dev out.dev fun a b =>
      UntilRun (egressRound isIp udpEmpty tcpIdle (recordingDevice driver) now tcp udp) (start.recorded a) before
        (out.recorded b) changed ended := by
  induction run with
  | stop done => exact (egress_round_recorded done).imp fun _ _ => .stop
  | next advanced _ ih => exact (egress_round_recorded advanced).then ih fun _ _ _ => .next

/-- The end of a phase is settled the same way with a list beside the device. -/
theorem EgressEnd.settle_recorded {mid out : State} {ended : EgressEnd} (run : ended.settle tcp mid = ok out)
    (l : List (PublicDeviceEntry D)) : ended.settle tcp (mid.recorded l) = ok (out.recorded l) := by
  cases ended with
  | quiet => cases Library.ok_inj run; rfl
  | full =>
    obtain ⟨_, waits, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    simp only [EgressEnd.settle, EgressState.recorded, waits, Std.bind_ok]

theorem until_blocked_recorded {start out : State} {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    PublicRecordedRun driver now start.dev out.dev fun a b =>
      PhaseRun (recordingDevice driver) now tcp udp isIp udpEmpty tcpIdle (start.recorded a) before
        (out.recorded b) changed resume := by
  obtain ⟨mid, ended, run, settled, resumes⟩ := run
  suffices again : PublicRecordedRun driver now start.dev mid.dev fun a b =>
      UntilBlockedRun (recordingDevice driver) now tcp udp isIp udpEmpty tcpIdle (start.recorded a) before
        (mid.recorded b) changed ended by
    rw [EgressEnd.settle_dev settled]
    exact again.imp fun _ b again => ⟨_, _, again, EgressEnd.settle_recorded settled b, resumes⟩
  cases run with
  | full lower ended => exact (lower_drain_recorded lower).imp fun a _ again => .full (start := start.recorded a) again ended
  | ready lower turns =>
    exact (lower_drain_recorded lower).then (egress_rounds_recorded turns) fun a _ _ again rest =>
      .ready (start := start.recorded a) again rest

private theorem pulled_recorded {start : State} {ready : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (pulled : udpPulled udp start = ok ready) (l : List (PublicDeviceEntry D)) :
    udpPulled udp (start.recorded l) = ok ready := pulled

theorem resume_recorded {start out : State} (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle start out) :
    PublicRecordedRun driver now start.dev out.dev fun a b =>
      ResumeRun (recordingDevice driver) now tcp udp isIp udpEmpty tcpIdle (start.recorded a) (out.recorded b) := by
  have phased {start finish : State} {ready : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {changed resume : Bool}
      (phase : iface.egress.InterfaceOf.egress_until_blocked isIp udpEmpty tcpIdle driver tcp udp
        start.ifaceState now start.dev ready true = ok ((changed, resume), finish.toTuple)) :=
    (until_blocked_recorded (egress_phase_to_run (start := { start with sockets := ready }) phase)).imp
      fun _ _ again => egress_phase_of_run again
  induction run with
  | stop pulled phase =>
    exact (phased phase).imp fun a _ again => .stop (pulled_recorded pulled a) again
  | again pulled phase _ ih =>
    exact (phased phase).then ih fun a _ _ again rest => .again (pulled_recorded pulled a) again rest

/-- The whole egress loop, with the drain it starts with and the phases it resumes. -/
theorem egress_loop_recorded {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    PublicRecordedRun driver now start.dev out.dev fun a b =>
      EgressLoopRun (recordingDevice driver) now tcp udp isIp udpEmpty (start.recorded a) (out.recorded b) before
        changed := by
  obtain ⟨tcpIdle, mid, resume, choice, blocking, tail⟩ := run
  have first := until_blocked_recorded blocking
  cases resume with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at tail
    subst tail
    exact first.imp fun _ b again => ⟨tcpIdle, out.recorded b, false, choice, again, rfl⟩
  | true =>
    exact first.then (resume_recorded tail) fun _ b _ again rest => ⟨tcpIdle, mid.recorded b, true, choice, again, rest⟩

#print axioms egress_round_recorded
#print axioms egress_loop_recorded

end StackGlue.Poll

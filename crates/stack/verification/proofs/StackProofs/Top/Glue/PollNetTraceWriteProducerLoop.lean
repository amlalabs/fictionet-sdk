import StackProofs.Acceptance.OnMemory
import Batteries.Tactic.OpenPrivate
import StackProofs.Top.Glue.PollConfiguredNativeHooks
import StackProofs.Top.Glue.PollNetTraceWriteProducerReceive
import StackProofs.Top.Glue.PollNetTraceIpOne

/-! # The walk of the egress loop

Round by round over the literal runs, beside the steps listed for them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

open private advanceRecorded advanceDev from StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderLoop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : time.Instant} {isIp udpEmpty tcpIdle : Bool}

local notation "Steps" => List (IpStepMade p.R p.MB p.TransportTurn)

private abbrev stateAt : EgressAdvance p.State → p.State
  | .next state _ | .stop state _ _ => state

private theorem lower_drain_call_walked {state state' : p.Iface} {set : p.Sockets} {dev dev' : p.D} {before continues changed : Bool}
    {steps : Steps}
    (returned : iface.egress.InterfaceOf.lower_drain p.link.mem p.driver state now dev before =
      ok (continues, state', dev', changed)) (made : LowerSteps p now ⟨state, dev, set⟩ steps) :
    ProducedRun p now steps dev dev' (fun a b =>
      iface.egress.InterfaceOf.lower_drain p.link.mem (recordingDevice p.driver) state now (dev, a) before =
        ok (continues, state', (dev', b), changed)) ∧ state'.stack.link.medium = state.stack.link.medium := by
  have run := lower_drain_to_run returned
  have frame : { state with stack := state'.stack } = state' := by
    have same := Library.ok_inj ((lower_drain_of_run run).symm.trans returned)
    exact congrArg (fun result => result.2.1) same
  exact ⟨(lower_drain_walked (i := state) run made).imp fun _ _ again => by rw [lower_drain_of_run again, frame],
    lower_drain_keeps_medium run⟩

/-- What a round waits for after a retry: the lower step, and the drain if it sent. -/
private theorem lower_steps_first {s : p.State} {after : stackOn! p.link p.R p.MB} {dev' : p.D} {went : iface.Went} {steps : Steps}
    (step : iface.egress.InterfaceOf.lower_step p.link.mem p.driver s.ifaceState.stack now s.dev = ok (went, after, dev'))
    (made : LowerSteps p now s steps) :
    ∃ one rest, steps = one ++ rest ∧ ProducedRun p now one s.dev dev' (fun a b =>
        iface.egress.InterfaceOf.lower_step p.link.mem (recordingDevice p.driver) s.ifaceState.stack now (s.dev, a) =
          ok (went, after, dev', b)) ∧
      (went ≠ .Sent → rest = []) ∧
      (went = .Sent → LowerSteps p now ⟨{ s.ifaceState with stack := after }, dev', s.sockets⟩ rest) := by
  cases made with
  | last ran ends made =>
    cases Library.ok_inj (step.symm.trans ran)
    exact ⟨_, [], (List.append_nil _).symm, lower_step_walked step made, fun _ => rfl, fun h => (ends h).elim⟩
  | sent ran made then_ =>
    cases Library.ok_inj (step.symm.trans ran)
    exact ⟨[_], _, rfl, lower_step_walked step made, fun h => (h rfl).elim, fun _ => then_⟩

/-- One native round of the scheduler. -/
theorem egress_round_walked {start : p.State} {prior : Bool} {result : EgressAdvance p.State} {steps : Steps}
    (returned : egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp start prior = ok result)
    (medium : isIp = isIpMediumBool start.ifaceState.stack.link.medium)
    (made : RoundSteps p isIp udpEmpty tcpIdle now start prior steps) :
    ProducedRun p now steps start.dev (advanceDev result) (fun a b =>
      egressRound isIp udpEmpty tcpIdle (recordingDevice p.driver) now p.tcp p.udp (start.recorded a) prior =
        ok (advanceRecorded b result)) ∧ isIp = isIpMediumBool (stateAt result).ifaceState.stack.link.medium := by
  unfold egressRound egressRoundBody at returned ⊢
  obtain ⟨tick, clock, returned⟩ := Library.bind_ok_inv returned
  obtain rfl := Library.ok_inj clock
  obtain ⟨due, isDue, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨udpState, waits⟩, waiting, returned⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at returned
  have found : udpState = start.sockets.udp ∧ (if udpEmpty then ok false else
      if core.option.Option.is_none start.sockets.udp.udp.send_error then
        sockets.udp.UdpSockets.waiting p.udp start.sockets.udp else ok false) = ok waits := by
    cases udpEmpty with
    | true => cases Library.ok_inj waiting; exact ⟨rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at waiting ⊢
      obtain ⟨_, asked, waiting⟩ := Library.bind_ok_inv waiting
      cases Library.ok_inj waiting
      exact ⟨rfl, asked⟩
  obtain ⟨rfl, isWaiting⟩ := found
  have asks : RoundDue p udpEmpty tcpIdle start due waits := ⟨isDue, isWaiting⟩
  simp only [clock, isDue, waiting, Std.bind_ok, uncurry_apply_pair]
  by_cases enabled : (due || waits) = true
  · simp only [enabled, ↓reduceIte] at returned ⊢
    cases made with
    | idle none_ => obtain ⟨rfl, rfl⟩ := asks.one none_; cases enabled
    | @turn _ _ _ went _ _ _ asks' _ ran made waited =>
      obtain ⟨rfl, rfl⟩ := asks.one asks'
      obtain ⟨⟨_, _, _, _, _⟩, turn, returned⟩ := Library.bind_ok_inv returned
      cases Library.ok_inj (turn.symm.trans ran)
      have turned := turn_walked turn medium made
      simp only [uncurry_apply_pair] at returned
      cases went with
      | Sent | Full | Nothing =>
        have none_ := waited.2 (by simp)
        subst none_
        rw [List.append_nil]
        cases Library.ok_inj returned
        exact ⟨turned.1.imp fun _ _ again => by simp only [again, Std.bind_ok, uncurry_apply_pair], turned.2⟩
      | Retry =>
        obtain ⟨⟨lower, _, _⟩, step, returned⟩ := Library.bind_ok_inv returned
        obtain ⟨one, rest, rfl, first, ends, goes⟩ := lower_steps_first step (waited.1 rfl)
        have kept := lower_step_keeps_medium step
        have lowered := turned.1.then (whole := fun x z => ∃ y, _ ∧ _) first
          fun _ y _ first second => ⟨y, first, second⟩
        simp only [uncurry_apply_pair] at returned
        cases lower with
        | Nothing | Retry =>
          cases Library.ok_inj returned
          have none_ := ends nofun
          subst none_
          rw [List.append_nil]
          exact ⟨lowered.imp fun _ _ ⟨_, first, second⟩ => by
            simp only [first, second, Std.bind_ok, uncurry_apply_pair], by rw [kept]; exact turned.2⟩
        | Full =>
          obtain ⟨_, pulled, returned⟩ := Library.bind_ok_inv returned
          cases Library.ok_inj returned
          have none_ := ends nofun
          subst none_
          rw [List.append_nil]
          exact ⟨lowered.imp fun _ _ ⟨_, first, second⟩ => by
            simp only [first, second, Std.bind_ok, uncurry_apply_pair]
            exact pullAfterRetry_then pulled rfl, by rw [kept]; exact turned.2⟩
        | Sent =>
          obtain ⟨⟨continues, _, _, _⟩, drain, returned⟩ := Library.bind_ok_inv returned
          have drained := lower_drain_call_walked drain (goes rfl)
          have stays := drained.2.trans kept
          rw [← List.append_assoc]
          simp only [uncurry_apply_pair] at returned
          obtain ⟨_, pulled, returned⟩ := Library.bind_ok_inv returned
          cases continues <;>
            (cases Library.ok_inj returned
             exact ⟨lowered.then drained.1 fun _ _ _ ⟨_, first, second⟩ third => by
               simp only [first, second, third, Std.bind_ok, uncurry_apply_pair]
               exact pullAfterRetry_then pulled rfl, by rw [stays]; exact turned.2⟩)
  · cases made with
    | idle =>
      simp only [enabled] at returned ⊢
      cases Library.ok_inj returned
      exact ⟨.still fun _ => rfl, medium⟩
    | turn asks' active => obtain ⟨rfl, rfl⟩ := asks.one asks'; exact (enabled active).elim

theorem egress_rounds_walked {start out : p.State} {before changed : Bool} {ended : EgressEnd} {steps : Steps}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp) start before out changed ended)
    (medium : isIp = isIpMediumBool start.ifaceState.stack.link.medium)
    (made : RoundsSteps p isIp udpEmpty tcpIdle now start before steps) :
    ProducedRun p now steps start.dev out.dev (fun a b =>
      UntilRun (egressRound isIp udpEmpty tcpIdle (recordingDevice p.driver) now p.tcp p.udp) (start.recorded a) before
        (out.recorded b) changed ended) ∧ isIp = isIpMediumBool out.ifaceState.stack.link.medium := by
  induction run generalizing steps with
  | stop done =>
    cases made with
    | stop _ made => have one := egress_round_walked done medium made; exact ⟨one.1.imp fun _ _ => .stop, one.2⟩
    | next advanced => cases Library.ok_inj (done.symm.trans advanced)
  | next advanced _ ih =>
    cases made with
    | stop done => cases Library.ok_inj (advanced.symm.trans done)
    | next advanced' made then_ =>
      cases Library.ok_inj (advanced.symm.trans advanced')
      have one := egress_round_walked advanced medium made
      have rest := ih one.2 then_
      exact ⟨one.1.then rest.1 fun _ _ _ => .next, rest.2⟩

private theorem until_blocked_run_walked {start mid : p.State} {before marked : Bool} {ended : EgressEnd}
    {steps : Steps}
    (run : UntilBlockedRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle start before mid marked ended)
    (medium : isIp = isIpMediumBool start.ifaceState.stack.link.medium)
    (made : UntilBlockedSteps p isIp udpEmpty tcpIdle now start before steps) :
    ProducedRun p now steps start.dev mid.dev (fun a b =>
      UntilBlockedRun (recordingDevice p.driver) now p.tcp p.udp isIp udpEmpty tcpIdle (start.recorded a) before
        (mid.recorded b) marked ended) ∧ isIp = isIpMediumBool mid.ifaceState.stack.link.medium := by
  cases run with
  | full lower ended =>
    cases made with
    | full _ made =>
      exact ⟨(lower_drain_walked (i := start.ifaceState) lower made).then (second := fun a b => b = a)
          ⟨[], [], .one (.still _ (.inr (.inr (.inr (.inr (.inl rfl))))) rfl), List.append_nil⟩
          fun a _ _ again same => by subst same; exact .full (start := start.recorded a) again ended,
        by rw [lower_drain_keeps_medium lower]; exact medium⟩
    | ready drained => cases (drained_one lower drained).1
  | ready lower turns =>
    cases made with
    | full drained => cases (drained_one lower drained).1
    | ready drained made then_ =>
      obtain ⟨_, rfl, rfl, rfl⟩ := drained_one lower drained
      have rest := egress_rounds_walked turns (by rw [lower_drain_keeps_medium lower]; exact medium) then_
      exact ⟨(lower_drain_walked (i := start.ifaceState) lower made).then rest.1 fun a _ _ again more =>
        .ready (start := start.recorded a) again more, rest.2⟩

theorem until_blocked_walked {start out : p.State} {before changed resume : Bool} {steps : Steps}
    (run : PhaseRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle start before out changed resume)
    (medium : isIp = isIpMediumBool start.ifaceState.stack.link.medium)
    (made : PhaseSteps p isIp udpEmpty tcpIdle now start before steps) :
    ProducedRun p now steps start.dev out.dev (fun a b =>
      PhaseRun (recordingDevice p.driver) now p.tcp p.udp isIp udpEmpty tcpIdle (start.recorded a) before
        (out.recorded b) changed resume) ∧ isIp = isIpMediumBool out.ifaceState.stack.link.medium := by
  obtain ⟨mid, marked, ended, run, settled⟩ := run
  obtain ⟨_, _, _, _, _, _, calls, -, made, -, listed, rfl⟩ := made
  obtain ⟨_, _, same, _⟩ := EgressEnd.settle_iface settled
  have walked := until_blocked_run_walked run medium made
  have writes_nothing : ipCallsWriting calls = [] := by obtain rfl | ⟨_, rfl⟩ := EgressEnd.ipCalls_told listed <;> rfl
  rw [EgressEnd.settle_dev settled, same]
  exact ⟨walked.1.then (second := fun a b => b = a)
    ⟨[], [], .one (.still _ (.inr (.inr (.inr (.inr (.inr ⟨_, rfl⟩))))) writes_nothing), List.append_nil⟩
    fun _ _ _ again same => by subst same; exact ⟨_, _, _, again, EgressEnd.settle_recorded settled _⟩, walked.2⟩

theorem resume_walked {start out : p.State} (run : ResumeRun p.driver now p.tcp p.udp isIp start out) {steps : Steps}
    (medium : isIp = isIpMediumBool start.ifaceState.stack.link.medium) (made : ResumeSteps p isIp now start steps) :
    ProducedRun p now steps start.dev out.dev (fun a b =>
      ResumeRun (recordingDevice p.driver) now p.tcp p.udp isIp (start.recorded a) (out.recorded b)) ∧
      isIp = isIpMediumBool out.ifaceState.stack.link.medium := by
  have kept {s : p.State} {quiet : Bool} {face : p.Iface} {set : p.Sockets}
      (pulled : iface.InterfaceOf.pull_phase p.link.mem p.tcp p.udp s.ifaceState s.sockets = ok (quiet, face, set))
      (medium : isIp = isIpMediumBool s.ifaceState.stack.link.medium) : isIp = isIpMediumBool face.stack.link.medium := by
    rw [pull_phase_keeps_medium p.tcp p.udp pulled]; exact medium
  induction run generalizing steps with
  | stop pulled phase =>
    cases made with
    | stop pulled' listed _ made =>
      cases Library.ok_inj (pulled.symm.trans pulled')
      have one := until_blocked_walked phase (kept pulled medium) made
      exact ⟨(one.1.after listed.no_device).imp fun a _ again => .stop (start := EgressState.recorded _ a) pulled again, one.2⟩
    | again pulled' _ phase' =>
      cases Library.ok_inj (pulled.symm.trans pulled')
      cases (Library.ok_pair_inj ((egress_phase_of_run phase).symm.trans (egress_phase_of_run phase'))).1
  | again pulled phase _ ih =>
    cases made with
    | stop pulled' _ phase' =>
      cases Library.ok_inj (pulled.symm.trans pulled')
      cases (Library.ok_pair_inj ((egress_phase_of_run phase).symm.trans (egress_phase_of_run phase'))).1
    | again pulled' listed phase' made then_ =>
      cases Library.ok_inj (pulled.symm.trans pulled')
      obtain rfl := EgressState.toTuple_inj
        (Library.ok_pair_inj ((egress_phase_of_run phase).symm.trans (egress_phase_of_run phase'))).2
      have one := until_blocked_walked phase (kept pulled medium) made
      have rest := ih one.2 then_
      exact ⟨(one.1.after listed.no_device).then rest.1 fun a _ _ again more =>
        .again (start := EgressState.recorded _ a) pulled again more, rest.2⟩

/-- The whole egress loop, with the drain it starts with and the phases it resumes. -/
theorem egress_loop_walked {start out : p.State} {before changed : Bool} {steps : Steps}
    (run : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty start out before changed)
    (medium : isIp = isIpMediumBool start.ifaceState.stack.link.medium)
    (made : EgressSteps p isIp udpEmpty now start before steps) :
    ProducedRun p now steps start.dev out.dev fun a b =>
      EgressLoopRun (recordingDevice p.driver) now p.tcp p.udp isIp udpEmpty (start.recorded a) (out.recorded b) before
        changed := by
  obtain ⟨idle, mid, resume, choice, blocking, tail⟩ := run
  obtain ⟨idle', _, _, _, _, _, choice', run', first', rest', rfl⟩ := made
  obtain rfl : idle = idle' := by
    unfold EgressQueueChoice at choice choice'
    by_cases empty : udpEmpty = true
    · rw [ite_eq_left empty] at choice choice'; rw [choice, choice']
    · rw [ite_eq_right empty] at choice choice'
      obtain ⟨_, clock, due⟩ := choice
      obtain ⟨_, clock', due'⟩ := choice'
      obtain rfl := Library.ok_inj (clock.symm.trans clock')
      simpa using Library.ok_inj (due.symm.trans due')
  obtain ⟨same, state⟩ := Library.ok_pair_inj ((egress_phase_of_run blocking).symm.trans (egress_phase_of_run run'))
  obtain rfl := EgressState.toTuple_inj state
  obtain ⟨_, rfl⟩ := Prod.mk.inj same
  have first := until_blocked_walked blocking medium first'
  cases resume with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at tail
    subst tail
    rw [rest'.2 nofun, List.append_nil]
    exact first.1.imp fun _ b again => ⟨idle, EgressState.recorded _ b, false, choice, again, rfl⟩
  | true =>
    exact first.1.then (resume_walked tail first.2 (rest'.1 rfl)).1 fun _ b _ again rest =>
      ⟨idle, EgressState.recorded _ b, true, choice, again, rest⟩

#print axioms egress_round_walked
#print axioms egress_loop_walked

end StackGlue.Poll

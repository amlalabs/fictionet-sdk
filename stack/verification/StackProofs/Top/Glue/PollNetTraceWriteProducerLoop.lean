import Batteries.Tactic.OpenPrivate
import StackProofs.Top.Glue.PollNetTraceWriteProducerRun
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
    (returned : iface.egress.InterfaceOf.lower_drain p.driver state now dev before =
      ok (continues, state', dev', changed)) (made : LowerSteps p now ⟨state, dev, set⟩ steps) :
    ProducedRun p now steps dev dev' (fun a b =>
      iface.egress.InterfaceOf.lower_drain (recordingDevice p.driver) state now (dev, a) before =
        ok (continues, state', (dev', b), changed)) ∧ state'.stack.link.medium = state.stack.link.medium := by
  have run := lower_drain_to_run returned
  have frame : { state with stack := state'.stack } = state' := by
    have same := Library.ok_inj ((lower_drain_of_run run).symm.trans returned)
    exact congrArg (fun result => result.2.1) same
  exact ⟨(lower_drain_walked (i := state) run made).imp fun _ _ again => by rw [lower_drain_of_run again, frame],
    lower_drain_keeps_medium run⟩

/-- What a round waits for after a retry: the lower step, and the drain if it sent. -/
private theorem lower_steps_first {s : p.State} {after : Stack p.R p.MB} {dev' : p.D} {went : iface.Went} {steps : Steps}
    (step : iface.egress.InterfaceOf.lower_step p.driver s.ifaceState.stack now s.dev = ok (went, after, dev'))
    (made : LowerSteps p now s steps) :
    ∃ one rest, steps = one ++ rest ∧ ProducedRun p now one s.dev dev' (fun a b =>
        iface.egress.InterfaceOf.lower_step (recordingDevice p.driver) s.ifaceState.stack now (s.dev, a) =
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
      | Sent | Full =>
        have none_ := waited.2 (by simp)
        subst none_
        rw [List.append_nil]
        cases Library.ok_inj returned
        exact ⟨turned.1.imp fun _ _ again => by simp only [again, Std.bind_ok, uncurry_apply_pair], turned.2⟩
      | Nothing =>
        have none_ := waited.2 (by simp)
        subst none_
        rw [List.append_nil]
        obtain ⟨_, goes, returned⟩ := Library.bind_ok_inv returned
        cases Library.ok_inj returned
        exact ⟨turned.1.imp fun _ _ again => by
          simp only [again, goes, Std.bind_ok, uncurry_apply_pair], turned.2⟩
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

theorem until_blocked_walked {start out : p.State} {before changed resume : Bool} {steps : Steps}
    (run : PhaseRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle start before out changed resume)
    (medium : isIp = isIpMediumBool start.ifaceState.stack.link.medium)
    (made : PhaseSteps p isIp udpEmpty tcpIdle now start before steps) :
    ProducedRun p now steps start.dev out.dev (fun a b =>
      PhaseRun (recordingDevice p.driver) now p.tcp p.udp isIp udpEmpty tcpIdle (start.recorded a) before
        (out.recorded b) changed resume) ∧ isIp = isIpMediumBool out.ifaceState.stack.link.medium := by
  obtain ⟨mid, ended, run, settled, resumes⟩ := run
  suffices walked : ProducedRun p now steps start.dev mid.dev (fun a b =>
      UntilBlockedRun (recordingDevice p.driver) now p.tcp p.udp isIp udpEmpty tcpIdle (start.recorded a) before
        (mid.recorded b) changed ended) ∧ isIp = isIpMediumBool mid.ifaceState.stack.link.medium by
    rw [EgressEnd.settle_dev settled, EgressEnd.settle_iface settled]
    exact ⟨walked.1.imp fun _ b again => ⟨_, _, again, EgressEnd.settle_recorded settled b, resumes⟩, walked.2⟩
  have same {c c' ch ch' : Bool} {stack stack' : Stack p.R p.MB} {dev dev' : p.D}
      (x : LowerDrain p.driver now start.ifaceState.stack start.dev before stack dev c ch)
      (y : LowerDrain p.driver now start.ifaceState.stack start.dev before stack' dev' c' ch') :
      c = c' ∧ stack = stack' ∧ dev = dev' ∧ ch = ch' := by
    have same := Library.ok_inj ((lower_drain_of_run x).symm.trans (lower_drain_of_run y))
    simp only [Prod.mk.injEq] at same
    exact ⟨same.1, congrArg (·.stack) same.2.1, same.2.2.1, same.2.2.2⟩
  cases run with
  | full lower ended =>
    cases made with
    | full _ made =>
      exact ⟨(lower_drain_walked (i := start.ifaceState) lower made).then (second := fun a b => b = a)
          ⟨[], [], .one (.still _ (.inr (.inr (.inr (.inr rfl)))) rfl), List.append_nil⟩
          fun a _ _ again same => by subst same; exact .full (start := start.recorded a) again ended,
        by rw [lower_drain_keeps_medium lower]; exact medium⟩
    | ready drained => cases (same lower drained).1
  | ready lower turns =>
    cases made with
    | full drained => cases (same lower drained).1
    | ready drained made then_ =>
      obtain ⟨_, rfl, rfl, rfl⟩ := same lower drained
      have rest := egress_rounds_walked turns (by rw [lower_drain_keeps_medium lower]; exact medium) then_
      exact ⟨(lower_drain_walked (i := start.ifaceState) lower made).then rest.1 fun a _ _ again more =>
        .ready (start := start.recorded a) again more, rest.2⟩

theorem resume_walked {start out : p.State}
    (run : ResumeRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle start out) {steps : Steps}
    (medium : isIp = isIpMediumBool start.ifaceState.stack.link.medium)
    (made : ResumeSteps p isIp udpEmpty tcpIdle now start steps) :
    ProducedRun p now steps start.dev out.dev (fun a b =>
      ResumeRun (recordingDevice p.driver) now p.tcp p.udp isIp udpEmpty tcpIdle (start.recorded a) (out.recorded b)) ∧
      isIp = isIpMediumBool out.ifaceState.stack.link.medium := by
  have phased {start finish : p.State} {ready : p.Sockets} {changed resume : Bool} {steps : Steps}
      (phase : iface.egress.InterfaceOf.egress_until_blocked isIp udpEmpty tcpIdle p.driver p.tcp p.udp
        start.ifaceState now start.dev ready true = ok ((changed, resume), finish.toTuple))
      (medium : isIp = isIpMediumBool start.ifaceState.stack.link.medium)
      (made : PhaseSteps p isIp udpEmpty tcpIdle now (start.withSockets ready) true steps) :=
    until_blocked_walked (egress_phase_to_run (start := { start with sockets := ready }) phase) medium made
  induction run generalizing steps with
  | stop pulled phase =>
    cases made with
    | stop pulled' _ made =>
      cases Library.ok_inj (pulled.symm.trans pulled')
      have one := phased phase medium made
      exact ⟨one.1.imp fun a _ again => .stop (pulled : udpPulled p.udp _ = _) (egress_phase_of_run again), one.2⟩
    | again pulled' phase' =>
      cases Library.ok_inj (pulled.symm.trans pulled')
      exact nomatch (Prod.mk.inj (Prod.mk.inj (Library.ok_inj (phase.symm.trans phase'))).1).2
  | again pulled phase _ ih =>
    cases made with
    | stop pulled' phase' =>
      cases Library.ok_inj (pulled.symm.trans pulled')
      exact nomatch (Prod.mk.inj (Prod.mk.inj (Library.ok_inj (phase.symm.trans phase'))).1).2
    | again pulled' phase' made then_ =>
      cases Library.ok_inj (pulled.symm.trans pulled')
      obtain rfl := EgressState.toTuple_inj (Prod.mk.inj (Library.ok_inj (phase.symm.trans phase'))).2
      have one := phased phase medium made
      have rest := ih one.2 then_
      exact ⟨one.1.then rest.1 fun a _ _ again more => .again (pulled : udpPulled p.udp _ = _)
        (egress_phase_of_run again) more, rest.2⟩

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

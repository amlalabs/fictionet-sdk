import StackProofs.Top.Glue.PollConfiguredNativeHooks
import StackProofs.Top.Glue.PollEgressStepsKeep
import StackProofs.Top.Glue.PollNetTraceWriteProducerDrain

/-! # The walk of the egress loop

Round by round over the literal runs, beside the steps listed for them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : fictionet_core.Time} {isIp udpEmpty tcpIdle : Bool}

local notation "Steps" => List (IpStepMade p.ip p.TransportTurn)

/-- One native round of the scheduler. -/
theorem egress_round_walked {start : p.State} {prior : Bool} {result : EgressAdvance p.State} {steps : Steps}
    (returned : egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp start prior = ok result)
    (medium : isIp = isIpMediumBool start.ifaceState.stack.link.medium)
    (made : RoundSteps p isIp udpEmpty tcpIdle now start prior steps) :
    ProducedRun p now steps start.dev result.dev (fun a b =>
      egressRound isIp udpEmpty tcpIdle (recordingDevice p.driver) now p.tcp p.udp (start.recorded a) prior =
        ok (result.recorded b)) ∧ Walked isIp steps start.ifaceState (EgressStepsKeep.reached result).ifaceState := by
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
    | turn asks' _ made =>
      obtain ⟨rfl, rfl⟩ := asks.one asks'
      obtain ⟨⟨went, face, dev, set, _⟩, turn, returned⟩ := Library.bind_ok_inv returned
      have turned := turn_walked (state' := face) (dev' := dev) (set' := set) turn medium made
      simp only [uncurry_apply_pair] at returned
      cases went <;>
        (cases Library.ok_inj returned
         exact ⟨turned.1.imp fun _ _ again => by simp only [again, Std.bind_ok, uncurry_apply_pair], turned.2⟩)
  · cases made with
    | idle =>
      simp only [enabled] at returned ⊢
      cases Library.ok_inj returned
      exact ⟨.still fun _ => rfl, .still medium⟩
    | turn asks' active => obtain ⟨rfl, rfl⟩ := asks.one asks'; exact (enabled active).elim

theorem egress_rounds_walked {start out : p.State} {before changed : Bool} {ended : EgressEnd} {steps : Steps}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp) start before out changed ended)
    (medium : isIp = isIpMediumBool start.ifaceState.stack.link.medium)
    (made : RoundsSteps p isIp udpEmpty tcpIdle now start before steps) :
    ProducedRun p now steps start.dev out.dev (fun a b =>
      UntilRun (egressRound isIp udpEmpty tcpIdle (recordingDevice p.driver) now p.tcp p.udp) (start.recorded a) before
        (out.recorded b) changed ended) ∧ Walked isIp steps start.ifaceState out.ifaceState := by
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
      have rest := ih one.2.medium then_
      exact ⟨one.1.then rest.1 fun _ _ _ => .next, one.2.then rest.2⟩

private theorem until_blocked_run_walked {start mid : p.State} {before marked : Bool} {ended : EgressEnd}
    {steps : Steps}
    (run : UntilBlockedRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle start before mid marked ended)
    (medium : isIp = isIpMediumBool start.ifaceState.stack.link.medium)
    (made : UntilBlockedSteps p isIp udpEmpty tcpIdle now start before steps) :
    ProducedRun p now steps start.dev mid.dev (fun a b =>
      UntilBlockedRun (recordingDevice p.driver) now p.tcp p.udp isIp udpEmpty tcpIdle (start.recorded a) before
        (mid.recorded b) marked ended) ∧ Walked isIp steps start.ifaceState mid.ifaceState := by
  obtain ⟨_, _, _, _, _, drained, made, then_, rfl⟩ := made
  cases run with
  | full lower | again lower =>
    cases drained_one lower drained
    rw [then_.2 nofun, List.append_nil]
    have walked := lower_drain_walked lower medium made
    exact ⟨walked.1.imp fun _ _ again => by first | exact .full again | exact .again again, walked.2⟩
  | ready lower turns =>
    cases drained_one lower drained
    have first := lower_drain_walked lower medium made
    have rest := egress_rounds_walked turns first.2.medium (then_.1 rfl)
    exact ⟨first.1.then rest.1 fun _ _ _ => .ready, first.2.then rest.2⟩

/-! ## The end of a phase writes nothing -/

private theorem lookups_walked {turn : p.TransportTurn} {calls : List (IpCallAt p.ip)} (quiet : ipCallsWriting calls = [])
    {dev : p.D} : ProducedRun p now [⟨.lookups turn, calls⟩] dev dev Eq :=
  ⟨[], [], .one (.still dev (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))))) quiet), fun _ => (List.append_nil _).symm⟩

private theorem EgressEnd.walked {ended : EgressEnd} {s out : p.State} {calls : List (IpCallAt p.ip)}
    (listed : ended.ipCalls p.udp s = ok calls) (same : out.dev = s.dev) :
    ProducedRun p now [lookupsStep p s out calls] s.dev out.dev Eq := by
  rw [same]
  obtain rfl | ⟨_, rfl⟩ := ipCalls_told listed <;> exact lookups_walked rfl

theorem until_blocked_walked {start out : p.State} {before changed resume : Bool} {steps : Steps}
    (run : PhaseRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle start before out changed resume)
    (medium : isIp = isIpMediumBool start.ifaceState.stack.link.medium)
    (made : PhaseSteps p isIp udpEmpty tcpIdle now start before steps) :
    ProducedRun p now steps start.dev out.dev (fun a b =>
      PhaseRun (recordingDevice p.driver) now p.tcp p.udp isIp udpEmpty tcpIdle (start.recorded a) before
        (out.recorded b) changed resume) ∧ Walked isIp steps start.ifaceState out.ifaceState := by
  obtain ⟨_, _, _, _, ⟨_, _⟩, _, _, _, settles, run', made, ends, listed, rfl⟩ := made
  obtain ⟨rfl, rfl, rfl⟩ := run.one ⟨_, _, _, _, settles, run', ends⟩
  obtain ⟨settles⟩ := settles
  have walked := until_blocked_run_walked run'
    (by rw [(StackEffect.Tx.SettlesInside.of_due settles).beside]; exact medium) made
  have turns : out.ifaceState.local_turns = _ := (EgressEnd.settle_beside ends).2
  have link := ((medium_keeps _).toLinkSends.steps (driver := p.driver) (now := now)).settled ends rfl
  exact ⟨(walked.1.after (.one (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))) rfl)).then
      (EgressEnd.walked listed (EgressEnd.settle_beside ends).1) fun a b _ again same =>
        ⟨_, _, _, _, .mk (start := start.recorded a) settles, again, same ▸ EgressEnd.settle_recorded ends b⟩,
    (walked.2.after (s := start.ifaceState) rfl [_]).then
        ⟨walked.2.medium.trans (by rw [link]), by rw [turns]; exact Nat.le_add_right ..⟩⟩

theorem resume_walked {start out : p.State} (run : ResumeRun p.driver now p.tcp p.udp isIp start out) {steps : Steps}
    (medium : isIp = isIpMediumBool start.ifaceState.stack.link.medium) (made : ResumeSteps p isIp now start steps) :
    ProducedRun p now steps start.dev out.dev (fun a b =>
      ResumeRun (recordingDevice p.driver) now p.tcp p.udp isIp (start.recorded a) (out.recorded b)) ∧
      Walked isIp steps start.ifaceState out.ifaceState := by
  have kept {s : p.State} {quiet : Bool} {face : p.Iface} {set : p.Sockets}
      (pulled : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets = ok (quiet, face, set))
      (medium : isIp = isIpMediumBool s.ifaceState.stack.link.medium) : isIp = isIpMediumBool face.stack.link.medium := by
    rw [pull_phase_keeps_medium p.tcp p.udp pulled]; exact medium
  have turns {s : p.State} {quiet : Bool} {face : p.Iface} {set : p.Sockets}
      (pulled : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets = ok (quiet, face, set)) :
      face.local_turns = s.ifaceState.local_turns := by
    obtain ⟨_, rfl⟩ := pull_phase_beside pulled; rfl
  induction run generalizing steps with
  | stop pulled phase =>
    cases made with
    | stop pulled' listed _ made =>
      cases Library.ok_inj (pulled.symm.trans pulled')
      have one := until_blocked_walked phase (kept pulled medium) made
      exact ⟨(one.1.after listed.no_device).imp fun a _ again => .stop (start := EgressState.recorded _ a) pulled again,
        one.2.after (turns pulled) _⟩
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
      have rest := ih one.2.medium then_
      exact ⟨(one.1.after listed.no_device).then rest.1 fun a _ _ again more =>
        .again (start := EgressState.recorded _ a) pulled again more, (one.2.after (turns pulled) _).then rest.2⟩

/-- The whole egress loop, with the drain it starts with and the phases it resumes. The packets it counted inside the host are among
its steps. -/
theorem egress_loop_walked {start out : p.State} {before changed : Bool} {steps : Steps}
    (run : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty start out before changed)
    (medium : isIp = isIpMediumBool start.ifaceState.stack.link.medium)
    (made : EgressSteps p isIp udpEmpty now start before steps) :
    ProducedRun p now steps start.dev out.dev (fun a b =>
      EgressLoopRun (recordingDevice p.driver) now p.tcp p.udp isIp udpEmpty (start.recorded a) (out.recorded b) before
        changed) ∧ out.ifaceState.local_turns.val ≤ turnsInside steps := by
  obtain ⟨idle, mid, resume, choice, blocking, tail⟩ := run
  obtain ⟨idle', _, _, _, _, _, choice', run', first', rest', rfl⟩ := made
  obtain rfl := choice.one choice'
  obtain ⟨same, state⟩ := Library.ok_pair_inj ((egress_phase_of_run blocking).symm.trans (egress_phase_of_run run'))
  obtain rfl := EgressState.toTuple_inj state
  obtain ⟨_, rfl⟩ := Prod.mk.inj same
  have first := until_blocked_walked blocking medium first'
  have none_ : start.begun.ifaceState.local_turns.val = 0 := rfl
  cases resume with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at tail
    subst tail
    rw [rest'.2 nofun, List.append_nil]
    exact ⟨first.1.imp fun _ b again => ⟨idle, EgressState.recorded _ b, false, choice, again, rfl⟩,
      by have := first.2.turns; omega⟩
  | true =>
    have rest := resume_walked tail first.2.medium (rest'.1 rfl)
    exact ⟨first.1.then rest.1 fun _ b _ again rest => ⟨idle, EgressState.recorded _ b, true, choice, again, rest⟩,
      by have := (first.2.then rest.2).turns; omega⟩

#print axioms egress_round_walked
#print axioms egress_loop_walked

end StackGlue.Poll

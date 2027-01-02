import StackProofs.Top.Glue.PollEgressRecorded
import StackProofs.Top.Glue.PollNetTraceIpOne
import StackProofs.Top.Glue.PollNetTraceWriteProducerReceive
import StackProofs.Top.Glue.PollRefusedDrain

/-! # The walk of the drain of the layers below, with the transports' turns between two of their frames -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : fictionet_core.Time} {isIp : Bool}

local notation "Steps" => List (IpStepMade p.ip p.TransportTurn)

private theorem between_walked {s out : p.State} {went : iface.Went} {steps : Steps}
    (ran : betweenFrames isIp p.driver now p.tcp p.udp s = ok (went, out))
    (medium : isIp = isIpMediumBool s.ifaceState.stack.link.medium) (made : BetweenSteps p isIp now s steps) :
    ProducedRun p now steps s.dev out.dev (fun a b =>
      betweenFrames isIp (recordingDevice p.driver) now p.tcp p.udp (s.recorded a) = ok (went, out.recorded b)) ∧
      Walked isIp steps s.ifaceState out.ifaceState := by
  cases between_ran.mp ran with
  | still asks none_ =>
    cases made with
    | still => exact ⟨.still fun _ => between_ran.mpr (.still asks none_), .still medium⟩
    | turn asks' some_ left => cases Library.ok_inj (asks.symm.trans asks'); exact (left (none_ some_)).elim
  | @turn _ start mid _ sent asks some_ left clocked turned =>
    cases made with
    | still asks' none_ => cases Library.ok_inj (asks.symm.trans asks'); exact (left (none_ some_)).elim
    | turn asks' _ _ clocked' made =>
      cases Library.ok_inj (asks.symm.trans asks')
      obtain rfl := clocked.one clocked'
      have clocks : StillSteps [(⟨.clocks, [stackCall .clocks s.ifaceState.stack start.ifaceState.stack]⟩ :
          IpStepMade p.ip p.TransportTurn)] :=
        .one (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) rfl
      have kept : isIp = isIpMediumBool start.ifaceState.stack.link.medium := by
        obtain ⟨linked, -, -⟩ := clocked
        exact medium.trans (congrArg isIpMediumBool ((medium_keeps _).advance rfl linked).symm)
      have same : start.dev = s.dev ∧ start.ifaceState.local_turns = s.ifaceState.local_turns := by
        obtain ⟨-, -, -⟩ := clocked
        exact ⟨rfl, rfl⟩
      have walked := turn_walked turned kept made
      have run := (walked.1.after clocks).imp fun a _ again =>
        between_ran.mpr (.turn (s := s.recorded a) (start := start.recorded a) (mid := mid.recorded _) asks some_ left (clocked.recorded a) again)
      rw [same.1] at run
      have turns := walked.2.after (s := s.ifaceState) same.2 [⟨.clocks, [stackCall .clocks s.ifaceState.stack start.ifaceState.stack]⟩]
      cases sent
      · exact ⟨run, turns⟩
      · exact ⟨run, ⟨turns.medium, turns.turns⟩⟩

/-- One step of the drain. -/
private theorem drain_step_walked {s out : p.State} {went : iface.Went} {steps : Steps}
    (ran : drainStep isIp p.driver now p.tcp p.udp s = ok (went, out))
    (medium : isIp = isIpMediumBool s.ifaceState.stack.link.medium) (made : DrainStepMade p isIp now s steps) :
    ProducedRun p now steps s.dev out.dev (fun a b =>
      drainStep isIp (recordingDevice p.driver) now p.tcp p.udp (s.recorded a) = ok (went, out.recorded b)) ∧
      Walked isIp steps s.ifaceState out.ifaceState := by
  obtain ⟨⟨gave, mid⟩, first, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, between, lower, first', turned, below, rfl⟩ := made
  cases Library.ok_inj (first.symm.trans first')
  have head : ProducedRun p now between s.dev mid.dev (fun a b =>
      transportsFirst isIp (recordingDevice p.driver) now p.tcp p.udp (s.recorded a) = ok (gave, mid.recorded b)) ∧
      Walked isIp between s.ifaceState mid.ifaceState := by
    unfold transportsFirst at first ⊢
    split at first
    · rename_i own
      simp only [own, ↓reduceIte]
      exact between_walked first medium (turned.1 own)
    · rename_i own
      cases Library.ok_inj first
      rw [turned.2 own]
      simp only [own]
      exact ⟨.still fun _ => rfl, .still medium⟩
  cases gave with
  | Nothing =>
    obtain ⟨⟨_, _, _⟩, step, same⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj same
    obtain ⟨_, _, _, _, step', made, rfl⟩ := below.1 rfl
    cases Library.ok_inj (step.symm.trans step')
    exact ⟨head.1.then (lower_step_walked step made) fun _ _ _ first step => by
      simp only [drainStep, first, lowerFrame, step, Std.bind_ok, uncurry_apply_pair],
      head.2.lower (lower_step_keeps_medium step) _⟩
  | _ =>
    cases Library.ok_inj ran
    rw [below.2 nofun, List.append_nil]
    exact ⟨head.1.imp fun _ _ first => by simp only [drainStep, first, Std.bind_ok, uncurry_apply_pair], head.2⟩

theorem lower_drain_walked {s out : p.State} {before changed : Bool} {went : iface.Went} {steps : Steps}
    (run : LowerDrain isIp p.driver now p.tcp p.udp s before went out changed)
    (medium : isIp = isIpMediumBool s.ifaceState.stack.link.medium) (made : DrainSteps p isIp now s steps) :
    ProducedRun p now steps s.dev out.dev (fun a b =>
      LowerDrain isIp (recordingDevice p.driver) now p.tcp p.udp (s.recorded a) before went (out.recorded b) changed) ∧
      Walked isIp steps s.ifaceState out.ifaceState := by
  have last {s out : p.State} {went : iface.Went} {steps : Steps}
      (step : drainStep isIp p.driver now p.tcp p.udp s = ok (went, out)) (ends : ¬ GoesOn went out.ifaceState.stack)
      (made : DrainSteps p isIp now s steps) : DrainStepMade p isIp now s steps := by
    cases made with
    | last _ _ made => exact made
    | next ran goes => cases Library.ok_inj (step.symm.trans ran); exact (ends goes).elim
  have next {s mid : p.State} {went : iface.Went} {steps : Steps}
      (step : drainStep isIp p.driver now p.tcp p.udp s = ok (went, mid)) (goes : GoesOn went mid.ifaceState.stack)
      (made : DrainSteps p isIp now s steps) :
      ∃ one rest, steps = one ++ rest ∧ DrainStepMade p isIp now s one ∧ DrainSteps p isIp now mid rest := by
    cases made with
    | last ran ends => cases Library.ok_inj (step.symm.trans ran); exact (ends goes).elim
    | next ran _ made then_ => cases Library.ok_inj (step.symm.trans ran); exact ⟨_, _, rfl, made, then_⟩
  induction run generalizing steps with
  | idle step eased =>
    have one := drain_step_walked step medium (last step (by simp [GoesOn, eased.not_pressed]) made)
    exact ⟨one.1.imp fun _ _ again => .idle again eased, one.2⟩
  | stop step none_ some_ =>
    have one := drain_step_walked step medium (last step (by simp [GoesOn, none_, some_]) made)
    exact ⟨one.1.imp fun _ _ again => .stop again none_ some_, one.2⟩
  | sent step _ ih =>
    obtain ⟨_, _, rfl, made, then_⟩ := next step (.inl rfl) made
    have one := drain_step_walked step medium made
    have rest := ih one.2.medium then_
    exact ⟨one.1.then rest.1 fun _ _ _ => .sent, one.2.then rest.2⟩
  | dropped step pressed _ ih =>
    obtain ⟨_, _, rfl, made, then_⟩ := next step (.inr ⟨rfl, pressed⟩) made
    have one := drain_step_walked step medium made
    have rest := ih one.2.medium then_
    exact ⟨one.1.then rest.1 fun _ _ _ again => .dropped again pressed, one.2.then rest.2⟩

#print axioms lower_drain_walked

end StackGlue.Poll

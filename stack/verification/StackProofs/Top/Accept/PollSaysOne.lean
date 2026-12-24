import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.DeviceClock

/-! # `PollSays` of the whole-stack statement for `poll_ingress_single`

The arms of `PollSays` (Acceptance/WholeStack.lean) for the poll that takes one frame:

* `.pollOne _ .None`: the step read no frame. The whole arm.
* `.pollOne _ .SocketStateChanged`: the step read a frame. The whole arm.
* `.pollOne _ .PacketProcessed`: the step read a frame. Half of the arm: that no socket changed
  (`NoSocketChanged more`) is NOT proved here; it reads the records of the call.

The native code asks the device once (`IngressSingleReceive`): with no frame it answers `None`, with a
frame it answers one of the other two. The step reads the same device at the clock the interface
shows after the call, which is the clock the code asked it with (`poll_one_clock`).

`pollSays_of_step` is `PollSays` at one call for every step but those of the three arms that read
the records and of the two questions for the next poll: from a reached state and the step the call
shows (`StepOf`), on any device. No run form is here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- The one receive of `poll_ingress_single`: no frame and the answer `None`, or a frame and another
answer. -/
theorem ingress_single_receive_answer {acquiring active : Bool} {eff : time.Instant} {ready out : p.State}
    {frame : Option (Slice U8)} {answer : iface.PollIngressSingleResult}
    (receive : IngressSingleReceive p.driver p.tcp p.udp acquiring active eff ready frame answer out) :
    (answer = .None ∧ ∃ dev, p.driver.receive ready.dev eff = ok (none, dev)) ∨
      (answer ≠ .None ∧ ∃ got dev, p.driver.receive ready.dev eff = ok (some got, dev)) := by
  cases receive with
  | empty receive => exact .inl ⟨rfl, _, receive⟩
  | frame receive =>
    refine .inr ⟨?_, _, _, receive⟩
    intro none_
    split at none_ <;> cases none_

/-- A `poll_ingress_single` that answers `None` read no frame, and one that answers otherwise read one. -/
theorem poll_one_read {before next : p.State} {m : PublicModel p} {timestamp : time.Instant}
    {answer : iface.PollIngressSingleResult}
    {ran : iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp before.ifaceState timestamp
      before.dev before.sockets = ok (answer, next.toTuple)}
    (reached : PublicReached p before m) {step : Step}
    (shown : StepOf (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran) step) :
    (answer = .None → step.read = []) ∧ (answer ≠ .None → step.read ≠ []) := by
  obtain ⟨eff, timed, cfg, acquiring, active, ready, frame, run⟩ := ingress_single_run_iff.mp ran
  have clock : next.ifaceState.now = eff := poll_one_clock reached.lower.ready ran run.advance
  obtain ⟨at_, now, -, -, -, device⟩ := shown.device
  obtain rfl : next.ifaceState.now = at_ := Library.ok_inj ((StackEffect.impl_now_eq _).symm.trans now)
  rw [clock] at device
  have asked := ingress_single_receive_answer run.receive
  rw [run.device] at asked
  rcases asked with ⟨none_, dev, gave⟩ | ⟨some_, got, dev, gave⟩
  · refine ⟨fun _ => ?_, fun other => (other none_).elim⟩
    rcases device with ⟨-, read⟩ | ⟨frame', taken, gave', -, -⟩
    · exact read
    · cases Library.ok_inj (gave.symm.trans gave')
  · refine ⟨fun none_ => (some_ none_).elim, fun _ => ?_⟩
    rcases device with ⟨gave', -⟩ | ⟨frame', taken, -, -, read⟩
    · cases Library.ok_inj (gave.symm.trans gave')
    · rw [read]; exact List.cons_ne_nil _ _

/-- What a step that shows `poll_ingress_single` read, at any call: no frame with the answer `None`, and
a frame with either other answer. -/
theorem pollOne_step_read {before after : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    (call : PublicCall p before after) {step : Step} (shown : StepOf call step) (asked : time.Instant) :
    (step.call = .pollOne asked .None → step.read = []) ∧
    (step.call = .pollOne asked .SocketStateChanged ∨ step.call = .pollOne asked .PacketProcessed →
      step.read ≠ []) := by
  have said := shown.said
  cases call with
  | pollIngressSingle timestamp answer next ran =>
    obtain ⟨none_, some_⟩ := poll_one_read reached shown
    simp only [shownBy] at said
    refine ⟨fun is => ?_, fun is => ?_⟩
    · obtain ⟨-, rfl⟩ := ProgramCall.pollOne.inj (is.symm.trans said)
      exact none_ rfl
    · rcases is with is | is
      · obtain ⟨-, rfl⟩ := ProgramCall.pollOne.inj (is.symm.trans said)
        exact some_ (by intro x; cases x)
      · obtain ⟨-, rfl⟩ := ProgramCall.pollOne.inj (is.symm.trans said)
        exact some_ (by intro x; cases x)
  | _ =>
    refine ⟨fun is => ?_, fun is => ?_⟩
    · rw [said] at is; simp [shownBy] at is
    · rcases is with is | is <;> rw [said] at is <;> simp [shownBy] at is

/-- The public poll answer follows from the observed step and, for the quiet answers,
the absence of socket events in the records of that same call. -/
theorem pollSays_of_step_with_records {before after : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) (call : PublicCall p before after) {step : Step}
    (shown : StepOf call step) (o : Offsets) (s : Settings) (r more : Records) (g : Program)
    (quiet : ∀ asked, step.call = .poll asked .None ∨ step.call = .pollEgress asked .None ∨
      step.call = .pollOne asked .PacketProcessed → NoSocketChanged more)
    (notAt : ∀ asked due, step.call ≠ .wakeAt asked due)
    (notIn : ∀ asked wait, step.call ≠ .wakeIn asked wait) :
    PollSays o s r more g step := by
  unfold PollSays
  split <;> first
    | trivial
    | exact (pollOne_step_read reached call shown _).1 (by assumption)
    | exact (pollOne_step_read reached call shown _).2 (.inl (by assumption))
    | exact quiet _ (.inl (by assumption))
    | exact quiet _ (.inr (.inl (by assumption)))
    | exact ⟨(pollOne_step_read reached call shown _).2 (.inr (by assumption)),
        quiet _ (.inr (.inr (by assumption)))⟩
    | exact absurd (by assumption) (notAt _ _)
    | exact absurd (by assumption) (notIn _ _)

/-- A step outside the record-reading and wake questions needs only its observed device result. -/
theorem pollSays_of_step {before after : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    (call : PublicCall p before after) {step : Step} (shown : StepOf call step)
    (o : Offsets) (s : Settings) (r more : Records) (g : Program)
    (notNone : ∀ asked, step.call ≠ .poll asked .None) (notEgress : ∀ asked, step.call ≠ .pollEgress asked .None)
    (notProcessed : ∀ asked, step.call ≠ .pollOne asked .PacketProcessed)
    (notAt : ∀ asked due, step.call ≠ .wakeAt asked due) (notIn : ∀ asked wait, step.call ≠ .wakeIn asked wait) :
    PollSays o s r more g step := by
  refine pollSays_of_step_with_records reached call shown o s r more g ?_ notAt notIn
  intro asked quiet
  rcases quiet with none_ | egress | processed
  · exact (notNone asked none_).elim
  · exact (notEgress asked egress).elim
  · exact (notProcessed asked processed).elim

#print axioms ingress_single_receive_answer
#print axioms poll_one_read
#print axioms pollOne_step_read
#print axioms pollSays_of_step

end StackAccept

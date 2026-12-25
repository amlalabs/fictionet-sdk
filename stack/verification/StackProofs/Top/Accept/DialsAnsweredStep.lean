import StackProofs.Top.Accept.DialInPoll

/-! # Every call keeps what stands of an answered dial

`StandsWith.answered_step`: a call that read no frame leaves the row of the dial as it was. A call that read a frame is
a poll, and where this is the first since the dial it is the answer (`StandsWith.answer_taken`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {o : Offsets} {s : Settings}
  {n : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)} {items : List UdpItem} {g told : Program}
  {r : Records} {step : Step}

/-- Only a poll reads frames. -/
theorem StepOf.finishes (shown : StepOf call step) (some_ : step.read ≠ []) : FinishesPoll (shownBy call) := by
  obtain ⟨_, -, -, device⟩ := shown.device
  cases call <;> first | trivial | exact (some_ device.1).elim

/-- A poll tells nothing of its own. -/
theorem Tells.of_finished {more : Records} (tells : Tells o s r more g told step) (shown : StepOf call step)
    (finished : FinishesPoll (shownBy call)) : told = g :=
  tells.2.2 (by rw [shown.said]; revert finished; cases shownBy call <;> simp [FinishesPoll, onInterface])

theorem StandsWith.answered_step (stands : StandsWith o s n before m g r) (follows : m.Follows seen next)
    (heard : ∀ nm, (recordOf (recordsSeen seen items) nm).countP (TcpTop.Heard ·.ev) ≤ step.read.length)
    (reached : PublicReached p after next) (ran : RunStepOf call step)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) (tcpNow : Nat) :
    DialsAnswered s after (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow) := by
  obtain ⟨got, sent, under, -⟩ := tells.dials
  have was := stands.answered
  refine ⟨by simp [Program.after, got, under, was.under], fun x inside => ?_, fun d dialled theirs window since => ?_⟩
  · simp only [Program.after, sent, under, List.length_append] at inside ⊢
    rcases List.mem_append.mp inside with old | new
    · exact Nat.le_add_right_of_le (was.sent x old)
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp new
      exact Nat.le_add_right ..
  obtain ⟨ip, time, seq, answer, x, came, settings, went, fits, takes, answers⟩ := since
  simp only [Program.after, got, sent, under] at came settings went
  by_cases none_ : step.read = []
  · simp only [none_, List.map_nil, List.append_nil] at came settings
    have old : d ∈ g.dials := (tells.dials.2.2.2 d dialled).resolve_right fun new => by simp [new.1] at came
    rw [List.take_append_of_le_length
      (was.sent x (List.mem_of_mem_drop (settings ▸ List.mem_singleton_self x)))] at went
    have on := stands.dial_on old went.of_take (k := 1) (by simpa using (congrArg List.length came).le)
    exact answered_on stands.reached reached follows ((heard _).trans (by rw [none_]; rfl))
      (stands.reached.name_kept call on.named) on
      (was.rows d old theirs window ⟨ip, time, seq, answer, x, came, settings, went, fits, takes, answers⟩)
  have finished := ran.shown.finishes none_
  obtain rfl := tells.of_finished ran.shown finished
  obtain ⟨frames, mid, model, read, run⟩ := frames_read stands.reached ran finished none_
  rw [List.drop_append_of_le_length (stands.dials.each d dialled).got, List.map_append, List.map_map] at came
  have alone := congrArg List.length came
  have some_ := List.length_pos_of_ne_nil none_
  simp only [List.length_append, List.length_map, List.length_singleton] at alone
  have first : told.got.drop d.got = [] := List.length_eq_zero_iff.mp (by omega)
  rw [first, List.map_nil, List.nil_append] at came
  have came : step.read = [answer] := by simpa [Function.comp_def] using came
  rw [List.drop_append_of_le_length (was.under ▸ (stands.dials.each d dialled).got), List.drop_eq_nil_iff.mpr
    (was.under ▸ List.drop_eq_nil_iff.mp first), came] at settings
  obtain rfl := (List.singleton_inj.mp settings).symm
  rw [List.take_left] at went
  rw [read] at came
  obtain ⟨frame, rfl, rfl⟩ := List.map_eq_singleton_iff.mp came
  cases run with | frame here synced delivered rest =>
  cases rest with | over here' synced' ends =>
  exact ends.answered here'.reached synced'
    (here'.dial_on stands.reached (stands.dial_on dialled went (first ▸ Nat.le_refl 0)))
    (stands.answer_taken finished ran ip dialled first went takes fits answers here synced delivered)

end StackAccept

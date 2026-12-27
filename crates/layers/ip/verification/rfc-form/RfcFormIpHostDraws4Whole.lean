import RfcFormIpHostDraws4

/-! `wholeWithIds4` with RFC 6864 4.3's rule (`Ipv4IdentificationUniqueEach`)
is `whole`: its runs are `whole`'s, each with the record of draws its steps
give. So `wholeExceptIds4` differs from `whole` in that one rule alone. -/

open Machines

namespace FictionetSpec.Ip.Host.Whole

/-- RFC 6864 4.3's rule, as `HostStep` reads it, over a state and its draws. -/
abbrev UniqueEachIds4 : State → Draws4 → Prop :=
  fun q _ => Ipv4IdentificationUniqueEach q.sent4

theorem runs_of_runsDraws4 {H : Hosts} {ch : Choices} {log : List Ev} {p : State × Draws4}
    (h : Rfc.Runs (StartDraws4 H) (StepDraws4 UniqueEachIds4 H ch) log p) :
    Rfc.Runs (fun q => State.Initial q ∧ H.Start q) (HostStep H ch) log p.1 := by
  induction h with
  | @nil p start =>
      obtain ⟨q, a⟩ := p
      obtain ⟨init, start, _⟩ := start
      exact Rfc.Runs.nil ⟨init, start⟩
  | @snoc log p p' e _ step ih =>
      obtain ⟨q, a⟩ := p
      obtain ⟨q', a'⟩ := p'
      obtain ⟨any, _, keeps⟩ := step
      exact Rfc.Runs.snoc ih ((hostStep_iff_anyIds4 H ch q e q').2 ⟨any, keeps⟩)

theorem runsDraws4_of_runs {H : Hosts} {ch : Choices} {log : List Ev} {q : State}
    (h : Rfc.Runs (fun q => State.Initial q ∧ H.Start q) (HostStep H ch) log q) :
    ∃ a, Rfc.Runs (StartDraws4 H) (StepDraws4 UniqueEachIds4 H ch) log (q, a) := by
  induction h with
  | @nil q start => exact ⟨{}, Rfc.Runs.nil ⟨start.1, start.2, rfl⟩⟩
  | @snoc log q q' e _ step ih =>
      obtain ⟨a, run⟩ := ih
      obtain ⟨any, keeps⟩ := (hostStep_iff_anyIds4 H ch q e q').1 step
      exact ⟨a.next H ch q e q', Rfc.Runs.snoc run ⟨any, rfl, keeps⟩⟩

/-- `wholeWithIds4` with `Ipv4IdentificationUniqueEach` is `whole`: the same
logs allowed, the same logs finished, the same control-only inputs, and the
same sides and times. -/
theorem wholeWithIds4_uniqueEach (H : Hosts) (ch : Choices) :
    wholeWithIds4 UniqueEachIds4 H ch = whole H ch := by
  have ex : ∀ (log : List Ev) (P : State → Prop),
      (∃ p, Rfc.Runs (StartDraws4 H) (StepDraws4 UniqueEachIds4 H ch) log p ∧ P p.1) ↔
        ∃ q, Rfc.Runs (fun q => State.Initial q ∧ H.Start q) (HostStep H ch) log q ∧ P q := by
    intro log P
    constructor
    · rintro ⟨p, run, holds⟩
      exact ⟨p.1, runs_of_runsDraws4 run, holds⟩
    · rintro ⟨q, run, holds⟩
      obtain ⟨a, run'⟩ := runsDraws4_of_runs run
      exact ⟨(q, a), run', holds⟩
  have all : ∀ (log : List Ev) (P : State → Prop),
      (∀ p, Rfc.Runs (StartDraws4 H) (StepDraws4 UniqueEachIds4 H ch) log p → P p.1) ↔
        ∀ q, Rfc.Runs (fun q => State.Initial q ∧ H.Start q) (HostStep H ch) log q → P q := by
    intro log P
    constructor
    · intro h q run
      obtain ⟨a, run'⟩ := runsDraws4_of_runs run
      exact h (q, a) run'
    · intro h p run
      exact h p.1 (runs_of_runsDraws4 run)
  have eA : (fun log => ∃ p, Rfc.Runs (StartDraws4 H) (StepDraws4 UniqueEachIds4 H ch) log p) =
      (whole H ch).Allowed := by
    funext log
    have := ex log (fun _ => True)
    simp only [and_true] at this
    simpa [whole, Rfc.ofSteps] using this
  have eF : (fun log =>
      (∃ p, Rfc.Runs (StartDraws4 H) (StepDraws4 UniqueEachIds4 H ch) log p ∧
          p.1.owed = [] ∧ p.1.reasm = [] ∧ p.1.held = none) ∧
        ∀ pre e post p t, log = pre ++ e :: post →
          Rfc.Runs (StartDraws4 H) (StepDraws4 UniqueEachIds4 H ch) pre p →
          (whole H ch).time e = some t → ¬ p.1.Overdue t) = (whole H ch).Finished := by
    funext log
    apply propext
    have done := ex log (fun q => q.owed = [] ∧ q.reasm = [] ∧ q.held = none)
    simp only [whole, Rfc.ofSteps, OnTimeLog]
    constructor
    · rintro ⟨fin, onTime⟩
      refine ⟨done.1 fin, ?_⟩
      intro pre e post q t eq run time
      obtain ⟨a, run'⟩ := runsDraws4_of_runs run
      exact onTime pre e post (q, a) t eq run' time
    · rintro ⟨fin, onTime⟩
      refine ⟨done.2 fin, ?_⟩
      intro pre e post p t eq run time
      exact onTime pre e post p.1 t eq (runs_of_runsDraws4 run) time
  have eC : (fun log b => ∀ p, Rfc.Runs (StartDraws4 H) (StepDraws4 UniqueEachIds4 H ch) log p →
      controlOnly (H.now p.1) log b) = (whole H ch).controlOnly := by
    funext log b
    exact propext (all log (fun q => controlOnly (H.now q) log b))
  unfold wholeWithIds4
  rw [eA, eF, eC]

end FictionetSpec.Ip.Host.Whole

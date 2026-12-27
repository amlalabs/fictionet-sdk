import RfcRefines

/-! Two relations on the runs of one log: one `strong` that `step` allows wherever `strong` does.
When the log has a run of `strong`, every run of `step` on it is a run of `strong`, if two states
that are alike at the start stay so (`runs_beside`). -/

open Machines

set_option autoImplicit false

namespace IpLayerTop

variable {Q E : Type} {init : Q → Prop} {step strong : Q → E → Q → Prop}

theorem runs_step_imp (weaker : ∀ {a e b}, strong a e b → step a e b) {log : List E} {q : Q}
    (run : Rfc.Runs init strong log q) : Rfc.Runs init step log q := by
  induction run with
  | nil start => exact .nil start
  | snoc _ one ih => exact ih.snoc (weaker one)

/-- A run each of whose events keeps the stronger relation is a run of it. -/
theorem runs_step_mem {log : List E} {q : Q} (run : Rfc.Runs init step log q)
    (stronger : ∀ e ∈ log, ∀ {a b}, step a e b → strong a e b) : Rfc.Runs init strong log q := by
  induction run with
  | nil start => exact .nil start
  | snoc _ one ih =>
    exact (ih fun e inside => stronger e (List.mem_append_left _ inside)).snoc
      (stronger _ (List.mem_append_right _ List.mem_cons_self) one)

theorem runs_prefix {log more : List E} {q : Q} (run : Rfc.Runs init step (log ++ more) q) :
    ∃ q', Rfc.Runs init step log q' := by
  generalize whole : log ++ more = all at run
  induction run generalizing more with
  | nil start =>
    obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp whole
    exact ⟨_, .nil start⟩
  | snoc before one ih =>
    rcases List.eq_nil_or_concat more with rfl | ⟨rest, last, rfl⟩
    · rw [List.append_nil] at whole; exact ⟨_, whole ▸ before.snoc one⟩
    · rw [List.concat_eq_append, ← List.append_assoc] at whole
      exact ih (List.append_inj_left' whole rfl)

/-- A run of `step` beside a run of `strong` on the same log is a run of `strong`, and the two end
alike. -/
theorem runs_beside {Alike : Q → Q → Prop} (starts : ∀ {a b}, init a → init b → Alike a b)
    (next : ∀ {a b e a' b'}, Alike a b → strong a e a' → step b e b' → strong b e b' ∧ Alike a' b')
    {log : List E} {a b : Q} (first : Rfc.Runs init strong log a) (second : Rfc.Runs init step log b) :
    Rfc.Runs init strong log b ∧ Alike a b := by
  induction first generalizing b with
  | nil start =>
    generalize empty : ([] : List E) = log at second
    cases second with
    | nil start' => exact ⟨.nil start', starts start start'⟩
    | snoc _ _ => exact absurd empty.symm (by simp)
  | @snoc log _ _ e _ one ih =>
    generalize whole : log ++ [e] = all at second
    cases second with
    | nil _ => exact absurd whole (by simp)
    | snoc before one' =>
      obtain ⟨rfl, same⟩ := List.append_inj' whole rfl
      obtain rfl := List.singleton_inj.mp same
      obtain ⟨run, alike⟩ := ih before
      obtain ⟨moved, alike'⟩ := next alike one one'
      exact ⟨run.snoc moved, alike'⟩

/-- On a log that `strong` allows, and on each first part of it, the runs of the two are the same. -/
theorem runs_prefix_iff {Alike : Q → Q → Prop} (weaker : ∀ {a e b}, strong a e b → step a e b)
    (starts : ∀ {a b}, init a → init b → Alike a b)
    (next : ∀ {a b e a' b'}, Alike a b → strong a e a' → step b e b' → strong b e b' ∧ Alike a' b')
    {log pre post : List E} (allowed : ∃ q, Rfc.Runs init strong log q) (part : log = pre ++ post)
    (q : Q) : Rfc.Runs init strong pre q ↔ Rfc.Runs init step pre q := by
  obtain ⟨_, run⟩ := allowed
  obtain ⟨_, first⟩ := runs_prefix (part ▸ run)
  exact ⟨runs_step_imp weaker, fun second =>
    (runs_beside (init := init) (step := step) (strong := strong) starts next first second).1⟩

end IpLayerTop

module

@[expose] public section

/-!
# Finite runs

Two shapes of finite execution of a step relation, and the facts every
engine otherwise proves for its own copy:

* `Run step s inputs outputs t`: a run from `s` to `t` that records each
  input and what it produced, first step first.
* `Steps step s t`: `t` is reached from `s` by finitely many steps, last
  step last, with the inputs left unrecorded.

An invariant that every step preserves holds at the end of every finite run
(`Run.invariant`, `Steps.invariant`). It says nothing about a step that is
never taken: progress needs the engine's own next useful step.
-/

namespace Admission

/-- A finite run of `step`, recording each input and its observation. -/
inductive Run {σ α β : Type} (step : σ → α → β → σ → Prop) : σ → List α → List β → σ → Prop where
  | nil (s : σ) : Run step s [] [] s
  | cons {s s' s'' : σ} {a : α} {«as» : List α} {o : β} {os : List β} :
      step s a o s' → Run step s' «as» os s'' → Run step s (a :: «as») (o :: os) s''

namespace Run

variable {σ α β : Type} {step : σ → α → β → σ → Prop}

theorem single {s t : σ} {a : α} {o : β} (h : step s a o t) : Run step s [a] [o] t :=
  .cons h (.nil t)

/-- Runs compose. -/
theorem append {s t u : σ} {xs ys : List α} {os ps : List β}
    (first : Run step s xs os t) (second : Run step t ys ps u) :
    Run step s (xs ++ ys) (os ++ ps) u := by
  induction first with
  | nil => exact second
  | cons head _ ih => exact .cons head (ih second)

/-- Invariant preservation lifts from one step to every finite run. -/
theorem invariant (P : σ → Prop) (preserved : ∀ s a o t, P s → step s a o t → P t)
    {s t : σ} {xs : List α} {os : List β} (run : Run step s xs os t) (before : P s) : P t := by
  induction run with
  | nil => exact before
  | cons head _ ih => exact ih (preserved _ _ _ _ before head)

/-- A finite queue drains. If taking the head of the queue is a step that
needs no admission room, the whole queue is taken in order and the run ends
with it empty. `put` places a queue in an otherwise fixed state. -/
theorem drain {γ : Type} (put : List γ → σ) (take : α) (emit : γ → β)
    (taken : ∀ x xs, step (put (x :: xs)) take (emit x) (put xs)) :
    ∀ queue : List γ, Run step (put queue) (List.replicate queue.length take) (queue.map emit) (put [])
  | [] => .nil _
  | x :: rest => .cons (taken x rest) (drain put take emit taken rest)

end Run

/-- States reached from `s` by finitely many steps. -/
inductive Steps {σ α : Type} (step : σ → α → σ → Prop) (s : σ) : σ → Prop where
  | refl : Steps step s s
  | step {mid after : σ} (a : α) (first : Steps step s mid) (next : step mid a after) :
      Steps step s after

namespace Steps

variable {σ α : Type} {step : σ → α → σ → Prop}

/-- Invariant preservation lifts from one step to every finite run. -/
theorem invariant (P : σ → Prop) (preserved : ∀ s a t, P s → step s a t → P t)
    {s t : σ} (run : Steps step s t) (before : P s) : P t := by
  induction run with
  | refl => exact before
  | step a _ next ih => exact preserved _ a _ ih next

theorem trans {s t u : σ} (first : Steps step s t) (second : Steps step t u) : Steps step s u := by
  induction second with
  | refl => exact first
  | step a _ next ih => exact .step a ih next

end Steps

end Admission

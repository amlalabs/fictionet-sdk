import Aeneas
import Library

/-! # Every answer of a translated body

`walk` and `answer_steps` turn a run `body = ok r` into one goal for each answer of `body`. -/

open Aeneas Aeneas.Std Result
set_option autoImplicit false

namespace IpLayerMoves

section
variable {α β γ : Type}

/-- Every answer of a bind is one of the rest, after an answer of the first call. -/
theorem answers_bind {x : Result α} {k : α → Result β} {P : β → Prop}
    (h : ∀ a, x = ok a → ∀ r, k a = ok r → P r) : ∀ r, Std.bind x k = ok r → P r := fun r ran =>
  have ⟨a, first, rest⟩ := Library.bind_ok_inv ran
  h a first r rest

theorem answers_bind_pair {δ : Type} {x : Result (α × δ)} {k : α → δ → Result β} {P : β → Prop}
    (h : ∀ a d, x = ok (a, d) → ∀ r, k a d = ok r → P r) :
    ∀ r, Std.bind x (Std.uncurry k) = ok r → P r :=
  answers_bind fun a first => h a.1 a.2 first

theorem answers_pair {δ : Type} {p : α × δ} {k : α → δ → Result β} {P : β → Prop}
    (h : ∀ r, k p.1 p.2 = ok r → P r) : ∀ r, Std.uncurry k p = ok r → P r := h

/-- Which arm a run took. -/
theorem ite_inv {c : Prop} [Decidable c] {x y z : Result α} (ran : (if c then x else y) = z) :
    (c ∧ x = z) ∨ (¬ c ∧ y = z) := by
  by_cases taken : c
  · exact .inl ⟨taken, (ite_eq_left taken).symm.trans ran⟩
  · exact .inr ⟨taken, (ite_eq_right taken).symm.trans ran⟩

theorem answers_ok {a : α} {P : α → Prop} (h : P a) : ∀ r, (ok a : Result α) = ok r → P r :=
  fun _ ran => Library.ok_inj ran ▸ h

theorem answers_ite {c : Prop} [Decidable c] {t e : Result α} {P : α → Prop}
    (yes : c → ∀ r, t = ok r → P r) (no : ¬ c → ∀ r, e = ok r → P r) :
    ∀ r, (if c then t else e) = ok r → P r := by
  split
  · exact yes ‹_›
  · exact no ‹_›

end

/-- `walk ran r`, for `ran : x = ok r`: every answer of `x` is to meet the goal. -/
macro "walk " ran:ident x:ident : tactic =>
  `(tactic| (revert $ran; revert $x; show ∀ r, _ = Result.ok r → _))

/-- `answer_steps` takes a goal `∀ r, body = ok r → P r` through the binds, pairs, matches and `if`s
of `body`: one goal `P r` for each answer, with the calls before it as hypotheses. -/
syntax "answer_steps" : tactic

macro_rules
  | `(tactic| answer_steps) =>
    `(tactic| repeat' first
      | with_reducible refine answers_ok ?_
      | (with_reducible_and_instances refine answers_bind_pair ?_; intro _ _ _)
      | (with_reducible_and_instances refine answers_bind ?_; intro _ _)
      | with_reducible_and_instances refine answers_pair ?_
      | with_reducible refine answers_ite (fun _ => ?_) (fun _ => ?_)
      | split)

/-- `moves_back [e, …]` closes a reflexive and transitive relation between the first and the last
state of a run: the last step is one of the lemmas `e`, then the step before it. -/
syntax "moves_back" " [" term,* "]" : tactic

macro_rules
  | `(tactic| moves_back [$es,*]) => do
    let steps ← es.getElems.mapM fun e => `(tacticSeq| refine .trans ?_ $e)
    `(tactic| repeat (first | exact .refl _ | (first $[| $steps]*)))

end IpLayerMoves

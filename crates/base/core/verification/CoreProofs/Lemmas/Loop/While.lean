module

public import CoreProofs.Lemmas.Loop.Admissible
public import Library
import all Aeneas.Std.Primitives
import all Init.Internal.Order.Basic

@[expose] public section

/-! # Reading a translated `while` loop

Aeneas writes a Rust `while` (or `loop`) as `Std.loop body`: the body
answers `cont x'` to go round again from `x'`, or `done r` to stop with
`r`. `loopWhile_iff` states every run of `Std.loop body` that answers as
`LoopWhile Step Done`, from one round of the body (`step_iff`, `done_iff`);
the fixpoint induction is written here once, so no effect file writes one. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Loop

/-- The run of a loop from `x` to `r`: the body stops with `r` (`done`), or
goes round to `x'` and the loop answers `r` from there (`step`). -/
inductive LoopWhile {α β : Type} (Step : α → α → Prop) (Done : α → β → Prop) : α → β → Prop
  | done {x : α} {r : β} (stop : Done x r) : LoopWhile Step Done x r
  | step {x x' : α} {r : β} (next : Step x x') (rest : LoopWhile Step Done x' r) :
      LoopWhile Step Done x r

/-- A loop, from one round of its body: a round that goes on is `Step`, one
that stops is `Done`. -/
theorem loopWhile_iff {α β : Type} (body : α → Result (ControlFlow α β))
    (Step : α → α → Prop) (Done : α → β → Prop)
    (step_iff : ∀ x x', body x = ok (.cont x') ↔ Step x x')
    (done_iff : ∀ x r, body x = ok (.done r) ↔ Done x r) :
    ∀ x r, Std.loop body x = ok r ↔ LoopWhile Step Done x r := by
  intro x r
  constructor
  · revert x r
    apply Std.loop.fixpoint_induct
      (motive := fun f => ∀ x r, f x = ok r → LoopWhile Step Done x r)
    · exact answers_admissible1 (LoopWhile Step Done)
    · intro f ih x r h
      dsimp only at h
      obtain ⟨cf, hbody, hcont⟩ := Library.bind_ok_inv h
      cases cf with
      | cont x' => exact .step ((step_iff x x').mp hbody) (ih x' r hcont)
      | done y =>
        have same : y = r := Library.ok_inj hcont
        subst same
        exact .done ((done_iff x y).mp hbody)
  · intro run
    induction run with
    | done stop =>
      rw [Std.loop, (done_iff _ _).mpr stop, bind_ok]
    | step next _ ih =>
      rw [Std.loop, (step_iff _ _).mpr next, bind_ok]
      exact ih

end Loop

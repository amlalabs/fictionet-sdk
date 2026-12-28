import Library

/-! # Two lists matched one for one, joined, split and shortened -/

set_option autoImplicit false

namespace UdpLayerTop

theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {a1 a2 : List α} {b1 b2 : List β}
    (h1 : List.Forall₂ R a1 b1) (h2 : List.Forall₂ R a2 b2) :
    List.Forall₂ R (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact .cons hab ih

/-- The parts of a list stand for the parts of the other. -/
theorem forall₂_split {α β : Type} {R : α → β → Prop} {a1 a2 : List α} {b : List β} (all : List.Forall₂ R (a1 ++ a2) b) :
    ∃ b1 b2, List.Forall₂ R a1 b1 ∧ List.Forall₂ R a2 b2 ∧ b = b1 ++ b2 := by
  have first := List.forall₂_take a1.length all
  have rest := List.forall₂_drop a1.length all
  rw [List.take_left] at first
  rw [List.drop_left] at rest
  exact ⟨_, _, first, rest, (List.take_append_drop _ b).symm⟩

/-- Two lists matched one for one, each less the element at `i`. -/
theorem forall₂_eraseIdx {α β : Type*} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : ∀ i, List.Forall₂ R (xs.eraseIdx i) (ys.eraseIdx i) := by
  induction h with
  | nil => exact fun _ => .nil
  | cons head rest ih => exact fun i => match i with
    | 0 => rest
    | i + 1 => .cons head (ih i)

end UdpLayerTop

module
public import Machine
@[expose] public section

/-! The specs of the two small machines in `Example.lean`: `Evens`, which
holds one even byte and drops odd ones, below `Slot`, which holds one byte.
The upper spec assumes it only ever hears even bytes; the lower guarantees it
only ever gives them. Spec level only: nothing here reads a translation. -/

open Aeneas.Std

namespace Machines.Example

/-- The spec state of a one-byte holder. -/
structure Held where
  heard : List U8
  said : List U8
  held : Option U8

def even (x : U8) : Prop := (x &&& 1#u8) = 0#u8

def natRank : Rank Nat := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩

/-- A pull gives the held byte, if any, and empties the holder. -/
def heldOut : Outlet Held U8 where
  K := Nat
  rank := natRank
  measure a := if a.held.isSome then 1 else 0
  give a o a' := o = a.held ∧ a' = { a with said := a.said ++ a.held.toList, held := none }
  some_lt := by
    rintro ⟨h, s, held⟩ b' x ⟨e, rfl⟩
    simp only at e
    subst e
    show (0 : Nat) < 1
    decide
  none_le := by
    rintro ⟨h, s, held⟩ b' ⟨e, rfl⟩
    simp only at e
    subst e
    exact Or.inr rfl

/-- The state after `Evens` takes `x`. -/
def keepEven (a : Held) (x : U8) : Held :=
  ⟨a.heard ++ [x], a.said, if (x &&& 1#u8) = 0#u8 then some x else none⟩

/-- Takes one byte when empty and keeps it if it is even. -/
def evensSpec : Spec Held U8 U8 where
  init a := a = ⟨[], [], none⟩
  take a _ xs a' := (xs = [] ∧ a' = a) ∨ ∃ x, xs = [x] ∧ a.held = none ∧ a' = keepEven a x
  out := heldOut
  heard a := a.heard
  said a := a.said
  Inv a := (∀ x ∈ a.said, even x) ∧ ∀ x, a.held = some x → even x
  Assumes _ := True
  Guarantees tr := ∀ x ∈ tr, even x

/-- Takes one byte when empty. -/
def slotSpec : Spec Held U8 U8 where
  init a := a = ⟨[], [], none⟩
  take a _ xs a' := (xs = [] ∧ a' = a) ∨
    ∃ x, xs = [x] ∧ a.held = none ∧ a' = { a with heard := a.heard ++ [x], held := some x }
  out := heldOut
  heard a := a.heard
  said a := a.said
  Inv _ := True
  Assumes tr := ∀ x ∈ tr, even x
  Guarantees _ := True

theorem evens_laws : evensSpec.Laws where
  init_heard h := by subst h; rfl
  init_said h := by subst h; rfl
  take_heard := by
    rintro a now xs a' (⟨rfl, rfl⟩ | ⟨x, rfl, _, rfl⟩) <;> simp [evensSpec, keepEven]
  take_said := by
    rintro a now xs a' (⟨rfl, rfl⟩ | ⟨x, rfl, _, rfl⟩) <;> rfl
  take_nil := by
    intro a now a' t
    rcases t with ⟨_, rfl⟩ | ⟨x, e, _, _⟩
    · exact Rank.le_refl _ _
    · simp at e
  give_heard := by rintro a o a' ⟨_, rfl⟩; rfl
  give_said := by rintro a o a' ⟨rfl, rfl⟩; rfl
  inv_init h := by
    subst h
    exact ⟨(fun _ m => by cases m), (fun _ m => by cases m)⟩
  inv_take := by
    rintro a now xs a' ⟨hs, hh⟩ (⟨_, rfl⟩ | ⟨x, _, _, rfl⟩)
    · exact ⟨hs, hh⟩
    · refine ⟨hs, fun y hy => ?_⟩
      by_cases ev : (x &&& 1#u8) = 0#u8
      · simp only [keepEven, ev, ↓reduceIte, Option.some.injEq] at hy
        subst hy
        exact ev
      · simp [keepEven, ev] at hy
  inv_give := by
    rintro a o a' ⟨hs, hh⟩ ⟨_, rfl⟩
    refine ⟨fun y hy => ?_, fun y hy => by simp at hy⟩
    simp only [List.mem_append] at hy
    rcases hy with hy | hy
    · exact hs y hy
    · cases e : a.held with
      | none => simp [e] at hy
      | some z =>
        simp only [e, Option.toList_some, List.mem_singleton] at hy
        subst hy
        exact hh _ e
  guarantees h := h.1

theorem slot_laws : slotSpec.Laws where
  init_heard h := by subst h; rfl
  init_said h := by subst h; rfl
  take_heard := by
    rintro a now xs a' (⟨rfl, rfl⟩ | ⟨x, rfl, _, rfl⟩) <;> simp [slotSpec]
  take_said := by
    rintro a now xs a' (⟨rfl, rfl⟩ | ⟨x, rfl, _, rfl⟩) <;> rfl
  take_nil := by
    intro a now a' t
    rcases t with ⟨_, rfl⟩ | ⟨x, e, _, _⟩
    · exact Rank.le_refl _ _
    · simp at e
  give_heard := by rintro a o a' ⟨_, rfl⟩; rfl
  give_said := by rintro a o a' ⟨rfl, rfl⟩; rfl
  inv_init _ := trivial
  inv_take _ _ := trivial
  inv_give _ _ := trivial
  guarantees _ := trivial

/-- In every state the pair's spec reaches, every byte the upper machine has
taken is even. -/
theorem upper_hears_evens {a : Held × Held} (h : (evensSpec.over slotSpec).Inv a) :
    ∀ x ∈ a.2.heard, even x :=
  h.2.2.2

end Machines.Example

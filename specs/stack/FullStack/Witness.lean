module
public import FullStack.Tower
public import Example
@[expose] public section

/-! The contracts of `Contracts.lean` can be met. Core's two small translated
machines (`core/src/stack/example.rs`) stand in for the four of the tower:
three `Evens` under a `Slot`, joined by the identity. Every input of the
tower theorems is supplied here by `exact` with a theorem about a
translation, so `tower_proved` and `tower_reach` hold of a real translated
stack of four with no hypothesis left. The real tower is discharged the same
way, with the lanes' theorems in place of these. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace FullStack.Witness

open Machines Machines.Example

/-- `Evens`, as a lane would hand it over. -/
def evensM : Machine Unit stack.example.Evens Held U8 U8 U8 U8 where
  layer := evens
  new := evensNew
  spec := fun _ => evensSpec
  R := evensR
  Valid := fun _ => True

/-- `Slot`, as a lane would hand it over. -/
def slotM : Machine Unit stack.example.Slot Held U8 U8 U8 U8 where
  layer := slot
  new := slotNew
  spec := fun _ => slotSpec
  R := slotR
  Valid := fun _ => True

theorem evens_proved : evensM.Proved :=
  ⟨evens_starts, fun _ _ => evens_refines, fun _ _ => evens_laws, fun _ _ => evens_progress⟩

theorem slot_proved : slotM.Proved :=
  ⟨slot_starts, fun _ _ => slot_refines, fun _ _ => slot_laws, fun _ _ => slot_progress⟩

/-- An `Evens` on top never leaves the pair waiting on itself: when it has no
room below, its upward place is full, and that is an output of the pair. -/
theorem evens_free {A X : Type} (Sp : Spec A U8 X U8 U8) (f : X → U8) (g : U8 → U8) :
    Sp.Free evensSpec f g := by
  intro a _ _ full _ _
  exact Or.inl full

/-! The three joins. Each rank comes from core's `Calm`, the outer two over
the states of the pair below. -/

def b₁ : Boundary evensM evensM where
  Agree := fun _ _ => True
  joint := fun _ _ => evensCalm.joint id id evensCalm

noncomputable def calm₁ : Calm (Spec.stack (evensCalm.joint id id evensCalm)) :=
  evensCalm.stack id id evensCalm

noncomputable def b₂ : Boundary (evensM.stack evensM b₁) evensM where
  Agree := fun _ _ => True
  joint := fun _ _ => calm₁.joint id id evensCalm

noncomputable def calm₂ : Calm (Spec.stack (calm₁.joint id id evensCalm)) :=
  calm₁.stack id id evensCalm

noncomputable def b₃ : Boundary ((evensM.stack evensM b₁).stack evensM b₂) slotM where
  Agree := fun _ _ => True
  joint := fun _ _ => calm₂.joint id id slotCalm

theorem b₁_proved : b₁.Proved where
  fitUp := fun _ _ _ _ _ _ _ => trivial
  fitDown := fun _ _ _ _ _ _ _ => trivial
  free := fun _ _ _ _ _ => evens_free _ id id

theorem b₂_proved : b₂.Proved where
  fitUp := fun _ _ _ _ _ _ _ => trivial
  fitDown := fun _ _ _ _ _ _ _ => trivial
  free := fun _ _ _ _ _ => evens_free _ id id

/-- The top join fits: the `Evens` below gives only even bytes up, which is
what the `Slot` assumes. -/
theorem b₃_proved : b₃.Proved where
  fitUp := fun _ _ _ _ _ _ h x hx => h x (by simpa using hx)
  fitDown := fun _ _ _ _ _ _ _ => trivial
  free := fun _ _ _ _ _ => slot_free _ id id

/-- One configuration for the four. -/
def split (_ : Unit) : ((Unit × Unit) × Unit) × Unit := ((((), ()), ()), ())

/-- The tower of four translated machines meets the whole contract. -/
theorem four_proved : (tower evensM evensM evensM slotM b₁ b₂ b₃ split).Proved :=
  tower_proved evens_proved evens_proved evens_proved slot_proved b₁_proved b₂_proved b₃_proved
    (fun _ _ => ⟨trivial, trivial, trivial⟩)

/-- The translated stack of four, run by any world: it is built, and every
state it reaches is related to a state of the four specs in which each
machine's invariant holds and the traces agree at each join. -/
theorem four_reach :
    ∃ s a, (tower evensM evensM evensM slotM b₁ b₂ b₃ split).new () = ok (some s) ∧
      (Spec.stack (b₃.joint (((), ()), ()) ())).init a ∧
      stackR (stackR (stackR evensR evensR) evensR) slotR s a ∧
      ∀ s', Reach (tower evensM evensM evensM slotM b₁ b₂ b₃ split).layer s s' →
        ∃ a', stackR (stackR (stackR evensR evensR) evensR) slotR s' a' ∧
          (Spec.stack (b₃.joint (((), ()), ()) ())).Inv a' :=
  tower_reach evens_proved evens_proved evens_proved slot_proved b₁_proved b₂_proved b₃_proved
    (split := split) (fun _ _ => ⟨trivial, trivial, trivial⟩) (cfg := ())
    ⟨trivial, trivial, trivial, trivial⟩

#print axioms four_proved
#print axioms four_reach

end FullStack.Witness

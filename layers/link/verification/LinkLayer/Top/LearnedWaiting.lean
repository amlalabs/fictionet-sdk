import LinkLayer.Top.Learned

/-! # A lookup goes on when another pair is taught -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLearn

/-- A lookup of another address stays in its place, unless its request is not written yet (`Unasked`) and no place is free
(`Free`); the place may forget a failure of the taught address, and no other. -/
theorem Learned.waiting {s s' : ArrayLink} {t : U64} {address : U32} {mac : Std.Array U8 6#usize} (learned : Learned s t address mac s')
    {i : Nat} {row : Neighbour} (read : (rows s)[i]? = some row) (waiting : Waiting row) (other : row.address ≠ address)
    (keeps : Unasked row t → ∃ m ∈ rows s, Free m t) :
    ∃ failed, (rows s')[i]? = some { row with failed } ∧ (failed = row.failed ∨ row.failed.address = address) := by
  have table := learned.table
  generalize rows s' = found at table
  have forgotten : ((rows s).map (unfailed address))[i]? = some (unfailed address row) := by
    rw [List.getElem?_map, read]; rfl
  have mine : (unfailed address row).failed = row.failed ∨ row.failed.address = address := by
    unfold unfailed
    split
    · exact .inr ‹_›
    · exact .inl rfl
  have apart {j : Nat} {old : Neighbour} (at_ : (rows s)[j]? = some old) (why : old ≠ row) : j ≠ i := by
    rintro rfl
    exact why (Option.some.inj (at_.symm.trans read))
  cases table with
  | group | locked => exact ⟨_, read, .inl rfl⟩
  | full => exact ⟨_, forgotten, mine⟩
  | merged _ at_ named =>
    exact ⟨_, (List.getElem?_set_ne (apart at_ fun same => other (same ▸ named))).trans read, .inl rfl⟩
  | renewed _ at_ named =>
    exact ⟨_, (List.getElem?_set_ne (apart at_ fun same => other (same ▸ named))).trans forgotten, mine⟩
  | added _ _ at_ first =>
    refine ⟨_, (List.getElem?_set_ne (apart at_ fun same => ?_)).trans forgotten, mine⟩
    rw [same] at first
    have notFree : ¬ Free row t := by
      rintro (kept | ⟨_, _, kept⟩) <;> simp [Waiting, kept] at waiting
    obtain ⟨noneFree, waits | ⟨free | ⟨live, _⟩, _⟩⟩ := first.resolve_left notFree
    · obtain ⟨m, held, free⟩ := keeps waits
      exact noneFree m held free
    · exact notFree free
    · simp [Waiting, live.1] at waiting

end LinkLearn

#print axioms LinkLearn.Learned.waiting

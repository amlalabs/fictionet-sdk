import LinkLayer.Inv.State.Memory

/-! # A place read or written is one of the table's

A read or write that ends was within the places, and gives or changes that one. First for a slice, then for an array
and for each table of a host's memory. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

section Slices

variable {α : Type} {places : Slice α} {i : Usize} {x : α}

theorem slice_index_bounds (read : places.index_usize i = ok x) :
    i.val < places.val.length ∧ places.val[i.val]? = some x := by
  have here : places.val[i.val]? = some x := by
    unfold Slice.index_usize at read
    split at read <;> simp_all
  exact ⟨(List.getElem?_eq_some_iff.mp here).1, here⟩

theorem slice_update_bounds {after : Slice α} (write : places.update i x = ok after) :
    i.val < places.val.length ∧ after.val = places.val.set i.val x := by
  have inside : i.val < places.val.length := by
    by_contra beyond
    simp [Slice.update, List.getElem?_eq_none (Nat.le_of_not_lt beyond)] at write
  obtain ⟨_, ran, rfl⟩ := Library.ok_of_spec (Slice.update_spec places i x inside)
  obtain rfl := Library.ok_inj (ran.symm.trans write)
  exact ⟨inside, by simp [Slice.set, Slice.setAtNat]⟩

theorem slice_index_mut_bounds {put : α → Slice α} (lent : places.index_mut_usize i = ok (x, put)) :
    i.val < places.val.length ∧ places.val[i.val]? = some x ∧ ∀ v, (put v).val = places.val.set i.val v := by
  unfold Slice.index_mut_usize at lent
  obtain ⟨_, read, lent⟩ := Library.bind_ok_inv lent
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj lent
  obtain ⟨inside, here⟩ := slice_index_bounds read
  exact ⟨inside, here, fun v => by simp [Slice.set, Slice.setAtNat]⟩

end Slices

section Arrays

variable {α : Type} {n : Usize} (places : Std.Array α n) (i : Usize) (x : α)

theorem array_index_bounds (read : places.to_slice.index_usize i = ok x) :
    i.val < places.val.length ∧ places.val[i.val]? = some x := by
  simpa only [Array.val_to_slice] using slice_index_bounds read

theorem array_update_bounds (after : Slice α) (write : places.to_slice.update i x = ok after) :
    i.val < places.val.length ∧ (arrayMutBack places after).val = places.val.set i.val x := by
  obtain ⟨inside, set⟩ := slice_update_bounds write
  rw [Array.val_to_slice] at inside set
  exact ⟨inside, by rw [arrayMutBack_val _ _ (by rw [set, List.length_set, places.property]), set]⟩

theorem array_index_mut_bounds (put : α → Slice α) (lent : places.to_slice.index_mut_usize i = ok (x, put)) :
    i.val < places.val.length ∧ places.val[i.val]? = some x ∧
      ∀ v, (arrayMutBack places (put v)).val = places.val.set i.val v := by
  obtain ⟨inside, here, set⟩ := slice_index_mut_bounds lent
  rw [Array.val_to_slice] at inside here
  simp only [Array.val_to_slice] at set
  exact ⟨inside, here, fun v => by rw [arrayMutBack_val _ _ (by rw [set, List.length_set, places.property]), set]⟩

end Arrays

variable {lm : _root_.Link.Calls.LinkMemory}

theorem nb_index_bounds (places : lm.Neighbours) (i : Usize) (x : Neighbour) (read : places.to_slice.index_usize i = ok x) :
    i.val < places.val.length ∧ places.val[i.val]? = some x := by
  simpa only [nb_slice_val] using slice_index_bounds read

theorem nb_index_mut_bounds (places : lm.Neighbours) (i : Usize) (x : Neighbour) (put : Neighbour → Slice Neighbour)
    (lent : places.to_slice.index_mut_usize i = ok (x, put)) :
    i.val < places.val.length ∧ places.val[i.val]? = some x ∧ ∀ v, (places.back (put v)).val = places.val.set i.val v := by
  obtain ⟨inside, here, set⟩ := slice_index_mut_bounds lent
  simp only [nb_slice_val] at inside here set
  exact ⟨inside, here, fun v => by rw [places.back_val _ (by rw [set, List.length_set]), set]⟩

theorem cache_index_bounds (places : lm.Neighbours6) (i : Usize) (x : nd.Neighbour6) (read : places.to_slice.index_usize i = ok x) :
    i.val < places.val.length ∧ places.val[i.val]? = some x := by
  simpa only [cache_slice_val] using slice_index_bounds read

theorem cache_index_mut_bounds (places : lm.Neighbours6) (i : Usize) (x : nd.Neighbour6) (put : nd.Neighbour6 → Slice nd.Neighbour6)
    (lent : places.to_slice.index_mut_usize i = ok (x, put)) :
    i.val < places.val.length ∧ places.val[i.val]? = some x ∧ ∀ v, (places.back (put v)).val = places.val.set i.val v := by
  obtain ⟨inside, here, set⟩ := slice_index_mut_bounds lent
  simp only [cache_slice_val] at inside here set
  exact ⟨inside, here, fun v => by rw [places.back_val _ (by rw [set, List.length_set]), set]⟩

theorem cache_update_bounds (places : lm.Neighbours6) (i : Usize) (x : nd.Neighbour6) (after : Slice nd.Neighbour6)
    (write : places.to_slice.update i x = ok after) :
    i.val < places.val.length ∧ (places.back after).val = places.val.set i.val x := by
  obtain ⟨inside, set⟩ := slice_update_bounds write
  rw [cache_slice_val] at inside set
  exact ⟨inside, by rw [places.back_val _ (by rw [set, List.length_set]), set]⟩

end LinkLayerState

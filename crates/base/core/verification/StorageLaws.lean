module

public import FictionetCore
import all FictionetCore.Groups.layer_Places
import all FictionetCore.Groups.layer_Places_Blanket_place
import all FictionetCore.Groups.layer_Rows
import all FictionetCore.Groups.layer_Rows_Blanket_count
import all FictionetCore.Groups.layer_Rows_Blanket_row

@[expose] public section

/-! # The laws of the storage a user supplies

A layer is generic in its storage: the caller hands it the memory it reads
and writes, through `AsRef` and `AsMut` views of slices and the `Rows` of a
table. These are the laws a top theorem may assume of that storage, and the
only hypotheses on it that `#stack_shape` accepts
(`rfc-acceptance/RfcAcceptance.lean`, `storageForms`), besides
`PoolProofs.Lawful` of `Pool.lean`. Each is a property of the storage's
views alone: it names no state of the layer, no input and no size.
-/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines.Storage

/-- `as_ref` and `as_mut` show the same slice, and what is written back
through `as_mut` at that length is what `as_ref` then shows. -/
def SliceLawful {X T : Type} (r : core.convert.AsRef X (Slice T))
    (m : core.convert.AsMut X (Slice T)) : Prop :=
  ∀ x, ∃ s back, core.convert.AsRef.as_ref r x = ok s ∧
    core.convert.AsMut.as_mut m x = ok (s, back) ∧
    ∀ s', Slice.length s' = Slice.length s → core.convert.AsRef.as_ref r (back s') = ok s'

/-- A table's rows: `row` and `row_mut` read the same row; a row written
back through `row_mut` is read back as written, the count and every other
row unchanged (rows do not alias); there is no row from the count on; and
writing back nothing where there was nothing changes nothing. -/
def RowsLawful {R T : Type} (rows : layer.Rows R T) : Prop :=
  (∀ t i, ∃ o back, layer.Rows.row rows t i = ok o ∧ layer.Rows.row_mut rows t i = ok (o, back)) ∧
  (∀ t i s back, layer.Rows.row_mut rows t i = ok (some s, back) → ∀ s',
    layer.Rows.count rows (back (some s')) = layer.Rows.count rows t ∧
    ∀ j, layer.Rows.row rows (back (some s')) j =
      if j = i then ok (some s') else layer.Rows.row rows t j) ∧
  (∀ t n i, layer.Rows.count rows t = ok n → n.val ≤ i.val → layer.Rows.row rows t i = ok none) ∧
  (∀ t i back, layer.Rows.row_mut rows t i = ok (none, back) → back none = t)

/-- A table whose places may be empty, read through its `Rows`: a row put
into a place was put into an empty one, and is read back there, the count
and every other row unchanged; a row taken out was there, and the place
then reads empty, the count and every other row unchanged; a refused `place`
and an empty `take` change nothing. -/
def PlacesLawful {R T : Type} (places : layer.Places R T) : Prop :=
  (∀ t i x t', layer.Places.place places t i x = ok (.Ok (), t') →
    layer.Rows.row places.RowsInst t i = ok none ∧
    layer.Rows.count places.RowsInst t' = layer.Rows.count places.RowsInst t ∧
    ∀ j, layer.Rows.row places.RowsInst t' j =
      if j = i then ok (some x) else layer.Rows.row places.RowsInst t j) ∧
  (∀ t i x x' t', layer.Places.place places t i x = ok (.Err x', t') → t' = t) ∧
  (∀ t i x t', layer.Places.take places t i = ok (some x, t') →
    layer.Rows.row places.RowsInst t i = ok (some x) ∧
    layer.Rows.count places.RowsInst t' = layer.Rows.count places.RowsInst t ∧
    ∀ j, layer.Rows.row places.RowsInst t' j =
      if j = i then ok none else layer.Rows.row places.RowsInst t j) ∧
  (∀ t i t', layer.Places.take places t i = ok (none, t') → t' = t)

/-- A slice's places all hold rows: its `place` refuses and its `take` gives
nothing, so it keeps the laws. -/
theorem placesLawful_blanket {T S : Type} (r : core.convert.AsRef S (Slice T))
    (m : core.convert.AsMut S (Slice T)) : PlacesLawful (layer.Places.Blanket r m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t i x t' h
    simp [layer.Places.Blanket.place] at h
  · intro t i x x' t' h
    simp [layer.Places.Blanket.place] at h
    exact h.2.symm
  · intro t i x t' h
    simp [layer.Places.Blanket.take] at h
  · intro t i t' h
    simp [layer.Places.Blanket.take] at h
    exact h.symm

/-- Writing back through `as_mut` the very slice it showed gives the storage
back as it was. -/
def SliceKeeps {X T : Type} (m : core.convert.AsMut X (Slice T)) : Prop :=
  ∀ x s back, core.convert.AsMut.as_mut m x = ok (s, back) → back s = x

/-- Every fixed-size array keeps the slice laws. -/
theorem sliceLawful_array (α : Type) (n : Usize) :
    SliceLawful (Std.Array.Insts.CoreConvertAsRefSlice α n)
      (Std.Array.Insts.CoreConvertAsMutSlice α n) := by
  intro x
  refine ⟨_, _, rfl, rfl, ?_⟩
  intro s' hs'
  have h : s'.length = n.val := by simpa [Slice.length, x.property] using hs'
  simp [Std.Array.Insts.CoreConvertAsRefSlice.as_ref, h]

/-- Every fixed-size array gives itself back when its own slice is written back. -/
theorem sliceKeeps_array (α : Type) (n : Usize) :
    SliceKeeps (Std.Array.Insts.CoreConvertAsMutSlice α n) := by
  intro x s back h
  simp [Std.Array.Insts.CoreConvertAsMutSlice.as_mut] at h
  obtain ⟨rfl, rfl⟩ := h
  dsimp only
  split
  · exact Aeneas.Std.Array.ext _ _ (by simp)
  · rfl

private theorem list_set_opt_none {α : Type} (l : List α) (i : Nat) : l.set_opt i none = l := by
  induction l generalizing i with
  | nil => simp
  | cons hd tl ih => cases i <;> simp_all

private theorem list_set_opt_some {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons hd tl ih => cases i <;> simp_all

/-- A slice's rows keep the row laws when the slice keeps its own laws. -/
theorem rowsLawful_blanket {T S : Type} (r : core.convert.AsRef S (Slice T))
    (m : core.convert.AsMut S (Slice T)) (lawful : SliceLawful r m) (keeps : SliceKeeps m) :
    RowsLawful (layer.Rows.Blanket r m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t i
    obtain ⟨s, back, hr, hm, -⟩ := lawful t
    refine ⟨s[i]?, fun o => back (s.set_opt i o), ?_, ?_⟩
    · simp [layer.Rows.Blanket.row, hr, core.slice.Slice.get]
    · simp [layer.Rows.Blanket.row_mut, hm, core.slice.Slice.get_mut]
  · intro t i x back h s'
    obtain ⟨s, b, hr, hm, hb⟩ := lawful t
    simp [layer.Rows.Blanket.row_mut, hm, core.slice.Slice.get_mut] at h
    obtain ⟨hx, rfl⟩ := h
    have hi : i.val < s.val.length := (List.getElem?_eq_some_iff.1 hx).1
    have hlen : (s.set_opt i (some s')).length = s.length := by
      simp [Slice.length, List.length_set_opt]
    have hr' := hb _ hlen
    refine ⟨?_, ?_⟩
    · simp [layer.Rows.Blanket.count, hr, hr', Slice.len, List.length_set_opt]
    · intro j
      by_cases hji : j = i
      · subst hji
        simp [layer.Rows.Blanket.row, core.slice.Slice.get, hr', list_set_opt_some, hi]
      · have hne : i.val ≠ j.val := fun h => hji (by scalar_tac)
        simp [layer.Rows.Blanket.row, core.slice.Slice.get, hr, hr', list_set_opt_some, hji,
          List.getElem?_set_ne hne]
  · intro t n i hn hi
    obtain ⟨s, b, hr, hm, hb⟩ := lawful t
    simp [layer.Rows.Blanket.count, hr] at hn
    subst hn
    have hle : s.val.length ≤ i.val := by scalar_tac
    simp [layer.Rows.Blanket.row, core.slice.Slice.get, hr, List.getElem?_eq_none hle]
  · intro t i back h
    obtain ⟨s, b, hr, hm, hb⟩ := lawful t
    simp [layer.Rows.Blanket.row_mut, hm, core.slice.Slice.get_mut] at h
    obtain ⟨-, rfl⟩ := h
    have hs : s.set_opt i none = s := by
      rw [Slice.eq_iff]
      simp [list_set_opt_none]
    show b (s.set_opt i none) = t
    rw [hs]
    exact keeps _ _ _ hm

/-- Arrays used as rows keep the row laws. -/
theorem rowsLawful_array (α : Type) (n : Usize) :
    RowsLawful (layer.Rows.Blanket (Std.Array.Insts.CoreConvertAsRefSlice α n)
      (Std.Array.Insts.CoreConvertAsMutSlice α n)) :=
  rowsLawful_blanket _ _ (sliceLawful_array α n) (sliceKeeps_array α n)

/-- A storage whose `as_mut` write-back rebuilds it differently from what it
was keeps the slice laws, and its rows break the last row law; so
`rowsLawful_blanket` needs `SliceKeeps`. -/
example : ¬ ∀ (r : core.convert.AsRef (Slice Unit × Bool) (Slice Unit))
    (m : core.convert.AsMut (Slice Unit × Bool) (Slice Unit)),
    SliceLawful r m → RowsLawful (layer.Rows.Blanket r m) := by
  intro h
  have hl : SliceLawful ({ as_ref := fun x => ok x.1 } : core.convert.AsRef (Slice Unit × Bool) (Slice Unit))
      ({ as_mut := fun x => ok (x.1, fun s => (s, true)) } : core.convert.AsMut (Slice Unit × Bool) (Slice Unit)) :=
    fun x => ⟨x.1, fun s => (s, true), rfl, rfl, fun _ _ => rfl⟩
  have := (h _ _ hl).2.2.2 (Slice.from [] (by simp), false) 0#usize
    (fun o => ((Slice.from [] (by simp) : Slice Unit).set_opt 0#usize o, true))
    (by simp [layer.Rows.Blanket.row_mut, core.slice.Slice.get_mut])
  simp at this

end Machines.Storage

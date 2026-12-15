module

public import StorageLaws
public import Pool

@[expose] public section

/-! # Storage laws for slices, mutable slice references, and `alloc::vec::Vec`

Proves `SliceLawful`, `SliceKeeps`, `RowsLawful`, `PlacesLawful`, and
`PoolProofs.Lawful` for `[T]` (`Slice.Insts.CoreConvertAsRefSlice` /
`Slice.Insts.CoreConvertAsMutSlice`), `&mut [T]` (`core.convert.AsRefMut` /
`core.convert.AsMutMut` forwarding), and `alloc::vec::Vec<T>`
(`alloc.vec.Vec.Insts.CoreConvertAsRefSlice` /
`alloc.vec.Vec.Insts.CoreConvertAsMutSlice`). -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace Machines.Storage

/-- Mutable-reference forwarding (`&mut X`) preserves `SliceLawful`. -/
theorem sliceLawful_asRefMut {X T : Type}
    (r : core.convert.AsRef X (Slice T))
    (m : core.convert.AsMut X (Slice T))
    (h : SliceLawful r m) :
    SliceLawful (core.convert.AsRefMut r) (core.convert.AsMutMut m) :=
  h

/-- Mutable-reference forwarding (`&mut X`) preserves `SliceKeeps`. -/
theorem sliceKeeps_asMutMut {X T : Type}
    (m : core.convert.AsMut X (Slice T))
    (h : SliceKeeps m) :
    SliceKeeps (core.convert.AsMutMut m) :=
  h

/-- Blanket `Rows` over mutable-reference forwarding keeps the row laws. -/
theorem rowsLawful_blanket_asRefMut {X T : Type}
    (r : core.convert.AsRef X (Slice T))
    (m : core.convert.AsMut X (Slice T))
    (hl : SliceLawful r m) (hk : SliceKeeps m) :
    RowsLawful (layer.Rows.Blanket (core.convert.AsRefMut r) (core.convert.AsMutMut m)) :=
  rowsLawful_blanket _ _ (sliceLawful_asRefMut r m hl) (sliceKeeps_asMutMut m hk)

/-- Blanket `Places` over mutable-reference forwarding keeps the place laws. -/
theorem placesLawful_blanket_asRefMut {X T : Type}
    (r : core.convert.AsRef X (Slice T))
    (m : core.convert.AsMut X (Slice T)) :
    PlacesLawful (layer.Places.Blanket (core.convert.AsRefMut r) (core.convert.AsMutMut m)) :=
  placesLawful_blanket _ _

/-- Every slice `[T]` keeps the slice laws. -/
theorem sliceLawful_slice (α : Type) :
    SliceLawful (Slice.Insts.CoreConvertAsRefSlice α)
      (Slice.Insts.CoreConvertAsMutSlice α) :=
  fun s => ⟨s, fun s' => s', rfl, rfl, fun _ _ => rfl⟩

/-- Every slice `[T]` gives itself back when its own slice is written back. -/
theorem sliceKeeps_slice (α : Type) :
    SliceKeeps (Slice.Insts.CoreConvertAsMutSlice α) := by
  intro x s back h
  simp only [Slice.Insts.CoreConvertAsMutSlice.as_mut,
    Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- Slices `[T]` used as rows keep the row laws. -/
theorem rowsLawful_slice (α : Type) :
    RowsLawful (layer.Rows.Blanket (Slice.Insts.CoreConvertAsRefSlice α)
      (Slice.Insts.CoreConvertAsMutSlice α)) :=
  rowsLawful_blanket _ _ (sliceLawful_slice α) (sliceKeeps_slice α)

/-- Slices `[T]` used as places keep the place laws. -/
theorem placesLawful_slice (α : Type) :
    PlacesLawful (layer.Places.Blanket (Slice.Insts.CoreConvertAsRefSlice α)
      (Slice.Insts.CoreConvertAsMutSlice α)) :=
  placesLawful_blanket _ _

/-- Every mutable slice reference `&mut [T]` keeps the slice laws. -/
theorem sliceLawful_mutSlice (α : Type) :
    SliceLawful (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice α))
      (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice α)) :=
  sliceLawful_asRefMut _ _ (sliceLawful_slice α)

/-- Every mutable slice reference `&mut [T]` gives itself back when its own
slice is written back. -/
theorem sliceKeeps_mutSlice (α : Type) :
    SliceKeeps (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice α)) :=
  sliceKeeps_asMutMut _ (sliceKeeps_slice α)

/-- Mutable slice references `&mut [T]` used as rows keep the row laws. -/
theorem rowsLawful_mutSlice (α : Type) :
    RowsLawful (layer.Rows.Blanket
      (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice α))
      (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice α))) :=
  rowsLawful_blanket_asRefMut _ _ (sliceLawful_slice α) (sliceKeeps_slice α)

/-- Mutable slice references `&mut [T]` used as places keep the place laws. -/
theorem placesLawful_mutSlice (α : Type) :
    PlacesLawful (layer.Places.Blanket
      (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice α))
      (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice α))) :=
  placesLawful_blanket_asRefMut _ _

/-- Every `alloc::vec::Vec<T>` keeps the slice laws. -/
theorem sliceLawful_vec (α : Type) :
    SliceLawful (alloc.vec.Vec.Insts.CoreConvertAsRefSlice α)
      (alloc.vec.Vec.Insts.CoreConvertAsMutSlice α) :=
  fun v => ⟨v.slice, fun s' => { slice := s' }, rfl, rfl, fun _ _ => rfl⟩

/-- Every `alloc::vec::Vec<T>` gives itself back when its own slice is written
back. -/
theorem sliceKeeps_vec (α : Type) :
    SliceKeeps (alloc.vec.Vec.Insts.CoreConvertAsMutSlice α) := by
  intro v s back h
  simp only [alloc.vec.Vec.Insts.CoreConvertAsMutSlice.as_mut,
    Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  cases v
  rfl

/-- Vectors `alloc::vec::Vec<T>` used as rows keep the row laws. -/
theorem rowsLawful_vec (α : Type) :
    RowsLawful (layer.Rows.Blanket (alloc.vec.Vec.Insts.CoreConvertAsRefSlice α)
      (alloc.vec.Vec.Insts.CoreConvertAsMutSlice α)) :=
  rowsLawful_blanket _ _ (sliceLawful_vec α) (sliceKeeps_vec α)

/-- Vectors `alloc::vec::Vec<T>` used as places keep the place laws. -/
theorem placesLawful_vec (α : Type) :
    PlacesLawful (layer.Places.Blanket (alloc.vec.Vec.Insts.CoreConvertAsRefSlice α)
      (alloc.vec.Vec.Insts.CoreConvertAsMutSlice α)) :=
  placesLawful_blanket _ _

end Machines.Storage

namespace PoolProofs

/-- Mutable-reference forwarding (`&mut S`) preserves `PoolProofs.Lawful`. -/
def asRefMutLawful {S E : Type}
    (r : core.convert.AsRef S (Slice E))
    (m : core.convert.AsMut S (Slice E))
    (l : Lawful r m) :
    Lawful (core.convert.AsRefMut r) (core.convert.AsMutMut m) :=
  l

/-- Slices `[E]` are lawful in-place pool memory. -/
def sliceLawful (E : Type) :
    Lawful (Slice.Insts.CoreConvertAsRefSlice E)
      (Slice.Insts.CoreConvertAsMutSlice E) where
  view s := s
  as_ref _ := rfl
  as_mut _ := ⟨fun s' => s', rfl, fun _ _ => rfl⟩

/-- Mutable slice references `&mut [E]` are lawful in-place pool memory. -/
def mutSliceLawful (E : Type) :
    Lawful (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice E))
      (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice E)) :=
  asRefMutLawful _ _ (sliceLawful E)

/-- Vectors `alloc::vec::Vec<E>` are lawful in-place pool memory. -/
def vecLawful (E : Type) :
    Lawful (alloc.vec.Vec.Insts.CoreConvertAsRefSlice E)
      (alloc.vec.Vec.Insts.CoreConvertAsMutSlice E) where
  view v := v.slice
  as_ref _ := rfl
  as_mut _ := ⟨fun s' => { slice := s' }, rfl, fun _ _ => rfl⟩

end PoolProofs

#print axioms Machines.Storage.sliceLawful_asRefMut
#print axioms Machines.Storage.sliceKeeps_asMutMut
#print axioms Machines.Storage.rowsLawful_blanket_asRefMut
#print axioms Machines.Storage.placesLawful_blanket_asRefMut
#print axioms Machines.Storage.sliceLawful_slice
#print axioms Machines.Storage.sliceKeeps_slice
#print axioms Machines.Storage.rowsLawful_slice
#print axioms Machines.Storage.placesLawful_slice
#print axioms Machines.Storage.sliceLawful_mutSlice
#print axioms Machines.Storage.sliceKeeps_mutSlice
#print axioms Machines.Storage.rowsLawful_mutSlice
#print axioms Machines.Storage.placesLawful_mutSlice
#print axioms Machines.Storage.sliceLawful_vec
#print axioms Machines.Storage.sliceKeeps_vec
#print axioms Machines.Storage.rowsLawful_vec
#print axioms Machines.Storage.placesLawful_vec
#print axioms PoolProofs.asRefMutLawful
#print axioms PoolProofs.sliceLawful
#print axioms PoolProofs.mutSliceLawful
#print axioms PoolProofs.vecLawful

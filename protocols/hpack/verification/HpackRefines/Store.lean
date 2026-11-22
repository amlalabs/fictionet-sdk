module

public import FictionetProtoHpack

@[expose] public section

set_option autoImplicit false

/-! # Memory the caller provides

The dynamic table, and QPACK's decoder over it, keep their octets and rows
in memory the caller provides, reached through `AsRef` and `AsMut` to a
slice. `Store S E` is such memory: the two instances and the slice `view s`
both show, where writing back a slice of the same length stores it. Arrays
are stores (`array`). -/

open Aeneas Aeneas.Std Result

namespace HpackRefines

/-- Memory of type `S` holding `E`s: `AsRef` and `AsMut` show the same slice
`view s`, and writing back a slice of that length stores it. -/
class Store (S E : Type) where
  r : core.convert.AsRef S (Slice E)
  m : core.convert.AsMut S (Slice E)
  view : S → Slice E
  as_ref : ∀ s, r.as_ref s = ok (view s)
  as_mut : ∀ s, ∃ back, m.as_mut s = ok (view s, back) ∧
    ∀ x : Slice E, x.length = (view s).length → view (back x) = x

/-- Arrays are stores. -/
instance Store.array (E : Type) (N : Usize) : Store (Array E N) E where
  r := Array.Insts.CoreConvertAsRefSlice E N
  m := Array.Insts.CoreConvertAsMutSlice E N
  view a := Slice.from a.val (by scalar_tac)
  as_ref _ := rfl
  as_mut a := by
    refine ⟨_, rfl, fun x hx => ?_⟩
    have hN : x.length = N.val := by simp at hx; simpa using hx
    apply Slice.ext
    simp [hN]

theorem Store.array_length {E : Type} {N : Usize} (a : Array E N) :
    ((Store.array E N).view a).length = N.val := by
  show (Slice.from a.val _).val.length = N.val
  rw [Slice.from_val]
  exact a.property

end HpackRefines

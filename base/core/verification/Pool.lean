module

public import FictionetCore
public import Table

@[expose] public section

/-! # Lawful slices

`Lawful`: memory that is read and written in place, whose `AsRef` and `AsMut`
show the same slice, and where writing back a slice of that length stores it.
`arrayLawful`: arrays are. -/

open Aeneas Aeneas.Std Result

namespace PoolProofs

/-- Memory read and written in place: `AsRef` and `AsMut` show the same slice
`view s`, and writing back a slice of that length stores it. Arrays are lawful
(`arrayLawful`). -/
structure Lawful {S E : Type} (r : core.convert.AsRef S (Slice E))
    (m : core.convert.AsMut S (Slice E)) : Type where
  view : S → Slice E
  as_ref : ∀ s, r.as_ref s = ok (view s)
  as_mut : ∀ s, ∃ back, m.as_mut s = ok (view s, back) ∧
    ∀ x : Slice E, x.length = (view s).length → view (back x) = x

/-- Arrays are lawful. -/
def arrayLawful (E : Type) (N : Usize) :
    Lawful (Array.Insts.CoreConvertAsRefSlice E N) (Array.Insts.CoreConvertAsMutSlice E N) where
  view a := Slice.from a.val (by scalar_tac)
  as_ref a := rfl
  as_mut a := by
    refine ⟨_, rfl, fun x hx => ?_⟩
    have hN : x.length = N.val := by simp at hx; simpa using hx
    apply Slice.ext
    simp [hN]

end PoolProofs

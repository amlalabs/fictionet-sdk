import StorageLaws

/-! # A named view of `Machines.Storage.SliceLawful`

`SliceLawful r m` says, for every storage value `x`, that `as_ref` and
`as_mut` show the same slice and that a write-back of the same length is read
back. `SliceLawfulAt` names the three facts at one `x`, in the definition's
order and with its text; `SliceLawful.fields_at` gives the slice and write-back with
them. -/

open Aeneas Aeneas.Std Result
set_option autoImplicit false

namespace Machines.Storage

/-- The facts `SliceLawful r m` gives at `x`, for its slice `s` and write-back `back`, by name. -/
structure SliceLawfulAt {X T : Type} (r : core.convert.AsRef X (Slice T))
    (m : core.convert.AsMut X (Slice T)) (x : X) (s : Slice T) (back : Slice T → X) : Prop where
  ref_eq : core.convert.AsRef.as_ref r x = ok s
  mut_eq : core.convert.AsMut.as_mut m x = ok (s, back)
  back_ref : ∀ s', Slice.length s' = Slice.length s → core.convert.AsRef.as_ref r (back s') = ok s'

/-- `SliceLawful` at `x`, read by name. -/
theorem SliceLawful.fields_at {X T : Type} {r : core.convert.AsRef X (Slice T)}
    {m : core.convert.AsMut X (Slice T)} (hview : SliceLawful r m) (x : X) :
    ∃ s back, SliceLawfulAt r m x s back := by
  obtain ⟨s, back, x_ref_eq, x_mut_eq, x_back_ref⟩ := hview x
  exact ⟨s, back, x_ref_eq, x_mut_eq, x_back_ref⟩

/-- `SliceLawful`, from its named facts at every `x`. -/
theorem SliceLawfulAt.lawful {X T : Type} {r : core.convert.AsRef X (Slice T)}
    {m : core.convert.AsMut X (Slice T)}
    (hview : ∀ x, ∃ s back, SliceLawfulAt r m x s back) : SliceLawful r m := by
  intro x
  obtain ⟨s, back, x_ref_eq, x_mut_eq, x_back_ref⟩ := hview x
  exact ⟨s, back, x_ref_eq, x_mut_eq, x_back_ref⟩

end Machines.Storage

module

public import Aeneas

@[expose] public section

/-! # A clone that gives the value itself

`Copies c`: Rust's `clone` through the instance `c` returns, and what it
gives equals what it was given. An array or a vector copies when its elements
do.
-/

open Aeneas Aeneas.Std Result

namespace Machines.Storage

/-- `clone` returns, and gives a value equal to its argument. -/
def Copies {T : Type} (c : core.clone.Clone T) : Prop :=
  ∀ x, c.clone x = ok x

theorem copies_array {T : Type} {c : core.clone.Clone T} (h : Copies c) (N : Usize) :
    Copies (core.clone.CloneArray N c) := by
  intro a
  have e := core.array.CloneArray.clone_spec c a (fun x _ => h x)
  change core.array.CloneArray.clone c a = ok a
  cases r : core.array.CloneArray.clone c a <;> simp_all

theorem copies_vec {T : Type} {c : core.clone.Clone T} (h : Copies c) :
    Copies (core.clone.CloneallocvecVec c) := by
  rintro ⟨s⟩
  have e := Slice.clone_spec (clone := c.clone) (s := s) (fun x _ => h x)
  change alloc.vec.CloneVec.clone c ⟨s⟩ = ok ⟨s⟩
  unfold alloc.vec.CloneVec.clone
  cases r : Slice.clone c.clone s <;> simp_all

end Machines.Storage

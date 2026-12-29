module

public import Aeneas
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Set.Finite.List

/-! # There are finitely many octets, and finitely many vectors of what there are finitely many of

A vector is no longer than a `usize` counts. -/

open Aeneas Aeneas.Std

namespace NetAccept

public instance : Finite U8 :=
  .of_injective (·.bv.toFin) fun _ _ same => UScalar.eq_of_val_eq (congrArg Fin.val same)

public instance {T : Type} [Finite T] : Finite (alloc.vec.Vec T) :=
  have : Finite {l : List T | l.length ≤ Usize.max} := List.finite_length_le T _
  .of_injective (fun v => (⟨v.val, by simp⟩ : {l : List T | l.length ≤ Usize.max})) fun _ _ same =>
    alloc.vec.Vec.ext _ _ (congrArg Subtype.val same)

end NetAccept

module

public import Aeneas
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Set.Finite.List

/-! # There are finitely many vectors of octets

A vector is no longer than a `usize` counts. -/

open Aeneas Aeneas.Std

public theorem finite_octets : Finite (alloc.vec.Vec U8) :=
  have : Finite U8 := .of_injective (·.bv.toFin) fun _ _ same => UScalar.eq_of_val_eq (congrArg Fin.val same)
  have : Finite {l : List U8 | l.length ≤ Usize.max} := List.finite_length_le U8 _
  .of_injective (fun v => (⟨v.val, by simp⟩ : {l : List U8 | l.length ≤ Usize.max})) fun _ _ same =>
    alloc.vec.Vec.ext _ _ (congrArg Subtype.val same)

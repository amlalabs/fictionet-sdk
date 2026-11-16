module

public import FictionetProtoPrefixInt
public import Spec
public import SpecFacts

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_prefix_int
open PrefixInt
open PrefixIntFacts

namespace PrefixIntRefines

/-! ## The prefix mask -/

/-- A program that meets a specification returns a value that meets it. -/
theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem prefix_size_spec (p : U8) :
    ∃ q, prefix_int.prefix_size p = ok q ∧ 1 ≤ q.val ∧ q.val ≤ 8 ∧
      (1 ≤ p.val → p.val ≤ 8 → q = p) := by
  unfold prefix_int.prefix_size
  split
  · rename_i h
    refine ⟨1#u8, rfl, by simp, by simp, fun h1 _ => ?_⟩
    rw [h] at h1; simp at h1
  · rename_i h0
    split
    · rename_i h8
      refine ⟨8#u8, rfl, by simp, by simp, fun _ h => ?_⟩
      scalar_tac
    · rename_i h8
      refine ⟨p, rfl, ?_, by scalar_tac, fun _ _ => rfl⟩
      have : p.val ≠ 0 := fun hv => h0 (by scalar_tac)
      omega

end PrefixIntRefines

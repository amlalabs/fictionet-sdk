import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat
import TcpTwoEnds.Sender
import StreamOver

/-! # Octets that were on the wire

A segment is on the record of its sender when TCP has it as sent, also when the layer below refused it. So a joint log says of each
place whether the segment there went out. -/

set_option autoImplicit false

namespace TcpProtoSpec.TwoEnds

open Machines.Streams (Side)

variable {M : Type} {out : Nat → Prop} {log before after : List (Side × Entry M)} {d : Side} {j : Nat}

/-- How many octets the segment has that the end `d` sent at the place `p`. -/
def octetsAt (log : List (Side × Entry M)) (d : Side) (p : Nat) : Nat :=
  match log[p]? with
  | some (e, .sent y _) => if e = d then y.seg.data.length else 0
  | _ => 0

open Classical in
/-- How many octets of `d` went out from the place `j` on, what was sent again counted again. -/
noncomputable def onWire (out : Nat → Prop) (log : List (Side × Entry M)) (d : Side) (j : Nat) : Nat :=
  ∑ p ∈ (Finset.range log.length).filter fun p => j ≤ p ∧ out p, octetsAt log d p

/-- When each number from `a` up to `b` has an octet that went out from the place `j` on, and no two have one, there are not more. -/
theorem le_onWire {a b : Nat} (Has : Nat → Nat → Nat → Prop)
    (all : ∀ k, a ≤ k → k < b → ∃ p i, j ≤ p ∧ out p ∧ i < octetsAt log d p ∧ Has k p i)
    (one : ∀ k k' p i, Has k p i → Has k' p i → k = k') : b ≤ a + onWire out log d j := by
  classical
  choose! p i late went inside has using all
  have fits := Finset.card_le_card_of_injOn (s := Finset.Ico a b)
    (t := ((Finset.range log.length).filter fun p => j ≤ p ∧ out p).sigma fun p => Finset.range (octetsAt log d p))
    (fun k => ⟨p k, i k⟩)
    (fun k at_ => by
      obtain ⟨low, high⟩ := Finset.mem_Ico.mp at_
      have short : p k < log.length := by
        by_contra far
        exact absurd (inside k low high) (by simp [octetsAt, List.getElem?_eq_none (Nat.le_of_not_lt far)])
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr short, late k low high, went k low high⟩,
        Finset.mem_range.mpr (inside k low high)⟩)
    fun k at_ k' at' same => by
      obtain ⟨low, high⟩ := Finset.mem_Ico.mp at_
      obtain ⟨low', high'⟩ := Finset.mem_Ico.mp at'
      obtain ⟨sameP, sameI⟩ : p k = p k' ∧ i k = i k' := by simpa using same
      exact one _ _ _ _ (has k low high) (sameP ▸ sameI ▸ has k' low' high')
  simp only [Nat.card_Ico, Finset.card_sigma, Finset.card_range] at fits
  unfold onWire
  convert Nat.sub_le_iff_le_add'.mp fits

end TcpProtoSpec.TwoEnds

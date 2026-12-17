import StackProofs.Top.Glue.PollBareIpArpTableCalls
import LinkLayer.Effect.Learn
import LinkLayer.Lemmas.ResCap.Helpers

/-! # The public neighbour call on bare IP

It writes a row as on Ethernet. The row is no open lookup, so the Link before and the Link after are twins. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerBareIp

set_option autoImplicit false

namespace StackGlue.Poll

theorem idle_after_learn {s out : ArrayLink} {address : U32} {mac : Std.Array U8 6#usize} {now : U64}
    {insert : Insert} {announced : Announced} {merged : Bool} (idle : RowsIdle s)
    (used : s.neighbours_used.val ≤ 8)
    (ran : Link.learn Mem s address mac now insert announced = ok (merged, out)) :
    RowsIdle out ∧ out.neighbours_used.val ≤ 8 := by
  have eight : s.neighbours.val.length = 8 := s.neighbours.property
  cases (learn_effect Mem s address mac now insert announced merged out).mp ran with
  | group | refused | full => exact ⟨idle, used⟩
  | merged _ _ _ _ asMut write _ remember =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, read, put⟩ := LinkLayerResCap.slice_index_mut_ok_bounds _ _ _ _ write
    rw [((remember_neighbour_effect Mem _ _ _).mp remember).frame]
    refine ⟨fun n member => ?_, used⟩
    have member : n ∈ (arrayMutBack s.neighbours _).val := member
    rw [put] at member
    rcases List.mem_or_eq_of_mem_set member with old | rfl
    · exact idle n old
    · have row := idle _ (List.mem_of_getElem? read)
      exact row
  | locked _ _ _ _ asMut write _ =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, read, put⟩ := LinkLayerResCap.slice_index_mut_ok_bounds _ _ _ _ write
    refine ⟨fun n member => ?_, used⟩
    have member : n ∈ (arrayMutBack s.neighbours _).val := member
    rw [put] at member
    rcases List.mem_or_eq_of_mem_set member with old | rfl
    · exact idle n old
    · have row := idle _ (List.mem_of_getElem? read)
      exact row
  | @added _ _ at1 used1 before _ _ _ _ _ _ _ _ _ kept _ _ next asMut write remember =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨inside, put⟩ := LinkLayerResCap.slice_update_ok_bounds _ _ _ _ write
    rw [((remember_neighbour_effect Mem _ _ _).mp remember).frame]
    constructor
    · intro n member
      have member : n ∈ (arrayMutBack s.neighbours _).val := member
      rw [put] at member
      rcases List.mem_or_eq_of_mem_set member with old | rfl
      · exact idle n old
      · refine ⟨by simp [learnedRow], rfl, ?_⟩
        cases kept with
        | none => rfl
        | own _ asRef read =>
          rw [mem_nb_ref, ok.injEq] at asRef
          subst asRef
          exact (idle _ (List.mem_of_getElem? (LinkLayerResCap.slice_index_ok_bounds _ _ _ read).2)).2.2
    · have sum := UScalar.add_equiv at1 1#usize
      rw [next] at sum
      have value : used1.val = at1.val + 1 := sum.2.1
      show (grownUsed s.neighbours_used used1).val ≤ 8
      unfold grownUsed
      split <;> omega

/-- The call keeps the invariant of bare IP with the rule's state as it was, and the two Links are twins. -/
theorem bareIpInv_learn {c : _root_.Link.Calls.Config} {s out : ArrayLink} {q : _root_.Link.Calls.State}
    {address : U32} {mac : Std.Array U8 6#usize} {now : U64} {insert : Insert} {announced : Announced}
    {merged : Bool} (inv : BareIpInv c s q) (used : s.neighbours_used.val ≤ 8)
    (ran : Link.learn Mem s address mac now insert announced = ok (merged, out)) :
    BareTwins s out ∧ BareIpInv c out q ∧ out.neighbours_used.val ≤ 8 := by
  obtain ⟨idle, room⟩ := idle_after_learn inv.nb_idle used ran
  have twins : BareTwins s out :=
    { bare := inv.medium
      same := ((learn_effect Mem _ _ _ _ _ _ _ _).mp ran).frame
      idleA := inv.nb_idle
      idleB := idle }
  exact ⟨twins, twins.inv inv, room⟩

#print axioms bareIpInv_learn

end StackGlue.Poll

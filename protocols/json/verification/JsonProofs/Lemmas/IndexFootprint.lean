module

public import JsonProofs.Lemmas.IndexedDepth

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- Follow the stored parent links through occupied child slots. Each link
strictly decreases the slot number. -/
inductive IndexAncestor {capacity : Usize} (index : parse.Index capacity) :
    Usize → Usize → Prop where
  | self : IndexAncestor index slot slot
  | parent (owned : OwnedChild index parent child) (rest : IndexAncestor index ancestor parent) :
      IndexAncestor index ancestor child

theorem IndexAncestor.le {capacity : Usize} {index : parse.Index capacity}
    (path : IndexAncestor index ancestor slot) : ancestor.val ≤ slot.val := by
  induction path with
  | self => rfl
  | parent owned _ ih => exact ih.trans owned.after_owner.le

theorem IndexAncestor.trans {capacity : Usize} {index : parse.Index capacity}
    (outer : IndexAncestor index ancestor root) (inner : IndexAncestor index root slot) :
    IndexAncestor index ancestor slot := by
  induction inner with
  | self => exact outer
  | parent owned _ ih => exact .parent owned (ih outer)

private theorem IndexAncestor.comparable {capacity : Usize} {index : parse.Index capacity}
    (left : IndexAncestor index a slot) (right : IndexAncestor index b slot) :
    IndexAncestor index a b ∨ IndexAncestor index b a := by
  induction left with
  | self => exact .inr right
  | parent owned rest ih =>
    cases right with
    | self => exact .inl (.parent owned rest)
    | parent other otherRest =>
      obtain ⟨lInfo⟩ := owned.info
      obtain ⟨rInfo⟩ := other.info
      have same := ok_injective (lInfo.read.symm.trans rInfo.read)
      have eqParent := lInfo.parent.symm.trans ((congrArg Node.parent same).trans rInfo.parent)
      exact ih (eqParent ▸ otherRest)

private theorem IndexAncestor.sibling_equal {capacity : Usize} {index : parse.Index capacity}
    {owner a b slot : Usize} (left : IndexAncestor index a slot) (right : IndexAncestor index b slot)
    (aOwned : OwnedChild index owner a) (bOwned : OwnedChild index owner b) :
    a = b := by
  have exclude {first second : Usize} (path : IndexAncestor index first second)
      (firstOwned : OwnedChild index owner first) (secondOwned : OwnedChild index owner second) :
      first = second := by
    cases path with
    | self => rfl
    | parent parentOwn rest =>
      obtain ⟨sInfo⟩ := secondOwned.info
      obtain ⟨pInfo⟩ := parentOwn.info
      have same := ok_injective (sInfo.read.symm.trans pInfo.read)
      have eqParent := pInfo.parent.symm.trans ((congrArg Node.parent same.symm).trans sInfo.parent)
      have before := rest.le
      rw [eqParent] at before
      have after := firstOwned.after_owner
      omega
  rcases left.comparable right with above | below
  · exact exclude above aOwned bOwned
  · exact (exclude below bOwned aOwned).symm

/-- A value tree uses occupied, distinct slots descending from its root. -/
structure SubtreeSlots {capacity : Usize} (index : parse.Index capacity) (root : Usize)
    (slots : List Usize) : Prop where
  distinct : slots.Nodup
  occupied : ∀ slot ∈ slots, slot.val < index.len.val
  descendants : ∀ slot ∈ slots, IndexAncestor index root slot

/-- A list of children uses occupied, distinct slots in its own branches. -/
structure ForestSlots {capacity : Usize} (index : parse.Index capacity)
    (children slots : List Usize) : Prop where
  distinct : slots.Nodup
  occupied : ∀ slot ∈ slots, slot.val < index.len.val
  branches : ∀ slot ∈ slots, ∃ child ∈ children, IndexAncestor index child slot

theorem ForestSlots.nil {capacity : Usize} (index : parse.Index capacity) :
    ForestSlots index [] [] :=
  ⟨by simp, by simp, by simp⟩

theorem ForestSlots.cons {capacity : Usize} {index : parse.Index capacity}
    {owner child : Usize} {children opened rest : List Usize}
    (distinct : (child :: children).Nodup)
    (owned : ∀ slot ∈ child :: children, OwnedChild index owner slot)
    (head : SubtreeSlots index child opened) (tail : ForestSlots index children rest) :
    ForestSlots index (child :: children) (opened ++ rest) := by
  refine ⟨List.nodup_append.mpr ⟨head.distinct, tail.distinct, ?_⟩, ?_, ?_⟩
  · intro slot first repeated later equal
    subst repeated
    obtain ⟨other, listed, path⟩ := tail.branches slot later
    have same := (head.descendants slot first).sibling_equal path
      (owned child (by simp)) (owned other (List.mem_cons_of_mem _ listed))
    exact (List.nodup_cons.mp distinct).1 (same.symm ▸ listed)
  · intro slot listed
    rcases List.mem_append.mp listed with first | later
    · exact head.occupied slot first
    · exact tail.occupied slot later
  · intro slot listed
    rcases List.mem_append.mp listed with first | later
    · exact ⟨child, by simp, head.descendants slot first⟩
    · obtain ⟨other, belongs, path⟩ := tail.branches slot later
      exact ⟨other, List.mem_cons_of_mem _ belongs, path⟩

theorem SubtreeSlots.leaf {capacity : Usize} {index : parse.Index capacity} {root : Usize}
    (occupied : root.val < index.len.val) : SubtreeSlots index root [root] := by
  refine ⟨by simp, ?_, ?_⟩
  · intro slot listed
    exact List.mem_singleton.mp listed ▸ occupied
  · intro slot listed
    exact List.mem_singleton.mp listed ▸ .self

theorem SubtreeSlots.tree {capacity : Usize} {index : parse.Index capacity} {root : Usize}
    (rootOccupied : root.val < index.len.val) (forest : ForestSlots index children slots)
    (relay : ∀ child ∈ children, OwnedChild index root child) :
    SubtreeSlots index root (root :: slots) := by
  have path {slot : Usize} (listed : slot ∈ slots) : IndexAncestor index root slot ∧ root.val < slot.val := by
    obtain ⟨child, found, below⟩ := forest.branches slot listed
    have owned := relay child found
    exact ⟨(IndexAncestor.parent owned .self).trans below, owned.after_owner.trans_le below.le⟩
  refine ⟨List.nodup_cons.mpr ⟨fun found => (Nat.lt_irrefl _ (path found).2), forest.distinct⟩, ?_, ?_⟩
  · intro slot listed
    rcases List.mem_cons.mp listed with rfl | inner
    · exact rootOccupied
    · exact forest.occupied slot inner
  · intro slot listed
    rcases List.mem_cons.mp listed with rfl | inner
    · exact .self
    · exact (path inner).1

theorem SubtreeSlots.length_le {capacity : Usize} {index : parse.Index capacity}
    (tree : SubtreeSlots index root slots) : slots.length ≤ index.len.val := by
  have valid : (slots.map UScalar.val).Nodup :=
    tree.distinct.map (fun _ _ eq => UScalar.eq_of_val_eq eq)
  have subset : slots.map UScalar.val ⊆ List.range index.len.val := by
    intro value member
    obtain ⟨slot, listed, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (tree.occupied slot listed)
  simpa using valid.length_le_of_subset subset

end JsonProtoSpec.Runtime

module

public import JoseIndexedAgreement

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_jose
open indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject

namespace JoseIndexedAgreement

private theorem SiblingChain.unique {capacity : Usize} {doc : indexed.IndexedObject capacity}
    {cursor lhs rhs} (left : SiblingChain doc cursor lhs) (right : SiblingChain doc cursor rhs) :
    lhs = rhs := by
  induction left generalizing rhs with
  | nil => cases right; rfl
  | @cons index node next tail head link rest ih =>
    cases right with
    | cons otherHead otherLink otherRest =>
      have sameNode := Option.some.inj (head.symm.trans otherHead)
      subst sameNode
      have sameNext := Result.ok_injective (link.symm.trans otherLink)
      subst sameNext
      rw [ih otherRest]

private theorem SiblingChain.suffix {capacity : Usize} {doc : indexed.IndexedObject capacity}
    {cursor children} (chain : SiblingChain doc cursor children) {index : Usize}
    (present : index.val ∈ children.map (fun entry => entry.1.val)) :
    ∃ suffix, SiblingChain doc (some index) suffix ∧ suffix.length ≤ children.length := by
  induction chain with
  | nil => simp at present
  | @cons first node next tail head link rest ih =>
    simp only [List.map_cons, List.mem_cons] at present
    rcases present with same | later
    · have equal : index = first := UScalar.eq_of_val_eq same
      subst index
      exact ⟨_, .cons head link rest, le_rfl⟩
    · obtain ⟨suffix, suffixChain, bound⟩ := ih later
      exact ⟨suffix, suffixChain, by simp; omega⟩

/-- A complete sibling walk has no repeated node index. A repeated index
would have both the original remaining walk and a strictly shorter one. -/
theorem SiblingChain.nodup_indices {capacity : Usize} {doc : indexed.IndexedObject capacity}
    {cursor children} (chain : SiblingChain doc cursor children) :
    (children.map (fun entry => entry.1.val)).Nodup := by
  induction chain with
  | nil => simp
  | @cons index node next tail head link rest ih =>
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro present
    obtain ⟨suffix, fromAgain, bound⟩ := rest.suffix present
    have same := (SiblingChain.cons head link rest).unique fromAgain
    rw [← same] at bound
    simp at bound

private theorem SiblingChain.indices_lt_count {capacity : Usize}
    {doc : indexed.IndexedObject capacity} {cursor children}
    (chain : SiblingChain doc cursor children) {index : Nat}
    (present : index ∈ children.map (fun entry => entry.1.val)) :
    index < doc.count.val := by
  induction chain with
  | nil => simp at present
  | @cons first node next tail head link rest ih =>
    simp only [List.map_cons, List.mem_cons] at present
    rcases present with same | later
    · subst index
      by_contra outside
      simp [nodeAt, outside] at head
    · exact ih later

/-- Every node reached by a complete sibling walk occupies a distinct slot. -/
theorem SiblingChain.length_le_count {capacity : Usize}
    {doc : indexed.IndexedObject capacity} {cursor children}
    (chain : SiblingChain doc cursor children) : children.length ≤ doc.count.val := by
  have subset : (children.map (fun entry => entry.1.val)).toFinset ⊆
      Finset.range doc.count.val := by
    intro index present
    exact Finset.mem_range.mpr (chain.indices_lt_count (List.mem_toFinset.mp present))
  simpa [List.toFinset_card_of_nodup chain.nodup_indices] using Finset.card_le_card subset

theorem SiblingChain.length_le_capacity {capacity : Usize}
    {doc : indexed.IndexedObject capacity} {cursor children}
    (chain : SiblingChain doc cursor children) (countFits : doc.count.val ≤ capacity.val) :
    children.length ≤ capacity.val :=
  chain.length_le_count.trans countFits

theorem translated_strings_loop_work {capacity : Usize} (doc : indexed.IndexedObject capacity)
    (countFits : doc.count.val ≤ capacity.val) {cursor children}
    (chain : SiblingChain doc cursor children) :
    strings_loop cursor doc = ok (children.all (isString ∘ Prod.snd)) ∧
      stringsChecks children ≤ doc.count.val + 1 := by
  obtain ⟨run, work⟩ := translated_strings_loop doc countFits chain
  exact ⟨run, work.trans (Nat.add_le_add_right chain.length_le_count 1)⟩

end JoseIndexedAgreement

module

public import JsonProofs.Lemmas.MemberInsertion

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem lookup_set {capacity : Usize} {nodes : Aeneas.Std.Array Node capacity}
    {slot : Usize} {node : Node} (read : Aeneas.Std.Array.index_usize nodes slot = ok node)
    (updated : Usize) (replacement : Node) :
    Aeneas.Std.Array.index_usize (Aeneas.Std.Array.set nodes updated replacement) slot =
      ok (if updated = slot then replacement else node) := by
  by_cases same : updated = slot
  · subst updated
    rw [ite_eq_left rfl]
    exact lookup_set_same read replacement
  · rw [ite_eq_right same]
    exact lookup_set_other read same replacement

private theorem linkedNodes_read {capacity : Usize} {nodes : Aeneas.Std.Array Node capacity}
    {slot : Usize} {node : Node} (read : Aeneas.Std.Array.index_usize nodes slot = ok node)
    (parent child successor : Usize) (container member : Node) (newCount : Usize) :
    Aeneas.Std.Array.index_usize (linkedNodes nodes parent child successor container member newCount)
        slot = ok (if slot = parent then
          { container with last := if successor = NO_NODE then child else container.last,
                           members := newCount }
        else if slot = child then { member with next := successor } else node) := by
  unfold linkedNodes
  dsimp only
  by_cases atParent : slot = parent
  · subst slot
    by_cases last : successor = NO_NODE
    · simp only [last, ↓reduceIte]
      exact lookup_set_same (lookup_set_same (lookup_set read child _) _) _
    · simp only [last, ↓reduceIte]
      exact lookup_set_same (lookup_set read child _) _
  · by_cases last : successor = NO_NODE
    · simp only [last, ↓reduceIte, ite_eq_right atParent]
      rw [lookup_set_other (lookup_set_other (lookup_set read child _) (Ne.symm atParent) _)
        (Ne.symm atParent) _]
      by_cases same : child = slot <;> simp [same, eq_comm (a := slot)]
    · simp only [last, ↓reduceIte, ite_eq_right atParent]
      rw [lookup_set_other (lookup_set read child _) (Ne.symm atParent) _]
      by_cases same : child = slot <;> simp [same, eq_comm (a := slot)]

/-- The splice writes the parent, new child and any predecessor. Its sibling
changes are exactly one incoming and one outgoing link for the new child. -/
theorem link_reads {capacity : Usize} {index next : parse.Index capacity}
    {parent child previous newCount : Usize} {container member predecessor : Node}
    (parentRead : Aeneas.Std.Array.index_usize index.nodes parent = ok container)
    (childRead : Aeneas.Std.Array.index_usize index.nodes child = ok member)
    (previousRead : previous ≠ NO_NODE →
      Aeneas.Std.Array.index_usize index.nodes previous = ok predecessor)
    (distinctChild : child ≠ parent)
    (distinctPrevious : previous ≠ NO_NODE → previous ≠ parent ∧ previous ≠ child)
    (increments : container.members + 1#usize = ok newCount)
    (linked : parse.Index.link index parent child previous = ok next) :
    let successor := if previous = NO_NODE then container.first else predecessor.next
    ∀ slot node, Aeneas.Std.Array.index_usize index.nodes slot = ok node →
      Aeneas.Std.Array.index_usize next.nodes slot = ok (if slot = parent then
        { container with first := if previous = NO_NODE then child else container.first,
                         last := if successor = NO_NODE then child else container.last,
                         members := newCount }
      else if slot = child then { member with next := successor }
      else if previous ≠ NO_NODE ∧ slot = previous then { predecessor with next := child }
      else node) := by
  have computed := link_refines index parent child previous newCount container member predecessor
    parentRead childRead previousRead distinctChild distinctPrevious increments
  intro successor slot node read
  by_cases atHead : previous = NO_NODE
  · subst previous
    simp only [↓reduceIte] at computed
    have result := ok_injective (linked.symm.trans computed)
    subst next
    dsimp only [successor]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    have updated := lookup_set read parent {container with first := child}
    rw [linkedNodes_read updated]
    by_cases same : slot = parent <;> simp [same, eq_comm (a := parent)]
  · simp only [atHead, ↓reduceIte] at computed
    have result := ok_injective (linked.symm.trans computed)
    subst next
    simp only [successor, atHead, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    have updated := lookup_set read previous {predecessor with next := child}
    rw [linkedNodes_read updated]
    by_cases same : previous = slot <;> simp [same, eq_comm (a := slot) (b := previous)]

/-- A change to the index that preserves the name and sibling pointer at
each chain entry leaves the decoded member list unchanged. -/
theorem MemberChain.transport {capacity : Usize} {input : Slice U8}
    {index next : parse.Index capacity} (chain : MemberChain input index first members)
    (frame : ∀ slot key, (slot, key) ∈ members → ∀ node,
      Aeneas.Std.Array.index_usize index.nodes slot = ok node →
      ∃ changed, Aeneas.Std.Array.index_usize next.nodes slot = ok changed ∧
        changed.name = node.name ∧ changed.next = node.next) :
    MemberChain input next first members := by
  induction chain with
  | empty => exact .empty
  | @child current node start key rest present read advance decoded tail ih =>
    obtain ⟨changed, found, sameName, sameTail⟩ := frame current key (by simp) node read
    exact .child present found (sameName ▸ advance) decoded
      (sameTail ▸ ih (fun slot key member => frame slot key (List.mem_cons_of_mem _ member)))

def firstMemberSlot (members : List (Usize × List Char)) : Usize :=
  (members.head?.map Prod.fst).getD NO_NODE

theorem MemberChain.first_eq {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    (chain : MemberChain input index first members) : first = firstMemberSlot members := by
  cases chain <;> rfl

/-- For a split member chain, the final node of a nonempty prefix points to
the head of the suffix, or to the sentinel when the suffix is empty. -/
theorem MemberChain.cut {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    (chain : MemberChain input index first (front ++ entry :: back)) :
    ∃ node, Aeneas.Std.Array.index_usize index.nodes entry.1 = ok node ∧
      node.next = firstMemberSlot back := by
  induction front generalizing first with
  | nil =>
    cases chain with
    | child _ read _ _ remaining => exact ⟨_, read, remaining.first_eq⟩
  | cons head _ ih =>
    cases chain with
    | child _ _ _ _ remaining => exact ih remaining

private theorem lastMemberSlot_present {members : List (Usize × List Char)} (nonempty : members ≠ []) :
    lastMemberSlot NO_NODE members ∈ members.map Prod.fst := by
  rw [lastMemberSlot, List.getLast?_eq_some_getLast nonempty]
  exact List.mem_map_of_mem (List.getLast_mem nonempty)

/-- Write the new child at the split in a finite decoded name chain. The
frame describes the only old sibling pointer allowed to change. -/
theorem MemberChain.splice {capacity : Usize} {input : Slice U8}
    {index next : parse.Index capacity} {front back : List (Usize × List Char)}
    {added start : Usize} {member : Node} {key : List Char}
    (chain : MemberChain input index first (front ++ back))
    (present : added ≠ NO_NODE)
    (found : Aeneas.Std.Array.index_usize next.nodes added = ok member)
    (advance : member.name.start + 1#usize = ok start)
    (decoded : NameScalars input start key)
    (successor : member.next = firstMemberSlot back)
    (frame : ∀ slot oldKey, (slot, oldKey) ∈ front ++ back → ∀ node,
      Aeneas.Std.Array.index_usize index.nodes slot = ok node →
      ∃ changed, Aeneas.Std.Array.index_usize next.nodes slot = ok changed ∧
        changed.name = node.name ∧ changed.next =
          if slot = lastMemberSlot NO_NODE front then added else node.next) :
    MemberChain input next (firstMemberSlot (front ++ (added, key) :: back))
      (front ++ (added, key) :: back) := by
  induction front generalizing first with
  | nil =>
    have remaining := chain.transport (next := next) (by
      intro slot oldKey inside node lookup
      obtain ⟨changed, read, unchanged, tail⟩ := frame slot oldKey inside node lookup
      obtain ⟨lk⟩ := chain.lookup inside
      have distinct := lk.present
      exact ⟨changed, read, unchanged, by simpa [lastMemberSlot, distinct] using tail⟩)
    have boundary := chain.first_eq
    rw [boundary] at remaining
    exact .child present found advance decoded (successor ▸ remaining)
  | cons head front ih =>
    obtain ⟨current, oldKey⟩ := head
    have unique := chain.distinct_slots
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at unique
    cases chain with
    | child currentPresent read oldAdvance oldName remaining =>
      obtain ⟨changed, changedRead, sameName, changedNext⟩ := frame first oldKey (by simp) _ read
      by_cases empty : front = []
      · subst front
        have suffix := remaining.transport (next := next) (by
          intro slot tailKey member node lookup
          have distinct : slot ≠ first := fun equal =>
            unique.1 (equal ▸ List.mem_map_of_mem member)
          obtain ⟨updated, found, unchanged, tail⟩ :=
            frame slot tailKey (List.mem_cons_of_mem _ member) node lookup
          exact ⟨updated, found, unchanged, by simpa [lastMemberSlot, distinct] using tail⟩)
        rw [remaining.first_eq] at suffix
        have appended := MemberChain.child present found advance decoded (successor ▸ suffix)
        have pointsToNew : changed.next = added := by simpa [lastMemberSlot] using changedNext
        exact .child currentPresent changedRead (sameName ▸ oldAdvance) oldName
          (pointsToNew ▸ appended)
      · have lastSame : lastMemberSlot NO_NODE ((first, oldKey) :: front) =
            lastMemberSlot NO_NODE front := by
          rw [lastMemberSlot_cons]
          simp [lastMemberSlot, List.getLast?_eq_some_getLast empty]
        rw [lastSame] at frame changedNext
        have distinct : first ≠ lastMemberSlot NO_NODE front := by
          intro same
          apply unique.1
          rw [same, List.map_append]
          exact List.mem_append_left _ (lastMemberSlot_present empty)
        rw [ite_eq_right distinct] at changedNext
        have extended := ih remaining (fun slot key inside node lookup =>
          frame slot key (List.mem_cons_of_mem _ inside) node lookup)
        have headSame : firstMemberSlot (front ++ (added, key) :: back) =
            firstMemberSlot (front ++ back) := by
          cases front with
          | nil => contradiction
          | cons _ _ => rfl
        have nextFirst : changed.next = firstMemberSlot (front ++ (added, key) :: back) :=
          (changedNext.trans remaining.first_eq).trans headSame.symm
        exact .child currentPresent changedRead (sameName ▸ oldAdvance) oldName (nextFirst ▸ extended)

end JsonProtoSpec.Runtime

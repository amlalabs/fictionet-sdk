module

public import JsonProofs.Lemmas.MemberSplice
import all JsonProofs.Lemmas.Interface

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

abbrev readNode {capacity : Usize} (index : parse.Index capacity) (slot : Usize) :=
  Aeneas.Std.Array.index_usize index.nodes slot

/-- An occupied child points back to a parent allocated before it. -/
def OwnedChild {capacity : Usize} (index : parse.Index capacity) (owner slot : Usize) : Prop :=
  owner.val < slot.val ∧ slot.val < index.len.val ∧
    ∃ node, readNode index slot = ok node ∧ node.parent = owner

theorem OwnedChild.after_owner {capacity : Usize} {index : parse.Index capacity} {owner slot : Usize}
    (owned : OwnedChild index owner slot) : owner.val < slot.val := owned.1

theorem OwnedChild.occupied {capacity : Usize} {index : parse.Index capacity} {owner slot : Usize}
    (owned : OwnedChild index owner slot) : slot.val < index.len.val := owned.2.1

theorem OwnedChild.has_node {capacity : Usize} {index : parse.Index capacity} {owner slot : Usize}
    (owned : OwnedChild index owner slot) : ∃ node, readNode index slot = ok node ∧ node.parent = owner :=
  owned.2.2

/-- Named decomposition of `OwnedChild` for positional-free callers. -/
structure OwnedChildInfo {capacity : Usize} (index : parse.Index capacity) (owner slot : Usize) where
  after_owner : owner.val < slot.val
  occupied : slot.val < index.len.val
  node : Node
  read : readNode index slot = ok node
  parent : node.parent = owner

theorem OwnedChild.info {capacity : Usize} {index : parse.Index capacity} {owner slot : Usize}
    (owned : OwnedChild index owner slot) : Nonempty (OwnedChildInfo index owner slot) := by
  obtain ⟨node, read, parent⟩ := owned.has_node
  exact ⟨{ after_owner := owned.after_owner, occupied := owned.occupied, node, read, parent }⟩

theorem OwnedChild.of_info {capacity : Usize} {index : parse.Index capacity} {owner slot : Usize}
    (info : OwnedChildInfo index owner slot) : OwnedChild index owner slot :=
  have hNode : ∃ node, readNode index slot = ok node ∧ node.parent = owner :=
    ⟨info.node, info.read, info.parent⟩
  ⟨info.after_owner, info.occupied, hNode⟩

/-- An object's metadata and sibling links describe a strictly ordered,
finite list of names stored in occupied children of that object. -/
structure ObjectMembers {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (owner : Usize) (container : Node) (members : List (Usize × List Char)) : Prop where
  chain : MemberChain input index container.first members
  last : container.last = lastMemberSlot NO_NODE members
  count : container.members.val = members.length
  ordered : (members.map Prod.snd).Pairwise NameBefore
  owned : ∀ entry ∈ members, OwnedChild index owner entry.1

theorem ObjectMembers.names_distinct {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    (object : ObjectMembers input index owner container members) : (members.map Prod.snd).Nodup :=
  ordered_names_distinct object.ordered

theorem ObjectMembers.empty {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (owner : Usize) (container : Node) (first : container.first = NO_NODE)
    (last : container.last = NO_NODE) (count : container.members.val = 0) :
    ObjectMembers input index owner container [] where
  chain := first ▸ .empty
  last := last
  count := count
  ordered := .nil
  owned := by simp

theorem slot_not_sentinel_of_lt {slot bound : Usize} (occupied : slot.val < bound.val) :
    slot ≠ NO_NODE := by
  intro equal
  have maximal : bound.val ≤ Usize.max := by scalar_tac
  have sentinel : NO_NODE.val = Usize.max := NO_NODE_val
  rw [equal, sentinel] at occupied
  omega

theorem node_room {capacity : Usize} {index : parse.Index capacity} {slot : Usize}
    (inside : slot.val < capacity.val) : ∃ node, readNode index slot = ok node := by
  have inArray : slot.val < index.nodes.val.length := by simpa using inside
  refine ⟨index.nodes.val[slot.val], ?_⟩
  simp only [readNode, Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq,
    List.getElem?_eq_getElem inArray]

/-- Decomposed effect of a successful `parse.Index.push` on reads. -/
structure PushReads {capacity : Usize} (index next : parse.Index capacity)
    (node : Node) (slot : Usize) : Prop where
  slot_eq : slot = index.len
  len_val : next.len.val = index.len.val + 1
  len_le : next.len.val ≤ capacity.val
  read_new : readNode next slot = ok node
  read_old : ∀ other original, other.val < index.len.val → readNode index other = ok original →
    readNode next other = ok original

/-- A successful reservation occupies the old end of the index. All reads
of slots that were already occupied return the same node. -/
theorem push_reads {capacity : Usize} {index next : parse.Index capacity} {node : Node} {slot : Usize}
    (pushed : parse.Index.push index node = ok (.Ok slot, next)) :
    PushReads index next node slot := by
  by_cases room : index.len.val < capacity.val
  · obtain ⟨pr⟩ := push_room index node room
    have both := ok_injective (pr.pushed.symm.trans pushed)
    have sameSlot := core.result.Result.Ok.inj (congrArg Prod.fst both)
    have sameIndex : pr.next = next := congrArg Prod.snd both
    subst slot next
    obtain ⟨unused, wasUnused⟩ := node_room (index := index) room
    exact {
      slot_eq := rfl
      len_val := pr.len_val
      len_le := pr.len_le
      read_new := by
        change Aeneas.Std.Array.index_usize pr.next.nodes index.len = _
        rw [pr.nodes_eq]
        exact lookup_set_same wasUnused node
      read_old := fun other original used read => by
        change Aeneas.Std.Array.index_usize pr.next.nodes other = _
        rw [pr.nodes_eq]
        exact lookup_set_other read (fun same => by rw [same] at used; omega) node
    }
  · rw [push_full index node (by omega)] at pushed
    cases congrArg Prod.fst (ok_injective pushed)

private theorem firstMemberSlot_is_sentinel {members : List (Usize × List Char)}
    (present : ∀ entry ∈ members, entry.1 ≠ NO_NODE) :
    firstMemberSlot members = NO_NODE ↔ members = [] := by
  cases members with
  | nil => simp [firstMemberSlot]
  | cons entry tail => simpa [firstMemberSlot] using present entry (by simp)

private theorem lastMemberSlot_insert (front back : List (Usize × List Char)) (slot : Usize)
    (key : List Char) :
    lastMemberSlot NO_NODE (front ++ (slot, key) :: back) =
      if back = [] then slot else lastMemberSlot NO_NODE (front ++ back) := by
  cases back with
  | nil => simp [lastMemberSlot]
  | cons first rest =>
    have last := List.getLast?_eq_some_getLast (List.cons_ne_nil first rest)
    simp [lastMemberSlot, last]

/-- The occupied owner slot leaves strictly fewer member nodes than the
number of occupied slots in the whole index. -/
theorem ObjectMembers.count_lt {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} {owner : Usize} {container : Node}
    {members : List (Usize × List Char)} (object : ObjectMembers input index owner container members)
    (occupied : owner.val < index.len.val) : members.length < index.len.val := by
  let slots := (members.map Prod.fst).map UScalar.val
  have distinct : slots.Nodup :=
    object.chain.distinct_slots.map (fun _ _ same => UScalar.eq_of_val_eq same)
  have included : slots ⊆ (List.range index.len.val).erase owner.val := by
    intro value contains
    obtain ⟨slot, listed, same⟩ := List.mem_map.mp contains
    obtain ⟨entry, member, slotEq⟩ := List.mem_map.mp listed
    obtain ⟨info⟩ := (object.owned entry member).info
    have afterOwner := info.after_owner
    have within := info.occupied
    subst slot value
    apply (List.mem_erase_of_ne (by omega)).mpr
    exact List.mem_range.mpr within
  have length := distinct.length_le_of_subset included
  have ownerIn := List.mem_range.mpr occupied
  have erased := List.length_erase_of_mem ownerIn
  simp only [slots, List.length_map] at length
  simp only [List.length_range] at erased
  omega

/-- Result of linking a new member into an object container. -/
structure AfterObjectLink {capacity : Usize} (input : Slice U8)
    (index next : parse.Index capacity) (owner added previous : Usize)
    (container member : Node) (key : List Char)
    (front back : List (Usize × List Char)) where
  updated : Node
  predecessor : Node
  read_owner : readNode next owner = ok updated
  members : ObjectMembers input next owner updated (front ++ (added, key) :: back)
  read_added : readNode next added = ok { member with next := firstMemberSlot back }
  same_kind : updated.kind = container.kind
  same_span : updated.span = container.span
  same_name : updated.name = container.name
  same_parent : updated.parent = container.parent
  same_next : updated.next = container.next
  pred_info : previous ≠ NO_NODE →
    readNode index previous = ok predecessor ∧ predecessor.parent = owner
  read_other : ∀ other original, other ≠ owner → other ≠ added →
    readNode index other = ok original →
    readNode next other = ok (if previous ≠ NO_NODE ∧ other = previous then
      { original with next := added } else original)

/-- Updated node fields for an older sibling after `parse.Index.link`. -/
private structure OlderMemberUpdate {capacity : Usize} (next : parse.Index capacity)
    (slot previous added : Usize) (node : Node) where
  changed : Node
  read : readNode next slot = ok changed
  same_name : changed.name = node.name
  same_parent : changed.parent = node.parent
  next_eq : changed.next = if slot = previous then added else node.next

/-- The selected predecessor and successor describe the same split as the
name search. A successful translated link preserves count, order and ownership. -/
theorem ObjectMembers.after_link {capacity : Usize} {input : Slice U8}
    {index next : parse.Index capacity} {owner added previous start : Usize}
    {container member : Node} {key : List Char} {front back : List (Usize × List Char)}
    (object : ObjectMembers input index owner container (front ++ back))
    (ownerRead : readNode index owner = ok container)
    (childRead : readNode index added = ok member)
    (childParent : member.parent = owner)
    (fresh : ∀ entry ∈ front ++ back, entry.1 ≠ added)
    (parentBefore : owner.val < added.val) (addedOccupied : added.val < index.len.val)
    (atSplit : previous = lastMemberSlot NO_NODE front)
    (advance : member.name.start + 1#usize = ok start) (decoded : NameScalars input start key)
    (low : ∀ entry ∈ front, NameBefore entry.2 key) (high : ∀ entry ∈ back, NameBefore key entry.2)
    (linked : parse.Index.link index owner added previous = ok next) :
    Nonempty (AfterObjectLink input index next owner added previous container member key front back) := by
  have beforeLength := object.count_lt (parentBefore.trans addedOccupied)
  have countFits : container.members.val + (1#usize).val ≤ Usize.max := by
    have bounded : index.len.val ≤ Usize.max := by scalar_tac
    have count := object.count
    change container.members.val + 1 ≤ Usize.max
    omega
  obtain ⟨count, increases, countVal⟩ := ok_value
    (Usize.add_spec (x := container.members) (y := 1#usize) countFits)
  have distinctChild : added ≠ owner := fun same => by rw [same] at parentBefore; omega
  have addedPresent := slot_not_sentinel_of_lt addedOccupied
  have existsPrevious : ∃ predecessor,
      (previous ≠ NO_NODE → readNode index previous = ok predecessor ∧ predecessor.parent = owner ∧
        previous ≠ owner ∧ previous ≠ added) ∧
      (if previous = NO_NODE then container.first else predecessor.next) = firstMemberSlot back ∧
      (previous = NO_NODE ↔ front = []) := by
    by_cases empty : front = []
    · subst front
      have head : previous = NO_NODE := atSplit
      exact ⟨Node.EMPTY, fun impossible => (impossible head).elim,
        by simpa [head] using object.chain.first_eq, by simp [head]⟩
    · let entry := front.getLast empty
      obtain ⟨earlier, split⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast empty)
      change front = earlier ++ [entry] at split
      have here : entry ∈ front ++ back := List.mem_append_left _ (List.getLast_mem empty)
      have chosen : previous = entry.1 := by
        simpa [lastMemberSlot, List.getLast?_eq_some_getLast empty, entry] using atSplit
      obtain ⟨lk⟩ := object.chain.lookup here
      have present : previous ≠ NO_NODE := chosen ▸ lk.present
      obtain ⟨oinfo⟩ := (object.owned entry here).info
      have afterOwner := oinfo.after_owner
      have chain : MemberChain input index container.first (earlier ++ entry :: back) := by
        simpa [split, List.append_assoc] using object.chain
      obtain ⟨boundary, read, ends⟩ := chain.cut
      have same := ok_injective (oinfo.read.symm.trans read)
      subst boundary
      exact ⟨oinfo.node, fun _ => ⟨chosen.symm ▸ oinfo.read, oinfo.parent,
        fun equal => by rw [← chosen, equal] at afterOwner; omega,
        fun equal => fresh entry here (chosen.symm.trans equal)⟩,
        by simpa [present] using ends, by simp [present, empty]⟩
  obtain ⟨predecessor, predInfo, successor, headIff⟩ := existsPrevious
  have reads := link_reads ownerRead childRead (fun present => (predInfo present).1)
    distinctChild (fun present => (predInfo present).2.2) increases linked
  dsimp only at reads
  let updated :=
    { container with
      first := if previous = NO_NODE then added else container.first
      last := if firstMemberSlot back = NO_NODE then added else container.last
      members := count }
  let inserted := { member with next := firstMemberSlot back }
  have parentRead : readNode next owner = ok updated := by
    simpa [updated, successor] using reads owner container ownerRead
  have newRead : readNode next added = ok inserted := by
    simpa [inserted, distinctChild, successor] using reads added member childRead
  have parentFirst : updated.first = firstMemberSlot (front ++ (added, key) :: back) := by
    cases front with
    | nil => simp [updated, headIff, firstMemberSlot]
    | cons first rest =>
      simpa [updated, headIff, firstMemberSlot] using object.chain.first_eq
  have older : ∀ slot oldKey, (slot, oldKey) ∈ front ++ back → ∀ node,
      readNode index slot = ok node → Nonempty (OlderMemberUpdate next slot previous added node) := by
    intro slot oldKey inside node found
    obtain ⟨oinfo⟩ := (object.owned (slot, oldKey) inside).info
    have afterOwner : owner.val < slot.val := oinfo.after_owner
    have otherOwner : slot ≠ owner := fun same => by rw [same] at afterOwner; omega
    have otherNew := fresh (slot, oldKey) inside
    have nonsentinel := slot_not_sentinel_of_lt oinfo.occupied
    have original := reads slot node found
    by_cases atPrevious : slot = previous
    · have present : previous ≠ NO_NODE := atPrevious ▸ nonsentinel
      have same := ok_injective (found.symm.trans (atPrevious.symm ▸ (predInfo present).1))
      subst predecessor
      refine ⟨{ changed := { node with next := added }
                read := ?_
                same_name := rfl
                same_parent := rfl
                next_eq := by simp [atPrevious] }⟩
      rw [ite_eq_right otherOwner, ite_eq_right otherNew,
        ite_eq_left (And.intro present atPrevious)] at original
      exact original
    · exact ⟨{ changed := node
               read := by simpa [otherOwner, otherNew, atPrevious] using original
               same_name := rfl
               same_parent := rfl
               next_eq := by simp [atPrevious] }⟩
  have chain := object.chain.splice addedPresent newRead advance decoded rfl (by
    intro slot oldKey inside node found
    obtain ⟨upd⟩ := older slot oldKey inside node found
    exact ⟨upd.changed, upd.read, upd.same_name, atSplit ▸ upd.next_eq⟩)
  have length := link_preserves_length linked
  refine ⟨{
    updated := updated
    predecessor := predecessor
    read_owner := parentRead
    members := {
      chain := parentFirst ▸ chain
      last := by
        have suffixPresent : ∀ entry ∈ back, entry.1 ≠ NO_NODE := fun entry inside => by
          obtain ⟨lk⟩ := object.chain.lookup (List.mem_append_right _ inside)
          exact lk.present
        simp [updated, firstMemberSlot_is_sentinel suffixPresent, lastMemberSlot_insert, object.last]
      count := by
        have oldCount := object.count
        change count.val = container.members.val + 1 at countVal
        change count.val = _
        simp only [List.length_append, List.length_cons] at oldCount ⊢
        omega
      ordered := ordered_member_insertion object.ordered low high
      owned := by
        intro entry inside
        rcases List.mem_append.mp inside with inFront | inTail
        · obtain ⟨oi⟩ := (object.owned entry (List.mem_append_left _ inFront)).info
          obtain ⟨upd⟩ := older entry.1 entry.2 (List.mem_append_left _ inFront) oi.node oi.read
          exact OwnedChild.of_info {
            after_owner := oi.after_owner
            occupied := length.symm ▸ oi.occupied
            node := upd.changed
            read := upd.read
            parent := upd.same_parent.trans oi.parent
          }
        · rcases List.mem_cons.mp inTail with rfl | inBack
          · exact OwnedChild.of_info {
              after_owner := parentBefore
              occupied := length.symm ▸ addedOccupied
              node := inserted
              read := newRead
              parent := childParent
            }
          · obtain ⟨oi⟩ := (object.owned entry (List.mem_append_right _ inBack)).info
            obtain ⟨upd⟩ := older entry.1 entry.2 (List.mem_append_right _ inBack) oi.node oi.read
            exact OwnedChild.of_info {
              after_owner := oi.after_owner
              occupied := length.symm ▸ oi.occupied
              node := upd.changed
              read := upd.read
              parent := upd.same_parent.trans oi.parent
            }
    }
    read_added := newRead
    same_kind := rfl
    same_span := rfl
    same_name := rfl
    same_parent := rfl
    same_next := rfl
    pred_info := fun present => ⟨(predInfo present).1, (predInfo present).2.1⟩
    read_other := fun other original notOwner notChild found => by
      have result := reads other original found
      rw [ite_eq_right notOwner, ite_eq_right notChild] at result
      by_cases changed : previous ≠ NO_NODE ∧ other = previous
      · have same : predecessor = original := ok_injective
          (((changed.2.symm ▸ found) : readNode index previous = ok original).symm.trans
            (predInfo changed.1).1) |>.symm
        rw [ite_eq_left changed, same] at result
        rw [ite_eq_left changed]
        exact result
      · rw [ite_eq_right changed] at result ⊢
        exact result
  }⟩

end JsonProtoSpec.Runtime

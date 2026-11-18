module

public import JsonProtoSpec.MemberInvariant

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- An array appends only after its occupied last child. The empty array
starts with both links unset and no children. -/
def ArrayTail {capacity : Usize} (index : parse.Index capacity) (owner : Usize) (container : Node) : Prop :=
  container.members.val < index.len.val ∧
  if container.last = NO_NODE then container.first = NO_NODE ∧ container.members.val = 0
  else OwnedChild index owner container.last ∧
    ∃ node, readNode index container.last = ok node ∧ node.next = NO_NODE

def ContainerMembers {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (membersMax : Nat) (slot : Usize) (node : Node) : Prop :=
  match node.kind with
  | .Object => ∃ members, ObjectMembers input index slot node members ∧ members.length ≤ membersMax
  | _ => ArrayTail index slot node

/-- The configured index bound and member invariants of every occupied
container, including those already closed. -/
def IndexMembers {capacity : Usize} (input : Slice U8) (index : parse.Index capacity) (membersMax : Nat) : Prop :=
  index.len.val ≤ capacity.val ∧ ∀ slot node, slot.val < index.len.val →
    readNode index slot = ok node → (node.parent = NO_NODE ∨ node.parent.val < slot.val) ∧
      ContainerMembers input index membersMax slot node

structure SameContainer (before after : Node) : Prop where
  kind : after.kind = before.kind
  first : after.first = before.first
  last : after.last = before.last
  count : after.members = before.members

theorem SameContainer.refl (node : Node) : SameContainer node node := ⟨rfl, rfl, rfl, rfl⟩

/-- One container may gain a member. Existing slots retain their names
and owners. A changed sibling pointer must belong to the edited container. -/
structure MemberFrame {capacity : Usize} (index next : parse.Index capacity) (edited : Usize) : Prop where
  length : index.len.val ≤ next.len.val
  read : ∀ slot node, slot.val < index.len.val → readNode index slot = ok node →
    ∃ changed, readNode next slot = ok changed ∧ changed.name = node.name ∧
      changed.parent = node.parent ∧ (node.parent ≠ edited → changed.next = node.next) ∧
      (slot ≠ edited → SameContainer node changed)

theorem MemberFrame.trans {capacity : Usize} {first middle last : parse.Index capacity}
    {edited : Usize} (left : MemberFrame first middle edited) (right : MemberFrame middle last edited) :
    MemberFrame first last edited := by
  refine ⟨left.length.trans right.length, ?_⟩
  intro slot node occupied read
  obtain ⟨mid, midRead, midName, midParent, midNext, midMeta⟩ := left.read slot node occupied read
  obtain ⟨last, lastRead, lastName, lastParent, lastNext, lastMeta⟩ :=
    right.read slot mid (occupied.trans_le left.length) midRead
  refine ⟨last, lastRead, lastName.trans midName, lastParent.trans midParent, ?_, ?_⟩
  · intro different
    exact (lastNext (midParent.symm ▸ different)).trans (midNext different)
  · intro different
    obtain ⟨kind, first, last, count⟩ := midMeta different
    obtain ⟨kind', first', last', count'⟩ := lastMeta different
    exact ⟨kind'.trans kind, first'.trans first, last'.trans last, count'.trans count⟩

/-- The cursor's open container ancestry, with one occupied slot per level. -/
inductive ParentPath {capacity : Usize} (index : parse.Index capacity) : Usize → Nat → Prop where
  | completed : ParentPath index NO_NODE 0
  | opened (occupied : slot.val < index.len.val) (read : readNode index slot = ok node)
      (ancestor : ParentPath index node.parent depth) : ParentPath index slot (depth + 1)

theorem ParentPath.transport {capacity : Usize} {index next : parse.Index capacity} {edited : Usize}
    (path : ParentPath index slot depth) (frame : MemberFrame index next edited) :
    ParentPath next slot depth := by
  induction path with
  | completed => exact .completed
  | opened occupied read _ ih =>
    obtain ⟨changed, read, _, sameParent, _, _⟩ := frame.read _ _ occupied read
    exact .opened (occupied.trans_le frame.length) read (sameParent ▸ ih)

theorem ParentPath.occupied {capacity : Usize} {index : parse.Index capacity} {slot : Usize}
    (path : ParentPath index slot depth) (openContainer : slot ≠ NO_NODE) : slot.val < index.len.val := by
  cases path with
  | completed => exact (openContainer rfl).elim
  | opened occupied _ _ => exact occupied

theorem ParentPath.exit {capacity : Usize} {index : parse.Index capacity} {slot : Usize} {node : Node}
    (path : ParentPath index slot depth) (openContainer : slot ≠ NO_NODE)
    (read : readNode index slot = ok node) : 0 < depth ∧ ParentPath index node.parent (depth - 1) := by
  cases path with
  | completed => exact (openContainer rfl).elim
  | opened _ found ancestor =>
    have same := ok_injective (found.symm.trans read)
    subst node
    exact ⟨by omega, by simpa using ancestor⟩

theorem OwnedChild.transport {capacity : Usize} {index next : parse.Index capacity}
    {owner slot edited : Usize} (owned : OwnedChild index owner slot) (frame : MemberFrame index next edited) :
    OwnedChild next owner slot := by
  obtain ⟨afterOwner, occupied, node, found, parent⟩ := owned
  obtain ⟨changed, read, _, sameParent, _, _⟩ := frame.read slot node occupied found
  exact ⟨afterOwner, occupied.trans_le frame.length, changed, read, sameParent.trans parent⟩

private theorem object_transport {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {owner edited : Usize} {node updated : Node} {members : List (Usize × List Char)}
    (object : ObjectMembers input index owner node members) (frame : MemberFrame index next edited)
    (different : owner ≠ edited) (metadata : SameContainer node updated) :
    ObjectMembers input next owner updated members := by
  have chain := object.chain.transport (next := next) (by
    intro slot key present child childRead
    obtain ⟨_, occupied, found, foundRead, ownerEq⟩ := object.owned (slot, key) present
    have same := ok_injective (foundRead.symm.trans childRead)
    subst found
    obtain ⟨changed, read, sameName, _, sameTail, _⟩ := frame.read slot child occupied childRead
    exact ⟨changed, read, sameName, sameTail (ownerEq.symm ▸ different)⟩)
  exact ⟨metadata.first ▸ chain, metadata.last.trans object.last,
    metadata.count ▸ object.count, object.ordered,
    fun entry inside => (object.owned entry inside).transport frame⟩

private theorem array_transport {capacity : Usize} {index next : parse.Index capacity}
    {owner edited : Usize} {node updated : Node}
    (array : ArrayTail index owner node) (frame : MemberFrame index next edited)
    (different : owner ≠ edited) (metadata : SameContainer node updated) :
    ArrayTail next owner updated := by
  obtain ⟨count, array⟩ := array
  refine ⟨metadata.count ▸ count.trans_le frame.length, ?_⟩
  rw [metadata.last]
  by_cases empty : node.last = NO_NODE
  · rw [ite_eq_left empty] at array ⊢
    exact ⟨metadata.first.trans array.1, metadata.count ▸ array.2⟩
  · rw [ite_eq_right empty] at array ⊢
    obtain ⟨owned, found, read, sentinel⟩ := array
    have transported := owned.transport frame
    obtain ⟨_, occupied, child, childRead, ownerEq⟩ := owned
    have same := ok_injective (childRead.symm.trans read)
    subst child
    obtain ⟨changed, foundRead, _, _, sameTail, _⟩ := frame.read node.last found occupied read
    exact ⟨transported, changed, foundRead, (sameTail (ownerEq.symm ▸ different)).trans sentinel⟩

theorem IndexMembers.after_frame {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {edited : Usize} (before : IndexMembers input index membersMax) (frame : MemberFrame index next edited)
    (bounded : next.len.val ≤ capacity.val)
    (supplied : ∀ slot node, slot.val < next.len.val → readNode next slot = ok node →
      (slot = edited ∨ index.len.val ≤ slot.val) →
        (node.parent = NO_NODE ∨ node.parent.val < slot.val) ∧ ContainerMembers input next membersMax slot node) :
    IndexMembers input next membersMax := by
  refine ⟨bounded, ?_⟩
  intro slot node occupied read
  by_cases changed : slot = edited ∨ index.len.val ≤ slot.val
  · exact supplied slot node occupied read changed
  · have earlier : slot.val < index.len.val := by omega
    have different : slot ≠ edited := fun same => changed (.inl same)
    obtain ⟨prior, found⟩ := node_room (index := index) (earlier.trans_le before.1)
    obtain ⟨updated, updatedRead, _, sameParent, _, metadata⟩ := frame.read slot prior earlier found
    have same := ok_injective (updatedRead.symm.trans read)
    subst updated
    have facts := metadata different
    have ⟨priorParent, priorMembers⟩ := before.2 slot prior earlier found
    refine ⟨sameParent ▸ priorParent, ?_⟩
    unfold ContainerMembers at priorMembers ⊢
    rw [facts.kind]
    cases kind : prior.kind <;> simp only [kind] at priorMembers ⊢
    case Object =>
      obtain ⟨members, object, within⟩ := priorMembers
      exact ⟨members, object_transport object frame different facts, within⟩
    all_goals exact array_transport priorMembers frame different facts

theorem empty_container_members {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {slot : Usize} {node : Node} (occupied : slot.val < index.len.val)
    (first : node.first = NO_NODE) (last : node.last = NO_NODE) (count : node.members.val = 0) :
    ContainerMembers input index membersMax slot node := by
  unfold ContainerMembers
  cases node.kind <;> simp only
  case Object => exact ⟨[], ObjectMembers.empty input index slot node first last count, Nat.zero_le _⟩
  all_goals
    have nonempty : 0 < index.len.val := by omega
    exact ⟨by simpa [count] using nonempty, by simp [last, first, count]⟩

theorem IndexMembers.after_push {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {slot : Usize} {node : Node} (before : IndexMembers input index membersMax)
    (pushed : parse.Index.push index node = ok (.Ok slot, next))
    (first : node.first = NO_NODE) (last : node.last = NO_NODE) (count : node.members.val = 0)
    (parent : node.parent = NO_NODE ∨ node.parent.val < index.len.val) :
    IndexMembers input next membersMax := by
  obtain ⟨slotEq, more, bound, newRead, previousReads⟩ := push_reads pushed
  have frame : MemberFrame index next NO_NODE := ⟨by omega, fun old original occupied read =>
    ⟨original, previousReads old original occupied read, rfl, rfl, fun _ => rfl, fun _ => .refl _⟩⟩
  apply before.after_frame frame bound
  intro current found occupied read changed
  have currentEq : current = slot := by
    rcases changed with sentinel | fresh
    · exact ((slot_not_sentinel_of_lt occupied) sentinel).elim
    · apply UScalar.eq_of_val_eq
      rw [slotEq]
      omega
  subst current
  have same := ok_injective (newRead.symm.trans read)
  subst found
  exact ⟨slotEq ▸ parent, empty_container_members occupied first last count⟩

theorem IndexMembers.empty (input : Slice U8) (capacity : Usize) (membersMax : Nat) :
    IndexMembers input ⟨Aeneas.Std.Array.repeat capacity Node.EMPTY, 0#usize⟩ membersMax := by
  refine ⟨by simp, ?_⟩
  intro slot node occupied
  have outside : slot.val < 0 := occupied
  omega

theorem IndexMembers.after_link {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {owner added previous : Usize} {container updated member predecessor : Node}
    (before : IndexMembers input index membersMax) (ownerOccupied : owner.val < index.len.val)
    (length : next.len = index.len)
    (ownerRead : readNode index owner = ok container) (parentRead : readNode next owner = ok updated)
    (sameName : updated.name = container.name) (sameParent : updated.parent = container.parent)
    (sameTail : updated.next = container.next)
    (containerMembers : ContainerMembers input next membersMax owner updated)
    (childRead : readNode index added = ok member) (childParent : member.parent = owner)
    (inserted : ∃ successor, readNode next added = ok {member with next := successor})
    (predInfo : previous ≠ NO_NODE → readNode index previous = ok predecessor ∧ predecessor.parent = owner)
    (others : ∀ other original, other ≠ owner → other ≠ added → readNode index other = ok original →
      readNode next other = ok (if previous ≠ NO_NODE ∧ other = previous then
        {original with next := added} else original)) :
    IndexMembers input next membersMax ∧ MemberFrame index next owner := by
  have frame : MemberFrame index next owner := by
    refine ⟨by simp [length], ?_⟩
    intro slot node _ read
    by_cases atOwner : slot = owner
    · subst slot
      have same := ok_injective (read.symm.trans ownerRead)
      subst node
      exact ⟨updated, parentRead, sameName, sameParent, fun _ => sameTail, fun bad => (bad rfl).elim⟩
    by_cases atAdded : slot = added
    · subst slot
      have same := ok_injective (read.symm.trans childRead)
      subst node
      obtain ⟨successor, child⟩ := inserted
      exact ⟨_, child, rfl, rfl, fun different => (different childParent).elim, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    have stays := others slot node atOwner atAdded read
    by_cases atPrevious : previous ≠ NO_NODE ∧ slot = previous
    · rw [ite_eq_left atPrevious] at stays
      have same := ok_injective (read.symm.trans (atPrevious.2 ▸ (predInfo atPrevious.1).1))
      subst node
      exact ⟨_, stays, rfl, rfl, fun different => (different (predInfo atPrevious.1).2).elim,
        fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    · rw [ite_eq_right atPrevious] at stays
      exact ⟨node, stays, rfl, rfl, fun _ => rfl, fun _ => .refl _⟩
  refine ⟨before.after_frame frame (length.symm ▸ before.1) ?_, frame⟩
  intro slot node occupied read changed
  rcases changed with same | outside
  · subst slot
    have now := ok_injective (read.symm.trans parentRead)
    subst node
    exact ⟨sameParent ▸ (before.2 owner container ownerOccupied ownerRead).1, containerMembers⟩
  · simp only [length] at occupied
    omega

end JsonProtoSpec.Runtime

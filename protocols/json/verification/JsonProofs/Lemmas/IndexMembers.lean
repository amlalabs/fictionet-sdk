module

public import JsonProofs.Lemmas.SiblingChain

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- A nonobject row uses an occupied sibling chain in allocation order.
Array elements are appended in source order and scalar rows start empty. -/
structure ArrayChildren {capacity : Usize} (index : parse.Index capacity)
    (owner : Usize) (container : Node) where
  count_lt : container.members.val < index.len.val
  slots : List Usize
  chain : SiblingChain index container.first slots
  last : container.last = lastSiblingSlot slots
  count : container.members.val = slots.length
  ordered : slots.Pairwise (fun left right => left.val < right.val)
  owned : ∀ slot ∈ slots, OwnedChild index owner slot

theorem ArrayChildren.terminal {capacity : Usize} {index : parse.Index capacity} {owner : Usize}
    {node : Node} (array : ArrayChildren index owner node) :
    if node.last = NO_NODE then node.first = NO_NODE ∧ node.members.val = 0
    else OwnedChild index owner node.last ∧ ∃ child, readNode index node.last = ok child ∧ child.next = NO_NODE := by
  by_cases empty : array.slots = []
  · have sentinel : node.last = NO_NODE := by simpa [empty, lastSiblingSlot] using array.last
    rw [ite_eq_left sentinel]
    exact ⟨by simpa [empty, firstSiblingSlot] using array.chain.first_eq, by simpa [empty] using array.count⟩
  · have inChain : lastSiblingSlot array.slots ∈ array.slots := by
      rw [lastSiblingSlot, List.getLast?_eq_some_getLast empty]
      exact List.getLast_mem empty
    have atLast := array.owned _ inChain
    have present := slot_not_sentinel_of_lt atLast.occupied
    rw [array.last, ite_eq_right present]
    exact ⟨atLast, array.chain.last_read empty⟩

def ContainerMembers {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (membersMax : Nat) (slot : Usize) (node : Node) : Prop :=
  match node.kind with
  | .Object => ∃ members, ObjectMembers input index slot node members ∧ members.length ≤ membersMax
  | _ => Nonempty (ArrayChildren index slot node)

/-- The configured index bound and member invariants of every occupied
container, including those already closed. -/
def IndexMembers {capacity : Usize} (input : Slice U8) (index : parse.Index capacity) (membersMax : Nat) : Prop :=
  index.len.val ≤ capacity.val ∧ ∀ slot node, slot.val < index.len.val →
    readNode index slot = ok node → (node.parent = NO_NODE ∨ node.parent.val < slot.val) ∧
      (node.parent = NO_NODE → node.next = NO_NODE) ∧ ContainerMembers input index membersMax slot node

structure SameContainer (before after : Node) : Prop where
  kind : after.kind = before.kind
  first : after.first = before.first
  last : after.last = before.last
  count : after.members = before.members

theorem SameContainer.refl (node : Node) : SameContainer node node := ⟨rfl, rfl, rfl, rfl⟩

/-- Structural updates preserve the position and kind of a value. Only a
container's ending position can move, when its closing delimiter is read. -/
structure SameOpening (before after : Node) : Prop where
  kind : after.kind = before.kind
  start : after.span.start = before.span.start
  ending : before.kind ≠ .Object → before.kind ≠ .Array → after.span.end = before.span.end
  first : before.kind ≠ .Object → before.kind ≠ .Array → after.first = before.first

theorem SameOpening.refl (node : Node) : SameOpening node node := ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem SameOpening.trans {first middle last : Node}
    (left : SameOpening first middle) (right : SameOpening middle last) : SameOpening first last := by
  refine ⟨right.kind.trans left.kind, right.start.trans left.start, ?_, ?_⟩
  · intro notObject notArray
    exact (right.ending (left.kind.symm ▸ notObject) (left.kind.symm ▸ notArray)).trans
      (left.ending notObject notArray)
  · intro notObject notArray
    exact (right.first (left.kind.symm ▸ notObject) (left.kind.symm ▸ notArray)).trans
      (left.first notObject notArray)

/-- Properties preserved on an existing slot across a `MemberFrame` update. -/
structure FrameNodeRead {capacity : Usize} (next : parse.Index capacity)
    (edited slot : Usize) (node : Node) where
  changed : Node
  read : readNode next slot = ok changed
  same_name : changed.name = node.name
  same_parent : changed.parent = node.parent
  same_next : node.parent ≠ edited ∨ node.parent = NO_NODE → changed.next = node.next
  same_container : slot ≠ edited → SameContainer node changed
  same_opening : SameOpening node changed

/-- One container may gain a member. Existing slots retain their names
and owners. A changed sibling pointer must belong to the edited container. -/
structure MemberFrame {capacity : Usize} (index next : parse.Index capacity) (edited : Usize) : Prop where
  length : index.len.val ≤ next.len.val
  read : ∀ slot node, slot.val < index.len.val → readNode index slot = ok node →
    Nonempty (FrameNodeRead next edited slot node)

theorem MemberFrame.trans {capacity : Usize} {first middle last : parse.Index capacity}
    {edited : Usize} (left : MemberFrame first middle edited) (right : MemberFrame middle last edited) :
    MemberFrame first last edited := by
  refine ⟨left.length.trans right.length, ?_⟩
  intro slot node occupied read
  obtain ⟨m⟩ := left.read slot node occupied read
  obtain ⟨l⟩ := right.read slot m.changed (occupied.trans_le left.length) m.read
  exact ⟨{
    changed := l.changed
    read := l.read
    same_name := l.same_name.trans m.same_name
    same_parent := l.same_parent.trans m.same_parent
    same_next := fun different =>
      (l.same_next (m.same_parent.symm ▸ different)).trans (m.same_next different)
    same_container := fun different =>
      let mc := m.same_container different
      let lc := l.same_container different
      ⟨lc.kind.trans mc.kind, lc.first.trans mc.first, lc.last.trans mc.last, lc.count.trans mc.count⟩
    same_opening := m.same_opening.trans l.same_opening
  }⟩

/-- The cursor's open container ancestry, with one occupied slot per level. -/
inductive ParentPath {capacity : Usize} (index : parse.Index capacity) : Usize → Nat → Prop where
  | completed : ParentPath index NO_NODE 0
  | opened (occupied : slot.val < index.len.val) (read : readNode index slot = ok node)
      (container : node.kind = .Object ∨ node.kind = .Array)
      (ancestor : ParentPath index node.parent depth) : ParentPath index slot (depth + 1)

theorem ParentPath.transport {capacity : Usize} {index next : parse.Index capacity} {edited : Usize}
    (path : ParentPath index slot depth) (frame : MemberFrame index next edited) :
    ParentPath next slot depth := by
  induction path with
  | completed => exact .completed
  | opened occupied read container _ ih =>
    obtain ⟨fr⟩ := frame.read _ _ occupied read
    exact .opened (occupied.trans_le frame.length) fr.read
      (fr.same_opening.kind ▸ container) (fr.same_parent ▸ ih)

theorem ParentPath.occupied {capacity : Usize} {index : parse.Index capacity} {slot : Usize}
    (path : ParentPath index slot depth) (openContainer : slot ≠ NO_NODE) : slot.val < index.len.val := by
  cases path with
  | completed => exact (openContainer rfl).elim
  | opened occupied _ _ _ => exact occupied

theorem ParentPath.is_container {capacity : Usize} {index : parse.Index capacity} {slot : Usize} {node : Node}
    (path : ParentPath index slot depth) (openContainer : slot ≠ NO_NODE)
    (read : readNode index slot = ok node) : node.kind = .Object ∨ node.kind = .Array := by
  cases path with
  | completed => exact (openContainer rfl).elim
  | opened _ found container _ => exact ok_injective (found.symm.trans read) ▸ container

theorem ParentPath.exit {capacity : Usize} {index : parse.Index capacity} {slot : Usize} {node : Node}
    (path : ParentPath index slot depth) (openContainer : slot ≠ NO_NODE)
    (read : readNode index slot = ok node) : 0 < depth ∧ ParentPath index node.parent (depth - 1) := by
  cases path with
  | completed => exact (openContainer rfl).elim
  | opened _ found _ ancestor =>
    have same := ok_injective (found.symm.trans read)
    subst node
    exact ⟨by omega, by simpa using ancestor⟩

theorem OwnedChild.transport {capacity : Usize} {index next : parse.Index capacity}
    {owner slot edited : Usize} (owned : OwnedChild index owner slot) (frame : MemberFrame index next edited) :
    OwnedChild next owner slot := by
  obtain ⟨oi⟩ := owned.info
  obtain ⟨fr⟩ := frame.read slot oi.node oi.occupied oi.read
  exact OwnedChild.of_info {
    after_owner := oi.after_owner
    occupied := oi.occupied.trans_le frame.length
    node := fr.changed
    read := fr.read
    parent := fr.same_parent.trans oi.parent
  }

private theorem object_transport {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {owner edited : Usize} {node updated : Node} {members : List (Usize × List Char)}
    (object : ObjectMembers input index owner node members) (frame : MemberFrame index next edited)
    (different : owner ≠ edited) (metadata : SameContainer node updated) :
    ObjectMembers input next owner updated members := by
  have chain := object.chain.transport (next := next) (by
    intro slot key present child childRead
    obtain ⟨oi⟩ := (object.owned (slot, key) present).info
    have same := ok_injective (oi.read.symm.trans childRead)
    obtain ⟨fr⟩ := frame.read slot child oi.occupied childRead
    exact ⟨fr.changed, fr.read, fr.same_name,
      fr.same_next (.inl ((same ▸ oi.parent).symm ▸ different))⟩)
  exact {
    chain := metadata.first ▸ chain
    last := metadata.last.trans object.last
    count := metadata.count ▸ object.count
    ordered := object.ordered
    owned := fun entry inside => (object.owned entry inside).transport frame
  }

private def array_transport {capacity : Usize} {index next : parse.Index capacity}
    {owner edited : Usize} {node updated : Node}
    (array : ArrayChildren index owner node) (frame : MemberFrame index next edited)
    (different : owner ≠ edited) (metadata : SameContainer node updated) :
    ArrayChildren next owner updated :=
  { count_lt := metadata.count ▸ array.count_lt.trans_le frame.length
    slots := array.slots
    chain := by
      rw [metadata.first]
      apply array.chain.transport
      intro slot present child childRead
      obtain ⟨oi⟩ := (array.owned slot present).info
      have same := ok_injective (oi.read.symm.trans childRead)
      obtain ⟨fr⟩ := frame.read slot child oi.occupied childRead
      exact ⟨fr.changed, fr.read, fr.same_next (.inl ((same ▸ oi.parent).symm ▸ different))⟩
    last := metadata.last.trans array.last
    count := metadata.count ▸ array.count
    ordered := array.ordered
    owned := fun slot present => (array.owned slot present).transport frame }

theorem IndexMembers.after_frame {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {edited : Usize} (before : IndexMembers input index membersMax) (frame : MemberFrame index next edited)
    (bounded : next.len.val ≤ capacity.val)
    (supplied : ∀ slot node, slot.val < next.len.val → readNode next slot = ok node →
      (slot = edited ∨ index.len.val ≤ slot.val) →
        (node.parent = NO_NODE ∨ node.parent.val < slot.val) ∧ (node.parent = NO_NODE → node.next = NO_NODE) ∧
          ContainerMembers input next membersMax slot node) :
    IndexMembers input next membersMax := by
  refine ⟨bounded, ?_⟩
  intro slot node occupied read
  by_cases changed : slot = edited ∨ index.len.val ≤ slot.val
  · exact supplied slot node occupied read changed
  · have earlier : slot.val < index.len.val := by omega
    have different : slot ≠ edited := fun same => changed (.inl same)
    obtain ⟨prior, found⟩ := node_room (index := index) (earlier.trans_le before.1)
    obtain ⟨fr⟩ := frame.read slot prior earlier found
    have same := ok_injective (fr.read.symm.trans read)
    subst same
    have facts := fr.same_container different
    have ⟨priorParent, priorRoot, priorMembers⟩ := before.2 slot prior earlier found
    refine ⟨fr.same_parent ▸ priorParent, ?_, ?_⟩
    · intro root
      have parent := fr.same_parent.symm.trans root
      exact (fr.same_next (.inr parent)).trans (priorRoot parent)
    · unfold ContainerMembers at priorMembers ⊢
      rw [facts.kind]
      cases kind : prior.kind <;> simp only [kind] at priorMembers ⊢
      case Object =>
        obtain ⟨members, object, within⟩ := priorMembers
        exact ⟨members, object_transport object frame different facts, within⟩
      all_goals
        obtain ⟨priorMembers⟩ := priorMembers
        exact ⟨array_transport priorMembers frame different facts⟩

theorem empty_container_members {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {slot : Usize} {node : Node} (occupied : slot.val < index.len.val)
    (first : node.first = NO_NODE) (last : node.last = NO_NODE) (count : node.members.val = 0) :
    ContainerMembers input index membersMax slot node := by
  unfold ContainerMembers
  cases node.kind <;> simp only
  case Object => exact ⟨[], ObjectMembers.empty input index slot node first last count, Nat.zero_le _⟩
  all_goals
    have nonempty : 0 < index.len.val := by omega
    exact ⟨{
      count_lt := by simpa [count] using nonempty
      slots := []
      chain := first ▸ .empty
      last := last
      count := count
      ordered := .nil
      owned := by simp
    }⟩

theorem IndexMembers.after_push {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {slot : Usize} {node : Node} (before : IndexMembers input index membersMax)
    (pushed : parse.Index.push index node = ok (.Ok slot, next))
    (first : node.first = NO_NODE) (last : node.last = NO_NODE) (count : node.members.val = 0)
    (sibling : node.next = NO_NODE)
    (parent : node.parent = NO_NODE ∨ node.parent.val < index.len.val) :
    IndexMembers input next membersMax := by
  have pr := push_reads pushed
  have frame : MemberFrame index next NO_NODE :=
    { length := by have := pr.len_val; omega
      read := fun old original occupied read =>
        ⟨{ changed := original
           read := pr.read_old old original occupied read
           same_name := rfl
           same_parent := rfl
           same_next := fun _ => rfl
           same_container := fun _ => .refl _
           same_opening := .refl _ }⟩ }
  apply before.after_frame frame pr.len_le
  intro current found occupied read changed
  have currentEq : current = slot := by
    rcases changed with sentinel | fresh
    · exact ((slot_not_sentinel_of_lt occupied) sentinel).elim
    · apply UScalar.eq_of_val_eq
      rw [pr.slot_eq]
      have := pr.len_val
      omega
  subst current
  have same := ok_injective (pr.read_new.symm.trans read)
  subst found
  exact ⟨pr.slot_eq ▸ parent, fun _ => sibling, empty_container_members occupied first last count⟩

theorem IndexMembers.empty (input : Slice U8) (capacity : Usize) (membersMax : Nat) :
    IndexMembers input (emptyIndex capacity) membersMax := by
  refine ⟨by simp [emptyIndex], ?_⟩
  intro slot node occupied
  simp [emptyIndex] at occupied

theorem IndexMembers.after_link {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {owner added previous : Usize} {container updated member predecessor : Node}
    (before : IndexMembers input index membersMax) (ownerOccupied : owner.val < index.len.val)
    (length : next.len = index.len)
    (ownerRead : readNode index owner = ok container) (parentRead : readNode next owner = ok updated)
    (sameName : updated.name = container.name) (sameParent : updated.parent = container.parent)
    (sameTail : updated.next = container.next) (opening : SameOpening container updated)
    (containerMembers : ContainerMembers input next membersMax owner updated)
    (childRead : readNode index added = ok member) (childParent : member.parent = owner)
    (inserted : ∃ successor, readNode next added = ok {member with next := successor})
    (predInfo : previous ≠ NO_NODE → readNode index previous = ok predecessor ∧ predecessor.parent = owner)
    (others : ∀ other original, other ≠ owner → other ≠ added → readNode index other = ok original →
      readNode next other = ok (if previous ≠ NO_NODE ∧ other = previous then
        {original with next := added} else original)) :
    IndexMembers input next membersMax ∧ MemberFrame index next owner := by
  have ownerPresent := slot_not_sentinel_of_lt ownerOccupied
  have childOwner : ∀ {row : Node}, row.parent = owner →
      ¬(row.parent ≠ owner ∨ row.parent = NO_NODE) := by
    intro row parent
    rw [parent]
    exact fun impossible => impossible.elim (fun same => same rfl) ownerPresent
  have frame : MemberFrame index next owner := by
    refine ⟨by simp [length], ?_⟩
    intro slot node _ read
    by_cases atOwner : slot = owner
    · subst slot
      have same := ok_injective (read.symm.trans ownerRead)
      subst node
      exact ⟨{
        changed := updated
        read := parentRead
        same_name := sameName
        same_parent := sameParent
        same_next := fun _ => sameTail
        same_container := fun bad => (bad rfl).elim
        same_opening := opening
      }⟩
    by_cases atAdded : slot = added
    · subst slot
      have same := ok_injective (read.symm.trans childRead)
      subst node
      obtain ⟨successor, child⟩ := inserted
      exact ⟨{
        changed := { member with next := successor }
        read := child
        same_name := rfl
        same_parent := rfl
        same_next := fun different => (childOwner childParent different).elim
        same_container := fun _ => ⟨rfl, rfl, rfl, rfl⟩
        same_opening := ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      }⟩
    have stays := others slot node atOwner atAdded read
    by_cases atPrevious : previous ≠ NO_NODE ∧ slot = previous
    · rw [ite_eq_left atPrevious] at stays
      have same := ok_injective (read.symm.trans (atPrevious.2 ▸ (predInfo atPrevious.1).1))
      subst node
      exact ⟨{
        changed := { predecessor with next := added }
        read := stays
        same_name := rfl
        same_parent := rfl
        same_next := fun different => (childOwner (predInfo atPrevious.1).2 different).elim
        same_container := fun _ => ⟨rfl, rfl, rfl, rfl⟩
        same_opening := ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      }⟩
    · rw [ite_eq_right atPrevious] at stays
      exact ⟨{
        changed := node
        read := stays
        same_name := rfl
        same_parent := rfl
        same_next := fun _ => rfl
        same_container := fun _ => .refl _
        same_opening := .refl _
      }⟩
  refine ⟨before.after_frame frame (length.symm ▸ before.1) ?_, frame⟩
  intro slot node occupied read changed
  rcases changed with same | outside
  · subst slot
    have now := ok_injective (read.symm.trans parentRead)
    subst node
    obtain ⟨parent, root, _⟩ := before.2 owner container ownerOccupied ownerRead
    exact ⟨sameParent ▸ parent, fun sentinel => sameTail.trans (root (sameParent.symm.trans sentinel)),
      containerMembers⟩
  · simp only [length] at occupied
    omega

/-- A returned index has finite child chains and each child belongs to the
slot being traversed. Child slots were allocated strictly after their parent. -/
theorem IndexMembers.children {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    (known : IndexMembers input index membersMax) {owner : Usize} {node : Node}
    (occupied : owner.val < index.len.val) (read : readNode index owner = ok node) :
    ∃ children, SiblingChain index node.first children ∧ ∀ child ∈ children, OwnedChild index owner child := by
  have controls := (known.2 owner node occupied read).2.2
  unfold ContainerMembers at controls
  cases kind : node.kind <;> simp only [kind] at controls
  case Object =>
    obtain ⟨members, object, _⟩ := controls
    refine ⟨members.map Prod.fst, object.chain.sibling_chain, ?_⟩
    intro child inside
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp inside
    exact object.owned entry member
  all_goals
    obtain ⟨controls⟩ := controls
    exact ⟨controls.slots, controls.chain, controls.owned⟩

theorem IndexMembers.root_links {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    (known : IndexMembers input index membersMax) (present : 0 < index.len.val)
    {root : Node} (read : readNode index 0#usize = ok root) : root.parent = NO_NODE ∧ root.next = NO_NODE := by
  obtain ⟨parent, sibling, _⟩ := known.2 0#usize root present read
  rcases parent with sentinel | impossible
  · exact ⟨sentinel, sibling sentinel⟩
  · have zero : root.parent.val < 0 := impossible
    omega

end JsonProtoSpec.Runtime

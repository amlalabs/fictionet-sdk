module

public import JsonProofs.Lemmas.ParserOrigins
public import JsonProofs.Lemmas.ParserProgress

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

theorem nonobject_members {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {owner : Usize} {node : Node} (different : node.kind ≠ .Object) :
    ContainerMembers input index membersMax owner node ↔ Nonempty (ArrayChildren index owner node) := by
  cases kind : node.kind <;> simp [ContainerMembers, kind] at different ⊢

theorem nonobject_predecessor_eval {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (node : Node) (nameSpan : Span) (mode : Spelling) (different : node.kind ≠ .Object) :
    parse.child_predecessor input index node nameSpan mode = ok (.Ok node.last) :=
  child_predecessor_non_object input index node nameSpan mode different

/-- The exact change to the parsed parent's child chain. Array children
append in wire order. Object children splice by decoded name, with canonical
input admitting only the end position. -/
inductive ChildInsertion {capacity : Usize} (input : Slice U8) (index next : parse.Index capacity)
    (mode : Spelling) (owner slot : Usize) (nameSpan : Span) : Prop where
  | array (oldRead : readNode index owner = ok old) (newRead : readNode next owner = ok updated)
      (kind : old.kind = .Array) (newKind : updated.kind = .Array) (before : SiblingChain index old.first children)
      (after : SiblingChain next updated.first (children ++ [slot])) :
      ChildInsertion input index next mode owner slot nameSpan
  | object (oldRead : readNode index owner = ok old) (newRead : readNode next owner = ok updated)
      (kind : old.kind = .Object) (newKind : updated.kind = .Object)
      (before : MemberChain input index old.first (front ++ back))
      (after : MemberChain input next updated.first (front ++ (slot, key) :: back))
      (advance : nameSpan.start + 1#usize = ok first) (decoded : NameScalars input first key)
      (canonical : mode = .Canonical → back = []) :
      ChildInsertion input index next mode owner slot nameSpan

private theorem link_nonobject {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {owner added : Usize} {container member : Node}
    (before : IndexMembers input index membersMax) (ownerOccupied : owner.val < index.len.val)
    (ownerRead : readNode index owner = ok container) (childRead : readNode index added = ok member)
    (childParent : member.parent = owner) (parentBefore : owner.val < added.val)
    (addedOccupied : added.val < index.len.val) (count : container.members.val < added.val)
    (oldTail : container.last ≠ NO_NODE → container.last.val < added.val)
    (different : container.kind ≠ .Object) (array : container.kind = .Array)
    (linked : parse.Index.link index owner added container.last = ok next) :
    IndexMembers input next membersMax ∧ MemberFrame index next owner ∧
      ChildInsertion input index next mode owner added nameSpan := by
  have length := link_preserves_length linked
  obtain ⟨children⟩ := (nonobject_members different).mp (before.2 owner container ownerOccupied ownerRead).2.2
  have tail := children.terminal
  have capacityBound : index.len.val ≤ Usize.max := by scalar_tac
  obtain ⟨newCount, increments, advanced⟩ := ok_value
    (Usize.add_spec (x := container.members) (y := 1#usize) (by change container.members.val + 1 ≤ Usize.max; omega))
  have parentVsChild : added ≠ owner := fun equal => by rw [equal] at parentBefore; omega
  have predecessor : ∃ prior,
      (container.last ≠ NO_NODE → readNode index container.last = ok prior ∧ prior.parent = owner ∧
        container.last ≠ owner ∧ container.last ≠ added) ∧
      (if container.last = NO_NODE then container.first else prior.next) = NO_NODE := by
    by_cases empty : container.last = NO_NODE
    · rw [ite_eq_left empty] at tail
      exact ⟨Node.EMPTY, fun impossible => (impossible empty).elim, by rw [ite_eq_left empty]; exact tail.1⟩
    · rw [ite_eq_right empty] at tail
      obtain ⟨ownedLast, prior, priorRead, lastLink⟩ := tail
      obtain ⟨oi⟩ := ownedLast.info
      have afterParent := oi.after_owner
      have same := ok_injective (oi.read.symm.trans priorRead)
      have notNew : container.last ≠ added := by
        intro equal
        have old := oldTail empty
        rw [equal] at old
        omega
      exact ⟨prior, fun _ => ⟨priorRead, same ▸ oi.parent, fun eq => by rw [eq] at afterParent; omega,
        notNew⟩, by rw [ite_eq_right empty]; exact lastLink⟩
  obtain ⟨prior, priorRead, successor⟩ := predecessor
  have reads := link_reads ownerRead childRead (fun present => (priorRead present).1)
    parentVsChild (fun present => (priorRead present).2.2) increments linked
  dsimp only at reads
  let updated :=
    { container with
      first := if container.last = NO_NODE then added else container.first
      last := added
      members := newCount }
  have updatedRead : readNode next owner = ok updated := by
    simpa [updated, successor] using reads owner container ownerRead
  have inserted : readNode next added = ok {member with next := NO_NODE} := by
    simpa [parentVsChild, successor] using reads added member childRead
  have otherReads : ∀ other original, other ≠ owner → other ≠ added → readNode index other = ok original →
      readNode next other = ok (if container.last ≠ NO_NODE ∧ other = container.last then
        {original with next := added} else original) := by
    intro other original notOwner notChild found
    have result := reads other original found
    rw [ite_eq_right notOwner, ite_eq_right notChild] at result
    by_cases updatedSibling : container.last ≠ NO_NODE ∧ other = container.last
    · have same : prior = original := ok_injective (((updatedSibling.2.symm ▸ found) :
        readNode index container.last = ok original).symm.trans (priorRead updatedSibling.1).1) |>.symm
      rw [ite_eq_left updatedSibling, same] at result
      rwa [ite_eq_left updatedSibling]
    · rw [ite_eq_right updatedSibling] at result ⊢
      exact result
  have updatedMembers : ContainerMembers input next membersMax owner updated ∧
      ChildInsertion input index next mode owner added nameSpan := by
    have slots := children.slots
    have addedPresent := slot_not_sentinel_of_lt addedOccupied
    have fits : newCount.val < next.len.val := by
      change newCount.val = container.members.val + 1 at advanced
      rw [length]
      omega
    have older : ∀ slot ∈ children.slots, slot.val < added.val := by
      intro slot memberOf
      have nonempty := List.ne_nil_of_mem memberOf
      let last := children.slots.getLast nonempty
      obtain ⟨withoutLast, split⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast nonempty)
      change children.slots = withoutLast ++ [last] at split
      have isLast : container.last = last := by
        simpa [lastSiblingSlot, List.getLast?_eq_some_getLast nonempty, last] using children.last
      have present := slot_not_sentinel_of_lt (children.owned last (List.getLast_mem nonempty)).occupied
      have lastBefore := oldTail (isLast ▸ present)
      rw [isLast] at lastBefore
      have ordered := children.ordered
      rw [split] at memberOf ordered
      rcases List.mem_append.mp memberOf with first | atLast
      · exact ((List.pairwise_append.mp ordered).2.2 slot first last (by simp)).trans lastBefore
      · have same : slot = last := by simpa using atLast
        exact same ▸ lastBefore
    have oldNodes : ∀ slot ∈ children.slots, ∀ original, readNode index slot = ok original →
        ∃ changed, readNode next slot = ok changed ∧ changed.parent = original.parent ∧
          changed.next = if slot = lastSiblingSlot children.slots then added else original.next := by
      intro slot contained original found
      obtain ⟨oi⟩ := (children.owned slot contained).info
      have after := oi.after_owner
      have notOwner : slot ≠ owner := fun equal => by rw [equal] at after; omega
      have notAdded : slot ≠ added := fun equal => by
        have earlier := older slot contained
        rw [equal] at earlier
        omega
      have stays := otherReads slot original notOwner notAdded found
      by_cases atLast : slot = lastSiblingSlot children.slots
      · have isLast := atLast.trans children.last.symm
        have nonsentinel : container.last ≠ NO_NODE := isLast ▸ slot_not_sentinel_of_lt oi.occupied
        rw [ite_eq_left (And.intro nonsentinel isLast)] at stays
        exact ⟨_, stays, rfl, by simp [atLast]⟩
      · have untouched : ¬(container.last ≠ NO_NODE ∧ slot = container.last) :=
          fun selected => atLast (selected.2.trans children.last)
        rw [ite_eq_right untouched] at stays
        exact ⟨original, stays, rfl, by simp [atLast]⟩
    have nextChain := children.chain.append addedPresent inserted rfl children.ordered (by
      intro slot contained original found
      obtain ⟨changed, read, _, tail⟩ := oldNodes slot contained original found
      exact ⟨changed, read, tail⟩)
    have first : updated.first = firstSiblingSlot (children.slots ++ [added]) := by
      by_cases empty : children.slots = []
      · simp [updated, children.last, empty, lastSiblingSlot, firstSiblingSlot]
      · have lastListed : lastSiblingSlot children.slots ∈ children.slots := by
          rw [lastSiblingSlot, List.getLast?_eq_some_getLast empty]
          exact List.getLast_mem empty
        have present : container.last ≠ NO_NODE :=
          children.last ▸ slot_not_sentinel_of_lt (children.owned _ lastListed).occupied
        have sameFirst : firstSiblingSlot (children.slots ++ [added]) = firstSiblingSlot children.slots := by
          cases h : children.slots with
          | nil => exact (empty h).elim
          | cons _ _ => rfl
        rw [sameFirst]
        change (if container.last = NO_NODE then added else container.first) = firstSiblingSlot children.slots
        rw [ite_eq_right present]
        exact children.chain.first_eq
    refine ⟨(nonobject_members (node := updated) different).mpr
      ⟨{ count_lt := fits
         slots := children.slots ++ [added]
         chain := first ▸ nextChain
         last := by simp [updated, lastSiblingSlot]
         count := by
           change newCount.val = container.members.val + 1 at advanced
           simp [updated, advanced, children.count]
         ordered := by
           apply List.pairwise_append.mpr
           refine ⟨children.ordered, by simp, ?_⟩
           intro slot contained last addedEq
           have same : last = added := by simpa using addedEq
           subst last
           exact older slot contained
         owned := by
           intro slot inside
           rcases List.mem_append.mp inside with old | new
           · obtain ⟨oi⟩ := (children.owned slot old).info
             obtain ⟨changed, found, same, _⟩ := oldNodes slot old oi.node oi.read
             exact OwnedChild.of_info {
               after_owner := oi.after_owner
               occupied := length.symm ▸ oi.occupied
               node := changed
               read := found
               parent := same.trans oi.parent
             }
           · have same : slot = added := by simpa using new
             subst slot
             exact OwnedChild.of_info {
               after_owner := parentBefore
               occupied := length.symm ▸ addedOccupied
               node := _
               read := inserted
               parent := childParent
             } }⟩,
      .array ownerRead updatedRead array array children.chain (first ▸ nextChain)⟩
  obtain ⟨members, insertion⟩ := updatedMembers
  obtain ⟨after, frame⟩ := before.after_link ownerOccupied length ownerRead updatedRead rfl rfl rfl
    ⟨rfl, rfl, fun _ _ => rfl, fun _ notArray => (notArray array).elim⟩ members
    childRead childParent ⟨NO_NODE, inserted⟩ (fun present => ⟨(priorRead present).1, (priorRead present).2.1⟩) otherReads
  exact ⟨after, frame, insertion⟩

/-- Initial link fields of a freshly parsed node from `parse.value`. -/
structure EmptyMemberLinks (node : Node) : Prop where
  first : node.first = NO_NODE
  last : node.last = NO_NODE
  count : node.members.val = 0
  next : node.next = NO_NODE
  parent : node.parent = NO_NODE

theorem value_empty_member_links {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {node : Node}
    (read : parse.value input start depth limits mode = ok (.Ok node)) :
    EmptyMemberLinks node := by
  have fields := (value_progress read).1
  exact {
    first := by rw [fields]; exact Node_EMPTY_first
    last := by rw [fields]; exact Node_EMPTY_last
    count := by rw [fields]; simp [Node_EMPTY_members]
    next := by rw [fields]; exact Node_EMPTY_next
    parent := by rw [fields]; exact Node_EMPTY_parent
  }

def CursorValid {capacity : Usize} (index : parse.Index capacity) (depthMax : Usize)
    (cursor : parse.Cursor) : Prop :=
  ParentPath index cursor.parent cursor.depth.val ∧ cursor.depth.val ≤ depthMax.val

theorem enter_valid {capacity : Usize} {index : parse.Index capacity} {slot depth depthMax : Usize}
    {node : Node} {cursor : parse.Cursor} (entered : parse.enter slot node depth = ok cursor)
    (occupied : slot.val < index.len.val) (path : ParentPath index node.parent depth.val)
    (stored : ∃ row, readNode index slot = ok row ∧ row.parent = node.parent ∧ row.kind = node.kind)
    (within : depth.val ≤ depthMax.val)
    (room : node.kind = .Object ∨ node.kind = .Array → depth.val < depthMax.val) :
    CursorValid index depthMax cursor := by
  rw [enter_eq_enter_parts] at entered
  cases enter_parts_ok_of_eval entered with
  | scalar _ _ cursorEq =>
    rw [cursorEq]
    exact ⟨path, within⟩
  | container isContainer nextDepth _ depthVal cursorEq =>
    rw [cursorEq]
    obtain ⟨row, found, parent, sameKind⟩ := stored
    have fits : depth.val < depthMax.val := room isContainer
    have container : row.kind = .Object ∨ row.kind = .Array := sameKind.symm ▸ isContainer
    exact ⟨depthVal.symm ▸ ParentPath.opened occupied found container (parent ▸ path), by
      change nextDepth.val ≤ depthMax.val
      omega⟩

/-- Full structural and origin refinement produced by a successful `parse.Index.child`. -/
structure ChildRefines {capacity : Usize} (input : Slice U8)
    (index next : parse.Index capacity) (cursor following : parse.Cursor)
    (position : Usize) (limits : fictionet_proto_json.Limits) (mode : Spelling) where
  members : IndexMembers input next limits.object_members_max.val
  cursor_valid : CursorValid next limits.depth_max following
  origins : IndexOrigins input index limits mode → IndexOrigins input next limits mode
  frame : MemberFrame index next cursor.parent
  parent : Node
  start : Usize
  memberName : Span
  parsed : Node
  slot : Usize
  row : Node
  parent_read : readNode index cursor.parent = ok parent
  prefix_read : parse.child_prefix input parent position limits mode = ok (.Ok (start, memberName))
  value_read : parse.value input start cursor.depth limits mode = ok (.Ok parsed)
  entered : parse.enter slot { parsed with «name» := memberName, parent := cursor.parent } cursor.depth =
    ok following
  slot_occupied : slot.val < next.len.val
  row_read : readNode next slot = ok row
  row_parent : row.parent = cursor.parent
  same_opening : SameOpening parsed row
  insertion : ChildInsertion input index next mode cursor.parent slot memberName
  slot_eq : slot = index.len
  row_first : row.first = NO_NODE

/-- A successful child insertion preserves the old rows' ancestry and records
the inserted row together with the source reads that produced it. -/
theorem child_refines {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {cursor following : parse.Cursor} {position : Usize} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (before : IndexMembers input index limits.object_members_max.val) (inside : cursor.parent.val < index.len.val)
    (cursorValid : CursorValid index limits.depth_max cursor)
    (added : parse.Index.child index input cursor position limits mode = ok (.Ok following, next)) :
    Nonempty (ChildRefines input index next cursor following position limits mode) := by
  obtain ⟨st⟩ := child_stages added
  have emptyLinks := value_empty_member_links st.parsed
  have pr := push_reads st.pushed
  have parentBefore : cursor.parent.val < st.slot.val := by simpa [pr.slot_eq] using inside
  have length := link_preserves_length st.linked
  have occupied : st.slot.val < st.staged.len.val := by rw [pr.slot_eq]; have := pr.len_val; omega
  have insideIntermediate : cursor.parent.val < st.staged.len.val := by have := pr.len_val; omega
  have loaded := pr.read_old cursor.parent st.parent inside st.parent_read
  have staged := before.after_push st.pushed emptyLinks.first emptyLinks.last emptyLinks.count
    emptyLinks.next (.inr inside)
  have result : IndexMembers input next limits.object_members_max.val ∧
      MemberFrame st.staged next cursor.parent ∧
      ChildInsertion input index next mode cursor.parent st.slot st.nameSpan := by
    by_cases isObject : st.parent.kind = .Object
    · have spec := (staged.2 cursor.parent st.parent insideIntermediate loaded).2.2
      simp only [ContainerMembers, isObject] at spec
      obtain ⟨members, object, space⟩ := spec
      have old := (before.2 cursor.parent st.parent inside st.parent_read).2.2
      simp only [ContainerMembers, isObject] at old
      obtain ⟨oldMembers, oldObject, _⟩ := old
      have oldChain := oldObject.chain.after_push (fun entry inside => (oldObject.owned entry inside).occupied) st.pushed
      have sameMembers := oldChain.unique object.chain
      subst oldMembers
      have absent : ∀ entry ∈ members, entry.1 ≠ st.slot := by
        intro entry listed equal
        have earlier := (oldObject.owned entry listed).occupied
        rw [equal, pr.slot_eq] at earlier
        exact (Nat.lt_irrefl _ earlier)
      obtain ⟨nameStart, nameRead, notFull⟩ := child_prefix_name isObject st.prefix_read
      obtain ⟨spelling, ⟨body⟩, _⟩ := (string_progress nameRead).2.2
      obtain ⟨nb⟩ := body.name_budget
      have advance : st.nameSpan.start + 1#usize = ok nb.first := nameStart.symm ▸ nb.advance
      obtain ⟨sp⟩ := child_predecessor_split isObject object.chain object.last object.ordered
        advance nb.names st.predecessor
      have objectSplit : ObjectMembers input st.staged cursor.parent st.parent (sp.front ++ sp.back) :=
        sp.split ▸ object
      obtain ⟨al⟩ := objectSplit.after_link loaded pr.read_new rfl (sp.split ▸ absent) parentBefore
        occupied sp.chosen advance nb.names sp.low sp.high st.linked
      have updatedMembers : ContainerMembers input next limits.object_members_max.val cursor.parent al.updated := by
        simp only [ContainerMembers, al.same_kind, isObject]
        refine ⟨_, al.members, ?_⟩
        have count := object.count
        have splitLen : members.length = sp.front.length + sp.back.length :=
          (congrArg List.length sp.split).trans (List.length_append ..)
        have different : st.parent.members.val ≠ limits.object_members_max.val :=
          fun same => notFull (UScalar.eq_of_val_eq same)
        simp only [List.length_append, List.length_cons] at count space ⊢
        omega
      have opening : SameOpening st.parent al.updated :=
        ⟨al.same_kind, congrArg Span.start al.same_span, fun _ _ => congrArg Span.end al.same_span,
          fun notObject _ => (notObject isObject).elim⟩
      obtain ⟨after, frame⟩ := staged.after_link insideIntermediate length loaded al.read_owner
        al.same_name al.same_parent al.same_next opening updatedMembers pr.read_new rfl
        ⟨_, al.read_added⟩ al.pred_info al.read_other
      exact ⟨after, frame, .object st.parent_read al.read_owner isObject (al.same_kind.trans isObject)
        (sp.split ▸ oldObject.chain) al.members.chain advance nb.names sp.canonical_append⟩
    · obtain ⟨old⟩ := (nonobject_members isObject).mp (before.2 cursor.parent st.parent inside st.parent_read).2.2
      have count : st.parent.members.val < st.slot.val := pr.slot_eq.symm ▸ old.count_lt
      have last : st.parent.last ≠ NO_NODE → st.parent.last.val < st.slot.val := by
        intro present
        have tail := old.terminal
        rw [ite_eq_right present] at tail
        exact pr.slot_eq.symm ▸ tail.1.occupied
      have same := core.result.Result.Ok.inj (ok_injective
        (st.predecessor.symm.trans (nonobject_predecessor_eval input st.staged st.parent st.nameSpan mode isObject)))
      have array := (cursorValid.1.is_container (slot_not_sentinel_of_lt inside) st.parent_read).resolve_left isObject
      obtain ⟨after, frame, insertion⟩ :=
        link_nonobject (nameSpan := st.nameSpan) (mode := mode) staged insideIntermediate loaded pr.read_new
          rfl parentBefore occupied count last isObject array (same ▸ st.linked)
      cases insertion with
      | array parentRead updated _ newKind oldChain newChain =>
        have sameNode := ok_injective (loaded.symm.trans parentRead)
        cases sameNode
        have lifted := old.chain.transport (next := st.staged) (by
          intro child listed original found
          exact ⟨original, pr.read_old child original (old.owned child listed).occupied found, rfl⟩)
        have sameSlots := lifted.unique oldChain
        exact ⟨after, frame, .array st.parent_read updated array newKind old.chain (sameSlots.symm ▸ newChain)⟩
      | object parentRead _ objectKind _ _ _ _ _ _ =>
        have sameNode := ok_injective (loaded.symm.trans parentRead)
        exact (isObject (sameNode.symm ▸ objectKind)).elim
  obtain ⟨after, frame, insertion⟩ := result
  have pushFrame : MemberFrame index st.staged cursor.parent :=
    { length := by have := pr.len_val; omega
      read := fun current original used found =>
        ⟨{ changed := original
           read := pr.read_old current original used found
           same_name := rfl
           same_parent := rfl
           same_next := fun _ => rfl
           same_container := fun _ => .refl _
           same_opening := .refl _ }⟩ }
  have changes := pushFrame.trans frame
  obtain ⟨fr⟩ := frame.read st.slot _ occupied pr.read_new
  have different : st.slot ≠ cursor.parent := fun same => by
    rw [same] at parentBefore
    exact (Nat.lt_irrefl _ parentBefore)
  refine ⟨{
    members := after
    cursor_valid := enter_valid st.entered (length.symm ▸ occupied) (cursorValid.1.transport changes)
      ⟨fr.changed, fr.read, fr.same_parent, fr.same_opening.kind⟩ cursorValid.2
      (fun container => value_depth_room st.parsed cursorValid.2 container)
    origins := ?_
    frame := changes
    parent := st.parent
    start := st.start
    memberName := st.nameSpan
    parsed := st.node
    slot := st.slot
    row := fr.changed
    parent_read := st.parent_read
    prefix_read := st.prefix_read
    value_read := st.parsed
    entered := st.entered
    slot_occupied := length.symm ▸ occupied
    row_read := fr.read
    row_parent := fr.same_parent
    same_opening := ⟨fr.same_opening.kind, fr.same_opening.start, fr.same_opening.ending, fr.same_opening.first⟩
    insertion := insertion
    slot_eq := pr.slot_eq
    row_first := (fr.same_container different).first.trans emptyLinks.first
  }⟩
  intro prior
  apply prior.after_frame before changes
  intro new row oldLimit occupiedRow rowRead
  have position : new = st.slot := by
    apply UScalar.eq_of_val_eq
    rw [pr.slot_eq]
    rw [length, pr.len_val] at occupiedRow
    omega
  subst new
  have same := ok_injective (fr.read.symm.trans rowRead)
  subst row
  refine ⟨(OpeningOrigin.child st.parsed st.prefix_read).transport fr.same_opening fr.same_name, ⟨?_, ?_⟩⟩
  · intro root
    have actual : fr.changed.parent = cursor.parent := fr.same_parent
    exact (slot_not_sentinel_of_lt inside (actual.symm.trans root)).elim
  · intro storedParent loadedParent
    have actual : fr.changed.parent = cursor.parent := fr.same_parent
    rw [actual] at loadedParent
    obtain ⟨pfr⟩ := changes.read cursor.parent st.parent inside st.parent_read
    have equality := ok_injective (pfr.read.symm.trans loadedParent)
    subst storedParent
    have actualName : fr.changed.name = st.nameSpan := fr.same_name
    simpa only [actualName, pfr.same_opening.kind] using child_prefix_has_name st.prefix_read

/-- Full structural and origin refinement produced by a successful `parse.Index.close`. -/
structure CloseRefines {capacity : Usize} (input : Slice U8)
    (index next : parse.Index capacity) (cursor following : parse.Cursor)
    (node : Node) (membersMax : Nat) (depthMax : Usize) : Prop where
  members : IndexMembers input next membersMax
  cursor_valid : CursorValid next depthMax following
  origins : ∀ limits mode, IndexOrigins input index limits mode → IndexOrigins input next limits mode
  frame : MemberFrame index next NO_NODE
  not_next : cursor.phase ≠ .Next
  parent_eq : following.parent = node.parent
  phase_eq : following.phase = .After

/-- Closing a container preserves its kind and ancestry, updates its end
offset, and resumes immediately after the completed value in its parent. -/
theorem close_refines {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {cursor following : parse.Cursor} {position : Usize} {node : Node}
    {depthMax : Usize} (before : IndexMembers input index membersMax)
    (cursorValid : CursorValid index depthMax cursor) (openContainer : cursor.parent ≠ NO_NODE)
    (parentRead : readNode index cursor.parent = ok node)
    (closed : parse.Index.close index cursor position = ok (.Ok following, next)) :
    CloseRefines input index next cursor following node membersMax depthMax := by
  have ⟨_, exits⟩ := cursorValid.1.exit openContainer parentRead
  have container := cursorValid.1.is_container openContainer parentRead
  obtain ⟨ck⟩ := close_ok_of_eval closed
  have sameParent := ok_injective (parentRead.symm.trans ck.parent_read)
  have nextEq : next = { index with
      nodes := Aeneas.Std.Array.set index.nodes cursor.parent
        { node with span := { node.span with «end» := ck.end_pos } } } := by
    cases next
    cases index
    simp only [parse.Index.mk.injEq]
    exact ⟨sameParent ▸ ck.nodes_eq, ck.len_eq⟩
  have parentEq : following.parent = node.parent := by
    rw [ck.following_eq, sameParent]
  have nextPhase : following.phase = .After := by
    rw [ck.following_eq]
  have depthEq : following.depth.val = cursor.depth.val - 1 := by
    rw [ck.following_eq]
    exact ck.depth_val
  have frame : MemberFrame index next NO_NODE := by
    refine ⟨by rw [ck.len_eq], ?_⟩
    intro slot original _ read
    by_cases atParent : slot = cursor.parent
    · subst slot
      have same := ok_injective (read.symm.trans parentRead)
      subst original
      exact ⟨{
        changed := { node with span := { node.span with «end» := ck.end_pos } }
        read := (congrArg (fun idx => readNode idx cursor.parent) nextEq).trans (lookup_set_same parentRead _)
        same_name := rfl
        same_parent := rfl
        same_next := fun _ => rfl
        same_container := fun _ => ⟨rfl, rfl, rfl, rfl⟩
        same_opening := ⟨rfl, rfl, fun other array => (container.elim other array).elim, fun _ _ => rfl⟩
      }⟩
    · exact ⟨{
        changed := original
        read := by rw [nextEq]; exact lookup_set_other read (Ne.symm atParent) _
        same_name := rfl
        same_parent := rfl
        same_next := fun _ => rfl
        same_container := fun _ => .refl _
        same_opening := .refl _
      }⟩
  refine {
    members := ?_
    cursor_valid := ?_
    origins := ?_
    frame := frame
    not_next := ck.not_next
    parent_eq := parentEq
    phase_eq := nextPhase
  }
  · apply before.after_frame frame (ck.len_eq.symm ▸ before.1)
    intro slot found occupied _ exceptional
    rcases exceptional with sentinel | outside
    · exact ((slot_not_sentinel_of_lt occupied) sentinel).elim
    · rw [ck.len_eq] at occupied
      exact (Nat.not_lt_of_ge outside occupied).elim
  · unfold CursorValid
    rw [parentEq, depthEq]
    exact ⟨exits.transport frame, (Nat.sub_le _ _).trans cursorValid.2⟩
  · intro limits mode prior
    apply prior.after_frame before frame
    intro slot row outside occupied found
    rw [ck.len_eq] at occupied
    exact (Nat.not_lt_of_ge outside occupied).elim

/-- Every returning structural step preserves the member and source-read
invariants and leaves a valid open-container cursor or the completion sentinel. -/
theorem step_refines {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {cursor following : parse.Cursor} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (before : IndexMembers input index limits.object_members_max.val)
    (cursorValid : CursorValid index limits.depth_max cursor)
    (openContainer : cursor.parent ≠ NO_NODE)
    (step : parse.Index.step index input cursor limits mode = ok (.Ok following, next)) :
    IndexMembers input next limits.object_members_max.val ∧ CursorValid next limits.depth_max following ∧
      (IndexOrigins input index limits mode → IndexOrigins input next limits mode) := by
  have inside := cursorValid.1.occupied openContainer
  cases step_ok_of_eval step with
  | close _ _ _ _ parentRead _ _ closed =>
    have cr := close_refines before cursorValid openContainer parentRead closed
    exact ⟨cr.members, cr.cursor_valid, cr.origins limits mode⟩
  | child _ _ _ _ _ _ _ _ added =>
    obtain ⟨cr⟩ := child_refines before inside cursorValid added
    exact ⟨cr.members, cr.cursor_valid, cr.origins⟩
  | comma _ _ _ _ _ _ _ _ _ _ followingEq unchanged =>
    subst unchanged
    rw [followingEq]
    exact ⟨before, cursorValid, id⟩

theorem step_members {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {cursor following : parse.Cursor} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (before : IndexMembers input index limits.object_members_max.val)
    (cursorValid : CursorValid index limits.depth_max cursor)
    (openContainer : cursor.parent ≠ NO_NODE)
    (step : parse.Index.step index input cursor limits mode = ok (.Ok following, next)) :
    IndexMembers input next limits.object_members_max.val ∧ CursorValid next limits.depth_max following :=
  let reached := step_refines before cursorValid openContainer step
  ⟨reached.1, reached.2.1⟩

theorem ParserSteps.members {capacity : Usize} {input : Slice U8} {index ending : parse.Index capacity}
    {cursor finalCursor : parse.Cursor} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (trace : ParserSteps input limits mode index cursor count ending finalCursor)
    (before : IndexMembers input index limits.object_members_max.val)
    (cursorIn : CursorValid index limits.depth_max cursor) :
    IndexMembers input ending limits.object_members_max.val := by
  induction trace with
  | stopped => exact before
  | continued openContainer step _ ih =>
    obtain ⟨maintained, following⟩ := step_members before cursorIn openContainer step
    exact ih maintained following

theorem ParserSteps.origins {capacity : Usize} {input : Slice U8} {index ending : parse.Index capacity}
    {cursor finalCursor : parse.Cursor} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (trace : ParserSteps input limits mode index cursor count ending finalCursor)
    (before : IndexMembers input index limits.object_members_max.val)
    (cursorIn : CursorValid index limits.depth_max cursor)
    (origins : IndexOrigins input index limits mode) : IndexOrigins input ending limits mode := by
  induction trace with
  | stopped => exact origins
  | continued openContainer step _ ih =>
    obtain ⟨maintained, following, inherited⟩ := step_refines before cursorIn openContainer step
    exact ih maintained following (inherited origins)

/-- Installing an accepted root establishes the index and cursor invariants
and leaves its first unread position within the source. -/
theorem initialized_parser {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {start slot : Usize} {root : Node} {cursor : parse.Cursor}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (read : parse.value input start 0#usize limits mode = ok (.Ok root))
    (pushed : parse.Index.push (emptyIndex capacity) root = ok (.Ok slot, index))
    (entered : parse.enter 0#usize root 0#usize = ok cursor) :
    IndexMembers input index limits.object_members_max.val ∧ CursorValid index limits.depth_max cursor ∧
      cursor.position.val ≤ input.length := by
  have empty := IndexMembers.empty input capacity limits.object_members_max.val
  have emptyLinks := value_empty_member_links read
  have initialized := empty.after_push pushed emptyLinks.first emptyLinks.last emptyLinks.count
    emptyLinks.next (.inl emptyLinks.parent)
  have pr := push_reads pushed
  have slotEq : slot = 0#usize := pr.slot_eq
  subst slotEq
  have nonempty : (0#usize).val < index.len.val := by
    have length : index.len.val = 1 := by simpa [emptyIndex] using pr.len_val
    change 0 < index.len.val
    omega
  have initial : ParentPath index root.parent (0#usize).val := emptyLinks.parent ▸ .completed
  have withinDepth : (0#usize).val ≤ limits.depth_max.val := Nat.zero_le _
  have cursorIn := enter_valid entered nonempty initial ⟨root, pr.read_new, rfl, rfl⟩ withinDepth
    (value_depth_room read withinDepth)
  exact ⟨initialized, cursorIn, enter_position entered ▸ (value_progress read).2.2⟩

/-- Both public decode modes preserve the member-chain invariant at every
occupied object, including objects nested inside arrays or other objects. -/
theorem document_members {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document)) :
    IndexMembers input document.index limits.object_members_max.val := by
  have parsed := (document_parse_result decoded).2.2
  obtain ⟨rootSt⟩ := decode_initial_stages parsed
  obtain ⟨initialized, cursorIn, _⟩ := initialized_parser rootSt.parsed rootSt.pushed rootSt.entered
  obtain ⟨tr⟩ := decode_loop_trace input limits mode rootSt.index rootSt.cursor
    (.Ok document.index) rootSt.trace
  cases tr.stop with
  | finished _ finished =>
    exact finish_preserves_index finished ▸ tr.steps.members initialized cursorIn
  | refused _ _ _ _ eqErr => cases eqErr

/-- An occupied row returned by either decoder carries the original value
read and the exact source interval of its member name, when present. -/
theorem document_opening_origins {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document)) :
    IndexOrigins input document.index limits mode := by
  obtain ⟨rootSt⟩ := decode_initial_stages (document_parse_result decoded).2.2
  obtain ⟨initialized, cursorIn, _⟩ := initialized_parser rootSt.parsed rootSt.pushed rootSt.entered
  obtain ⟨tr⟩ := decode_loop_trace input limits mode rootSt.index rootSt.cursor
    (.Ok document.index) rootSt.trace
  cases tr.stop with
  | finished _ finished =>
    exact finish_preserves_index finished ▸ tr.steps.origins initialized cursorIn
      (IndexOrigins.root_push rootSt.parsed rootSt.pushed)
  | refused _ _ _ _ eqErr => cases eqErr

/-- Distinct decoded member names and bounded count for an indexed object. -/
structure ObjectNamesDistinct {capacity : Usize} (input : Slice U8)
    (index : parse.Index capacity) (node : Node) (membersMax : Nat) where
  members : List (Usize × List Char)
  chain : MemberChain input index node.first members
  nodup : (members.map Prod.snd).Nodup
  count : node.members.val = members.length
  bounded : members.length ≤ membersMax

/-- Every object in a returned Rust document has a finite member chain
whose decoded names are distinct. -/
theorem document_object_names_distinct {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    {slot : Usize} {node : Node} (occupied : slot.val < document.index.len.val)
    (read : readNode document.index slot = ok node) (object : node.kind = .Object) :
    Nonempty (ObjectNamesDistinct input document.index node limits.object_members_max.val) := by
  have stored := ((document_members decoded).2 slot node occupied read).2.2
  simp only [ContainerMembers, object] at stored
  obtain ⟨members, model, bounded⟩ := stored
  exact ⟨{
    members := members
    chain := model.chain
    nodup := model.names_distinct
    count := model.count
    bounded := bounded
  }⟩

/-- Every returned array has a finite chain of occupied elements, in the
order in which the parser allocated them. -/
theorem document_array_children_ordered {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    {slot : Usize} {node : Node} (occupied : slot.val < document.index.len.val)
    (read : readNode document.index slot = ok node) (array : node.kind = .Array) :
    Nonempty (ArrayChildren document.index slot node) := by
  have stored := ((document_members decoded).2 slot node occupied read).2.2
  simp only [ContainerMembers, array] at stored
  exact stored

end JsonProtoSpec.Runtime

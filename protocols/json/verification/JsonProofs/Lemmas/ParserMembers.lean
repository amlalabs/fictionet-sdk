module

public import JsonProofs.Lemmas.ParserOrigins
public import JsonProofs.Lemmas.ParserProgress

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

theorem nonobject_members {capacity : Usize} {input : Slice U8} {index : parse.Index capacity}
    {owner : Usize} {node : Node} (different : node.kind ≠ .Object) :
    ContainerMembers input index membersMax owner node ↔ ArrayChildren index owner node := by
  cases kind : node.kind <;> simp [ContainerMembers, kind] at different ⊢

theorem nonobject_predecessor_eval {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (node : Node) (nameSpan : Span) (mode : Spelling) (different : node.kind ≠ .Object) :
    parse.child_predecessor input index node nameSpan mode = ok (.Ok node.last) := by
  cases kind : node.kind <;> try contradiction
  all_goals by_cases noTail : node.last = NO_NODE <;> simp [parse.child_predecessor, kind, noTail]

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
  have children := (nonobject_members different).mp (before.2 owner container ownerOccupied ownerRead).2.2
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
      obtain ⟨⟨afterParent, _, old, oldRead, sameParent⟩, prior, priorRead, lastLink⟩ := tail
      have same := ok_injective (oldRead.symm.trans priorRead)
      subst old
      have notNew : container.last ≠ added := by
        intro equal
        have old := oldTail empty
        rw [equal] at old
        omega
      exact ⟨prior, fun _ => ⟨priorRead, sameParent, fun eq => by rw [eq] at afterParent; omega,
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
    obtain ⟨_, slots, chain, last, countEq, ordered, owned⟩ := children
    have addedPresent := slot_not_sentinel_of_lt addedOccupied
    have fits : newCount.val < next.len.val := by
      change newCount.val = container.members.val + 1 at advanced
      rw [length]
      omega
    have older : ∀ slot ∈ slots, slot.val < added.val := by
      intro slot memberOf
      have nonempty := List.ne_nil_of_mem memberOf
      let last := slots.getLast nonempty
      obtain ⟨withoutLast, split⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast nonempty)
      change slots = withoutLast ++ [last] at split
      have isLast : container.last = last := by
        simpa [lastSiblingSlot, List.getLast?_eq_some_getLast nonempty, last] using ‹container.last = lastSiblingSlot slots›
      have present := slot_not_sentinel_of_lt (owned last (List.getLast_mem nonempty)).2.1
      have lastBefore := oldTail (isLast ▸ present)
      rw [isLast] at lastBefore
      rw [split] at memberOf ordered
      rcases List.mem_append.mp memberOf with first | atLast
      · exact ((List.pairwise_append.mp ordered).2.2 slot first last (by simp)).trans lastBefore
      · have same : slot = last := by simpa using atLast
        exact same ▸ lastBefore
    have oldNodes : ∀ slot ∈ slots, ∀ original, readNode index slot = ok original →
        ∃ changed, readNode next slot = ok changed ∧ changed.parent = original.parent ∧
          changed.next = if slot = lastSiblingSlot slots then added else original.next := by
      intro slot contained original found
      have ⟨after, occupied, _, _, _⟩ := owned slot contained
      have notOwner : slot ≠ owner := fun equal => by rw [equal] at after; omega
      have notAdded : slot ≠ added := fun equal => by
        have earlier := older slot contained
        rw [equal] at earlier
        omega
      have stays := otherReads slot original notOwner notAdded found
      by_cases atLast : slot = lastSiblingSlot slots
      · have isLast := atLast.trans last.symm
        have nonsentinel : container.last ≠ NO_NODE := isLast ▸ slot_not_sentinel_of_lt occupied
        rw [ite_eq_left (And.intro nonsentinel isLast)] at stays
        exact ⟨_, stays, rfl, by simp [atLast]⟩
      · have untouched : ¬(container.last ≠ NO_NODE ∧ slot = container.last) :=
          fun selected => atLast (selected.2.trans last)
        rw [ite_eq_right untouched] at stays
        exact ⟨original, stays, rfl, by simp [atLast]⟩
    have nextChain := chain.append addedPresent inserted rfl ordered (by
      intro slot contained original found
      obtain ⟨changed, read, _, tail⟩ := oldNodes slot contained original found
      exact ⟨changed, read, tail⟩)
    have first : updated.first = firstSiblingSlot (slots ++ [added]) := by
      by_cases empty : slots = []
      · subst slots
        simp [updated, last, lastSiblingSlot, firstSiblingSlot]
      · have lastListed : lastSiblingSlot slots ∈ slots := by
          rw [lastSiblingSlot, List.getLast?_eq_some_getLast empty]
          exact List.getLast_mem empty
        have present : container.last ≠ NO_NODE :=
          last ▸ slot_not_sentinel_of_lt (owned _ lastListed).2.1
        have sameFirst : firstSiblingSlot (slots ++ [added]) = firstSiblingSlot slots := by
          cases slots with
          | nil => contradiction
          | cons _ _ => rfl
        rw [sameFirst]
        change (if container.last = NO_NODE then added else container.first) = firstSiblingSlot slots
        rw [ite_eq_right present]
        exact chain.first_eq
    refine ⟨(nonobject_members (node := updated) different).mpr
      ⟨fits, slots ++ [added], first ▸ nextChain, by simp [updated, lastSiblingSlot], ?_, ?_, ?_⟩,
      .array ownerRead updatedRead array array chain (first ▸ nextChain)⟩
    · change newCount.val = container.members.val + 1 at advanced
      simp [updated, advanced, countEq]
    · apply List.pairwise_append.mpr
      refine ⟨ordered, by simp, ?_⟩
      intro slot contained last addedEq
      have same : last = added := by simpa using addedEq
      subst last
      exact older slot contained
    · intro slot inside
      rcases List.mem_append.mp inside with old | new
      · obtain ⟨after, occupied, node, read, ownerEq⟩ := owned slot old
        obtain ⟨changed, found, same, _⟩ := oldNodes slot old node read
        exact ⟨after, length.symm ▸ occupied, changed, found, same.trans ownerEq⟩
      · have same : slot = added := by simpa using new
        subst slot
        exact ⟨parentBefore, length.symm ▸ addedOccupied, _, inserted, childParent⟩
  obtain ⟨members, insertion⟩ := updatedMembers
  obtain ⟨after, frame⟩ := before.after_link ownerOccupied length ownerRead updatedRead rfl rfl rfl
    ⟨rfl, rfl, fun _ _ => rfl, fun _ notArray => (notArray array).elim⟩ members
    childRead childParent ⟨NO_NODE, inserted⟩ (fun present => ⟨(priorRead present).1, (priorRead present).2.1⟩) otherReads
  exact ⟨after, frame, insertion⟩

theorem value_empty_member_links {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {node : Node}
    (read : parse.value input start depth limits mode = ok (.Ok node)) :
    node.first = NO_NODE ∧ node.last = NO_NODE ∧ node.members.val = 0 ∧
      node.next = NO_NODE ∧ node.parent = NO_NODE := by
  rw [(value_progress read).1]
  simp [Node.EMPTY]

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
  unfold parse.enter parse.enter_parts at entered
  unfold CursorValid
  cases kind : node.kind <;> simp only [kind] at entered
  all_goals
    first
    | rw [← ok_injective entered]
      exact ⟨path, within⟩
    | obtain ⟨ending, advanced, returned⟩ := (bind_returns _ _ _).mp entered
      rw [← ok_injective returned]
      obtain ⟨row, found, parent, sameKind⟩ := stored
      have more := advance_value advanced
      have fits : depth.val < depthMax.val := room (by simp [kind])
      have container : row.kind = .Object ∨ row.kind = .Array := by rw [sameKind, kind]; simp
      exact ⟨more.symm ▸ ParentPath.opened occupied found container (parent ▸ path), by
        change ending.val ≤ depthMax.val
        omega⟩

/-- A successful child insertion preserves the old rows' ancestry and records
the inserted row together with the source reads that produced it. -/
theorem child_refines {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {cursor following : parse.Cursor} {position : Usize} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (before : IndexMembers input index limits.object_members_max.val) (inside : cursor.parent.val < index.len.val)
    (cursorValid : CursorValid index limits.depth_max cursor)
    (added : parse.Index.child index input cursor position limits mode = ok (.Ok following, next)) :
    IndexMembers input next limits.object_members_max.val ∧ CursorValid next limits.depth_max following ∧
      (IndexOrigins input index limits mode → IndexOrigins input next limits mode) ∧
      MemberFrame index next cursor.parent ∧
      ∃ parent start memberName parsed slot row,
        readNode index cursor.parent = ok parent ∧
        parse.child_prefix input parent position limits mode = ok (.Ok (start, memberName)) ∧
        parse.value input start cursor.depth limits mode = ok (.Ok parsed) ∧
        parse.enter slot {parsed with «name» := memberName, parent := cursor.parent} cursor.depth =
          ok following ∧
        slot.val < next.len.val ∧ readNode next slot = ok row ∧ row.parent = cursor.parent ∧
        SameOpening parsed row ∧ ChildInsertion input index next mode cursor.parent slot memberName ∧
        slot = index.len ∧ row.first = NO_NODE := by
  obtain ⟨parent, start, memberName, node, slot, intermediate, previous,
    read, prefixRead, valueRead, pushed, chosen, linked, entered⟩ := child_stages added
  obtain ⟨emptyFirst, emptyLast, emptyCount, emptyNext, _⟩ := value_empty_member_links valueRead
  obtain ⟨slotEq, advanced, _, memberRead, oldRead⟩ := push_reads pushed
  have parentBefore : cursor.parent.val < slot.val := by simpa [slotEq] using inside
  have length := link_preserves_length linked
  have occupied : slot.val < intermediate.len.val := by rw [slotEq]; omega
  have insideIntermediate : cursor.parent.val < intermediate.len.val := by omega
  have loaded := oldRead cursor.parent parent inside read
  have staged := before.after_push pushed emptyFirst emptyLast emptyCount emptyNext (.inr inside)
  have result : IndexMembers input next limits.object_members_max.val ∧
      MemberFrame intermediate next cursor.parent ∧
      ChildInsertion input index next mode cursor.parent slot memberName := by
    by_cases isObject : parent.kind = .Object
    · have spec := (staged.2 cursor.parent parent insideIntermediate loaded).2.2
      simp only [ContainerMembers, isObject] at spec
      obtain ⟨members, object, space⟩ := spec
      have old := (before.2 cursor.parent parent inside read).2.2
      simp only [ContainerMembers, isObject] at old
      obtain ⟨oldMembers, oldObject, _⟩ := old
      have oldChain := oldObject.chain.after_push (fun entry inside => (oldObject.owned entry inside).2.1) pushed
      have sameMembers := oldChain.unique object.chain
      subst oldMembers
      have absent : ∀ entry ∈ members, entry.1 ≠ slot := by
        intro entry listed equal
        have earlier := (oldObject.owned entry listed).2.1
        rw [equal, slotEq] at earlier
        exact (Nat.lt_irrefl _ earlier)
      obtain ⟨nameStart, nameRead, notFull⟩ := child_prefix_name isObject prefixRead
      obtain ⟨spelling, body, _⟩ := (string_progress nameRead).2.2
      obtain ⟨bodyStart, key, advance, decoded, _⟩ := body.name_budget
      rw [← nameStart] at advance
      obtain ⟨front, back, split, atSplit, low, high, canonical⟩ :=
        child_predecessor_split isObject object.chain object.last object.ordered advance decoded chosen
      subst members
      obtain ⟨updated, predecessor, readOwner, newMembers, readMember, kind, span, sameName, sameParent,
        sameNext, prior, others⟩ := object.after_link loaded memberRead rfl absent parentBefore
          occupied atSplit advance decoded low high linked
      have updatedMembers : ContainerMembers input next limits.object_members_max.val cursor.parent updated := by
        simp only [ContainerMembers, kind, isObject]
        refine ⟨_, newMembers, ?_⟩
        have count := object.count
        have different : parent.members.val ≠ limits.object_members_max.val :=
          fun same => notFull (UScalar.eq_of_val_eq same)
        simp only [List.length_append, List.length_cons] at count space ⊢
        omega
      have opening : SameOpening parent updated :=
        ⟨kind, congrArg Span.start span, fun _ _ => congrArg Span.end span,
          fun notObject _ => (notObject isObject).elim⟩
      obtain ⟨after, frame⟩ := staged.after_link insideIntermediate length loaded readOwner sameName sameParent sameNext opening
        updatedMembers memberRead rfl ⟨_, readMember⟩ prior others
      exact ⟨after, frame, .object read readOwner isObject (kind.trans isObject)
        oldObject.chain newMembers.chain advance decoded canonical⟩
    · have old := (nonobject_members isObject).mp (before.2 cursor.parent parent inside read).2.2
      have count : parent.members.val < slot.val := slotEq.symm ▸ old.1
      have last : parent.last ≠ NO_NODE → parent.last.val < slot.val := by
        intro present
        have tail := old.terminal
        rw [ite_eq_right present] at tail
        exact slotEq.symm ▸ tail.1.2.1
      have same := core.result.Result.Ok.inj (ok_injective
        (chosen.symm.trans (nonobject_predecessor_eval input intermediate parent memberName mode isObject)))
      have array := (cursorValid.1.is_container (slot_not_sentinel_of_lt inside) read).resolve_left isObject
      obtain ⟨after, frame, insertion⟩ :=
        link_nonobject (nameSpan := memberName) (mode := mode) staged insideIntermediate loaded memberRead
          rfl parentBefore occupied count last isObject array (same ▸ linked)
      cases insertion with
      | array parentRead updated _ newKind oldChain newChain =>
        have sameNode := ok_injective (loaded.symm.trans parentRead)
        cases sameNode
        obtain ⟨_, slots, chain, _, _, _, owned⟩ := old
        have lifted := chain.transport (next := intermediate) (by
          intro child listed original found
          exact ⟨original, oldRead child original (owned child listed).2.1 found, rfl⟩)
        have sameSlots := lifted.unique oldChain
        exact ⟨after, frame, .array read updated array newKind chain (sameSlots.symm ▸ newChain)⟩
      | object parentRead _ objectKind _ _ _ _ _ _ =>
        have sameNode := ok_injective (loaded.symm.trans parentRead)
        exact (isObject (sameNode.symm ▸ objectKind)).elim
  obtain ⟨after, frame, insertion⟩ := result
  have pushFrame : MemberFrame index intermediate cursor.parent := ⟨by omega,
    fun current original used found => ⟨original, oldRead current original used found, rfl, rfl,
      fun _ => rfl, fun _ => .refl _, .refl _⟩⟩
  have changes := pushFrame.trans frame
  obtain ⟨changed, found, sameName, sameOwner, _, container, opening⟩ := frame.read slot _ occupied memberRead
  have different : slot ≠ cursor.parent := fun same => by
    rw [same] at parentBefore
    exact (Nat.lt_irrefl _ parentBefore)
  refine ⟨after, enter_valid entered (length.symm ▸ occupied) (cursorValid.1.transport changes)
    ⟨changed, found, sameOwner, opening.kind⟩ cursorValid.2
      (fun container => value_depth_room valueRead cursorValid.2 container), ?_, changes,
    parent, start, memberName, node, slot, changed, read, prefixRead, valueRead, entered,
    length.symm ▸ occupied, found, sameOwner,
    ⟨opening.kind, opening.start, opening.ending, opening.first⟩, insertion, slotEq,
    (container different).first.trans emptyFirst⟩
  intro prior
  apply prior.after_frame before changes
  intro new row oldLimit occupiedRow rowRead
  have position : new = slot := by
    apply UScalar.eq_of_val_eq
    rw [slotEq]
    rw [length] at occupiedRow
    omega
  subst new
  have same := ok_injective (found.symm.trans rowRead)
  subst row
  refine ⟨(OpeningOrigin.child valueRead prefixRead).transport opening sameName, ⟨?_, ?_⟩⟩
  · intro root
    have actual : changed.parent = cursor.parent := sameOwner
    exact (slot_not_sentinel_of_lt inside (actual.symm.trans root)).elim
  · intro storedParent loadedParent
    have actual : changed.parent = cursor.parent := sameOwner
    rw [actual] at loadedParent
    obtain ⟨changedParent, foundParent, _, _, _, _, parentOpening⟩ :=
      changes.read cursor.parent parent inside read
    have equality := ok_injective (foundParent.symm.trans loadedParent)
    subst storedParent
    have actualName : changed.name = memberName := sameName
    simpa only [actualName, parentOpening.kind] using child_prefix_has_name prefixRead

/-- Closing a container preserves its kind and ancestry, updates its end
offset, and resumes immediately after the completed value in its parent. -/
theorem close_refines {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {cursor following : parse.Cursor} {position : Usize} {node : Node}
    {depthMax : Usize} (before : IndexMembers input index membersMax)
    (cursorValid : CursorValid index depthMax cursor) (openContainer : cursor.parent ≠ NO_NODE)
    (parentRead : readNode index cursor.parent = ok node)
    (closed : parse.Index.close index cursor position = ok (.Ok following, next)) :
    IndexMembers input next membersMax ∧ CursorValid next depthMax following ∧
      (∀ limits mode, IndexOrigins input index limits mode → IndexOrigins input next limits mode) ∧
      MemberFrame index next NO_NODE ∧ cursor.phase ≠ .Next ∧
      following.parent = node.parent ∧ following.phase = .After := by
  have ⟨_, exits⟩ := cursorValid.1.exit openContainer parentRead
  have container := cursorValid.1.is_container openContainer parentRead
  have changes : ∃ ending, next = { index with
      nodes := Aeneas.Std.Array.set index.nodes cursor.parent {node with span := {node.span with «end» := ending}} } ∧
      cursor.phase ≠ .Next ∧ following.parent = node.parent ∧ following.phase = .After ∧
      following.depth.val = cursor.depth.val - 1 := by
    unfold parse.Index.close at closed
    cases phase : cursor.phase <;>
      simp only [phase, bind_ok, Bool.false_eq_true, ↓reduceIte] at closed
    case Next => cases congrArg Prod.fst (ok_injective closed)
    all_goals
      obtain ⟨ending, _, rest⟩ := (bind_returns _ _ _).mp closed
      let changed := {node with span := {node.span with «end» := ending}}
      have updated := lookup_set_same parentRead changed
      rw [mutable_lookup index.nodes cursor.parent node parentRead, bind_ok] at rest
      dsimp only [uncurry] at rest
      rw [updated, bind_ok] at rest
      obtain ⟨depth, decreased, result⟩ := (bind_returns _ _ _).mp rest
      have indexEq : next = _ := (congrArg Prod.snd (ok_injective result)).symm
      have cursorEq := core.result.Result.Ok.inj (congrArg Prod.fst (ok_injective result))
      have subtraction := UScalar.sub_equiv cursor.depth 1#usize
      rw [decreased] at subtraction
      refine ⟨ending, indexEq, by simp_all, (congrArg parse.Cursor.parent cursorEq).symm,
        (congrArg parse.Cursor.phase cursorEq).symm, ?_⟩
      ·
        rw [← cursorEq]
        have value : cursor.depth.val = depth.val + 1 := subtraction.2.1
        change depth.val = cursor.depth.val - 1
        omega
  obtain ⟨ending, nextEq, phase, parentEq, nextPhase, depthEq⟩ := changes
  subst next
  let updated := {node with span := {node.span with «end» := ending}}
  let finished := {index with nodes := Aeneas.Std.Array.set index.nodes cursor.parent updated}
  change IndexMembers input finished membersMax ∧ CursorValid finished depthMax following ∧
    (∀ limits mode, IndexOrigins input index limits mode → IndexOrigins input finished limits mode) ∧
    MemberFrame index finished NO_NODE ∧ cursor.phase ≠ .Next ∧
    following.parent = node.parent ∧ following.phase = .After
  have frame : MemberFrame index finished NO_NODE := by
    refine ⟨Nat.le_refl _, ?_⟩
    intro slot original _ read
    by_cases atParent : slot = cursor.parent
    · subst slot
      have same := ok_injective (read.symm.trans parentRead)
      subst original
      exact ⟨_, lookup_set_same parentRead _, rfl, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
        ⟨rfl, rfl, fun other array => (container.elim other array).elim, fun _ _ => rfl⟩⟩
    · exact ⟨original, lookup_set_other read (Ne.symm atParent) _, rfl, rfl,
        fun _ => rfl, fun _ => .refl _, .refl _⟩
  refine ⟨?_, ?_, ?_, frame, phase, parentEq, nextPhase⟩
  · apply before.after_frame frame before.1
    intro slot found occupied _ exceptional
    rcases exceptional with sentinel | outside
    · exact ((slot_not_sentinel_of_lt occupied) sentinel).elim
    · exact (Nat.not_lt_of_ge outside occupied).elim
  · unfold CursorValid
    rw [parentEq, depthEq]
    exact ⟨exits.transport frame, (Nat.sub_le _ _).trans cursorValid.2⟩
  · intro limits mode prior
    apply prior.after_frame before frame
    intro slot row outside occupied found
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
  unfold parse.Index.step at step
  obtain ⟨skipped, _, step⟩ := (bind_returns _ _ _).mp step
  cases skipped with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
  | Ok position =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
    obtain ⟨node, read, step⟩ := (bind_returns _ _ _).mp step
    obtain ⟨delimiter, _, step⟩ := (bind_returns _ _ _).mp step
    obtain ⟨token, _, step⟩ := (bind_returns _ _ _).mp step
    split at step
    · obtain ⟨bounds, valid, origins, _, _, _, _⟩ := close_refines before cursorValid openContainer read step
      exact ⟨bounds, valid, origins limits mode⟩
    · cases phase : cursor.phase <;> rw [phase] at step
      · obtain ⟨bounds, valid, origins, _, _⟩ := child_refines before inside cursorValid step
        exact ⟨bounds, valid, origins⟩
      · obtain ⟨bounds, valid, origins, _, _⟩ := child_refines before inside cursorValid step
        exact ⟨bounds, valid, origins⟩
      · dsimp only at step
        split at step
        · cases congrArg Prod.fst (ok_injective step)
        · obtain ⟨ending, _, returned⟩ := (bind_returns _ _ _).mp step
          have sameIndex : index = next := congrArg Prod.snd (ok_injective returned)
          have sameCursor := core.result.Result.Ok.inj (congrArg Prod.fst (ok_injective returned))
          subst next
          rw [← sameCursor]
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
    (pushed : parse.Index.push ⟨Aeneas.Std.Array.repeat capacity Node.EMPTY, 0#usize⟩ root =
      ok (.Ok slot, index)) (entered : parse.enter 0#usize root 0#usize = ok cursor) :
    IndexMembers input index limits.object_members_max.val ∧ CursorValid index limits.depth_max cursor ∧
      cursor.position.val ≤ input.length := by
  have empty := IndexMembers.empty input capacity limits.object_members_max.val
  obtain ⟨first, last, count, sibling, parent⟩ := value_empty_member_links read
  have initialized := empty.after_push pushed first last count sibling (.inl parent)
  obtain ⟨slotEq, length, _, stored, _⟩ := push_reads pushed
  change slot = 0#usize at slotEq
  subst slot
  have nonempty : (0#usize).val < index.len.val := by
    change index.len.val = 0 + 1 at length
    change 0 < index.len.val
    omega
  have initial : ParentPath index root.parent (0#usize).val := parent ▸ .completed
  have withinDepth : (0#usize).val ≤ limits.depth_max.val := Nat.zero_le _
  have cursorIn := enter_valid entered nonempty initial ⟨root, stored, rfl, rfl⟩ withinDepth
    (value_depth_room read withinDepth)
  exact ⟨initialized, cursorIn, enter_position entered ▸ (value_progress read).2.2⟩

/-- Both public decode modes preserve the member-chain invariant at every
occupied object, including objects nested inside arrays or other objects. -/
theorem document_members {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document)) :
    IndexMembers input document.index limits.object_members_max.val := by
  have parsed := (document_parse_result decoded).2.2
  obtain ⟨_, root, slot, index, cursor, _, read, pushed, entered, loop⟩ := decode_initial_stages parsed
  obtain ⟨initialized, cursorIn, cursorWithin⟩ := initialized_parser read pushed entered
  obtain ⟨steps, ending, finalCursor, trace, stop⟩ :=
    decode_loop_trace input limits mode index cursor (.Ok document.index) cursorWithin loop
  rcases stop with ⟨_, finished⟩ | ⟨_, _, _, _, refused⟩
  · exact finish_preserves_index finished ▸ trace.members initialized cursorIn
  · cases refused

/-- An occupied row returned by either decoder carries the original value
read and the exact source interval of its member name, when present. -/
theorem document_opening_origins {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document)) :
    IndexOrigins input document.index limits mode := by
  obtain ⟨_, _, _, index, cursor, _, read, pushed, entered, loop⟩ :=
    decode_initial_stages (document_parse_result decoded).2.2
  obtain ⟨initialized, cursorIn, cursorWithin⟩ := initialized_parser read pushed entered
  obtain ⟨_, ending, finalCursor, trace, stop⟩ :=
    decode_loop_trace input limits mode index cursor (.Ok document.index) cursorWithin loop
  rcases stop with ⟨_, finished⟩ | ⟨_, _, _, _, refused⟩
  · exact finish_preserves_index finished ▸ trace.origins initialized cursorIn (IndexOrigins.root_push read pushed)
  · cases refused

/-- Every object in a returned Rust document has a finite member chain
whose decoded names are distinct. -/
theorem document_object_names_distinct {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    {slot : Usize} {node : Node} (occupied : slot.val < document.index.len.val)
    (read : readNode document.index slot = ok node) (object : node.kind = .Object) :
    ∃ members, MemberChain input document.index node.first members ∧ (members.map Prod.snd).Nodup ∧
      node.members.val = members.length ∧ members.length ≤ limits.object_members_max.val := by
  have stored := ((document_members decoded).2 slot node occupied read).2.2
  simp only [ContainerMembers, object] at stored
  obtain ⟨members, model, bounded⟩ := stored
  exact ⟨members, model.chain, model.names_distinct, model.count, bounded⟩

/-- Every returned array has a finite chain of occupied elements, in the
order in which the parser allocated them. -/
theorem document_array_children_ordered {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    {slot : Usize} {node : Node} (occupied : slot.val < document.index.len.val)
    (read : readNode document.index slot = ok node) (array : node.kind = .Array) :
    ∃ children, SiblingChain document.index node.first children ∧ node.last = lastSiblingSlot children ∧
      node.members.val = children.length ∧ children.Pairwise (fun before after => before.val < after.val) ∧
      ∀ child ∈ children, OwnedChild document.index slot child := by
  have stored := ((document_members decoded).2 slot node occupied read).2.2
  simp only [ContainerMembers, array] at stored
  exact stored.2

end JsonProtoSpec.Runtime

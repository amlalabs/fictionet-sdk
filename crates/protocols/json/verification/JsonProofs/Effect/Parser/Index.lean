module

public import FictionetProtoJson.Groups.parse_Index_push
public import FictionetProtoJson.Groups.parse_Index_push_parts
public import FictionetProtoJson.Groups.parse_Index_link
public import FictionetProtoJson.Groups.parse_Phase
public import JsonProofs.Effect.Lib.Constants
public import JsonProofs.Effect.Parser.Whitespace
public import JsonProofs.Effect.Parser.Members
public import JsonProofs.Effect.Parser.Value
public import JsonProofs.Record.Common
public import FictionetProtoJson.Groups.parse_Index_child
public import FictionetProtoJson.Groups.parse_Index_close
public import FictionetProtoJson.Groups.parse_Index_step
import all FictionetProtoJson.Groups.parse_Index_child
import all FictionetProtoJson.Groups.parse_Index_close
import all FictionetProtoJson.Groups.parse_Index_link
import all FictionetProtoJson.Groups.parse_Index_push
import all FictionetProtoJson.Groups.parse_Index_push_parts
import all FictionetProtoJson.Groups.parse_Index_step

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-! ### Array lookup helpers -/

theorem mutable_lookup {capacity : Usize}
    (nodes : Aeneas.Std.Array Node capacity) (slot : Usize) (node : Node)
    (read : Aeneas.Std.Array.index_usize nodes slot = ok node) :
    Aeneas.Std.Array.index_mut_usize nodes slot = ok (node, Aeneas.Std.Array.set nodes slot) := by
  simp [Aeneas.Std.Array.index_mut_usize, Bind.bind, read]

theorem index_lookup_value {capacity : Usize}
    {nodes : Aeneas.Std.Array Node capacity} {slot : Usize} {node : Node}
    (read : Aeneas.Std.Array.index_usize nodes slot = ok node) :
    nodes.val[slot.val]? = some node := by
  simp only [Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq] at read
  cases found : nodes.val[slot.val]? with
  | none => simp [found] at read
  | some actual =>
    have same := ok_injective (by simpa only [found] using read)
    rw [same]

theorem lookup_set_same {capacity : Usize}
    {nodes : Aeneas.Std.Array Node capacity} {slot : Usize} {original : Node}
    (read : Aeneas.Std.Array.index_usize nodes slot = ok original) (replacement : Node) :
    Aeneas.Std.Array.index_usize (Aeneas.Std.Array.set nodes slot replacement) slot =
      ok replacement := by
  have found := index_lookup_value read
  have inside := (List.getElem?_eq_some_iff.mp found).1
  simp only [Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq]
  rw [Aeneas.Std.Array.set_val_eq, List.getElem?_set_self inside]

theorem lookup_set_other {capacity : Usize}
    {nodes : Aeneas.Std.Array Node capacity} {slot updated : Usize} {original : Node}
    (read : Aeneas.Std.Array.index_usize nodes slot = ok original) (different : updated ≠ slot)
    (replacement : Node) :
    Aeneas.Std.Array.index_usize (Aeneas.Std.Array.set nodes updated replacement) slot =
      ok original := by
  have found := index_lookup_value read
  have distinct : updated.val ≠ slot.val := fun same => different (UScalar.eq_of_val_eq same)
  simp only [Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq]
  rw [Aeneas.Std.Array.set_val_eq, List.getElem?_set_ne distinct, found]

/-! ### `parse.Index.push` and `parse.Index.push_parts` -/

theorem push_parts_eq_push {capacity : Usize} (index : parse.Index capacity)
    (kind : Kind) (span memberName : Span) (parent : Usize) :
    parse.Index.push_parts index kind span memberName parent =
      parse.Index.push index { Node.EMPTY with kind, span, «name» := memberName, parent } := by
  simp only [parse.Index.push_parts, parse.Index.push, Node_EMPTY_first, Node_EMPTY_last,
    Node_EMPTY_next, Node_EMPTY_members]

theorem push_full {capacity : Usize} (index : parse.Index capacity) (node : Node)
    (full : capacity.val ≤ index.len.val) :
    parse.Index.push index node = ok (.Err .ValueLimit, index) := by
  have ge : index.len ≥ capacity := by scalar_tac
  simp [parse.Index.push, ge]

structure PushRoomSpec {capacity : Usize} (index : parse.Index capacity) (node : Node)
    (result : core.result.Result Usize fictionet_proto_json.Error × parse.Index capacity) : Prop where
  statusEq : result.1 = .Ok index.len
  lenVal : result.2.len.val = index.len.val + 1
  lenLe : result.2.len.val ≤ capacity.val
  nodesEq : result.2.nodes = Aeneas.Std.Array.set index.nodes index.len node

theorem push_room_spec {capacity : Usize} (index : parse.Index capacity) (node : Node)
    (room : index.len.val < capacity.val) :
    WP.spec (parse.Index.push index node) (PushRoomSpec index node) := by
  have notFull : ¬ index.len ≥ capacity := by scalar_tac
  have within : index.len.val < index.nodes.val.length := by
    rw [index.nodes.property]
    exact room
  have fits : index.len.val + (1#usize).val ≤ Usize.max := by scalar_tac
  simp only [parse.Index.push, notFull, ↓reduceIte]
  apply WP.spec_bind (Aeneas.Std.Array.update_spec index.nodes index.len node within)
  intro updated hUpdated
  apply WP.spec_bind (Usize.add_spec (x := index.len) (y := 1#usize) fits)
  intro len hLen
  rw [WP.spec_ok]
  refine
    { statusEq := rfl
      lenVal := hLen
      lenLe := ?_
      nodesEq := hUpdated }
  have hLenVal : len.val = index.len.val + 1 := hLen
  change len.val ≤ capacity.val
  omega

/-- Result of a `parse.Index.push` when an unused slot is available. -/
structure PushRoomOk {capacity : Usize} (index : parse.Index capacity) (node : Node) where
  next : parse.Index capacity
  pushed : parse.Index.push index node = ok (.Ok index.len, next)
  nodes_eq : next.nodes = Aeneas.Std.Array.set index.nodes index.len node
  len_val : next.len.val = index.len.val + 1
  len_le : next.len.val ≤ capacity.val

/-- A successful append occupies exactly one previously unused node slot. -/
theorem push_room {capacity : Usize} (index : parse.Index capacity) (node : Node)
    (room : index.len.val < capacity.val) :
    Nonempty (PushRoomOk index node) := by
  obtain ⟨⟨res, next⟩, eval, spec⟩ := ok_value (push_room_spec index node room)
  exact
    ⟨{ next := next
       pushed := spec.statusEq ▸ eval
       nodes_eq := spec.nodesEq
       len_val := spec.lenVal
       len_le := spec.lenLe }⟩

/-- Decomposed effect of a successful `parse.Index.push`. -/
structure PushOk {capacity : Usize} (index next : parse.Index capacity)
    (node : Node) (slot : Usize) : Prop where
  slot_eq : slot = index.len
  len_lt : index.len.val < capacity.val
  len_eq : next.len.val = index.len.val + 1
  len_le : next.len.val ≤ capacity.val
  nodes_eq : next.nodes = Aeneas.Std.Array.set index.nodes index.len node

theorem push_ok_of_eval {capacity : Usize} {index next : parse.Index capacity}
    {node : Node} {slot : Usize}
    (pushed : parse.Index.push index node = ok (.Ok slot, next)) :
    PushOk index next node slot := by
  by_cases full : capacity.val ≤ index.len.val
  · rw [push_full index node full] at pushed
    cases (Prod.mk.inj (ok_injective pushed)).1
  · have room : index.len.val < capacity.val := Nat.lt_of_not_ge full
    have spec := push_room_spec index node room
    rw [pushed, WP.spec_ok] at spec
    exact
      { slot_eq := core.result.Result.Ok.inj spec.statusEq
        len_lt := room
        len_eq := spec.lenVal
        len_le := spec.lenLe
        nodes_eq := spec.nodesEq }

private theorem index_usize_of_mut {α : Type} {n : Usize} {a : Aeneas.Std.Array α n}
    {i : Usize} {v : α} {back : α → Aeneas.Std.Array α n}
    (h : Aeneas.Std.Array.index_mut_usize a i = ok (v, back)) :
    Aeneas.Std.Array.index_usize a i = ok v := by
  simp only [Aeneas.Std.Array.index_mut_usize] at h
  obtain ⟨x, hx, h2⟩ := (bind_returns _ _ _).mp h
  have eq : x = v := congrArg Prod.fst (ok_injective h2)
  exact eq ▸ hx

/-! ### `parse.Index.link` -/

/-- A splice gives the new child the old successor, replaces the object's
last-child index at the end of the chain, and increments the member count. -/
def linkedNodes {capacity : Usize} (nodes : Aeneas.Std.Array Node capacity)
    (parent child successor : Usize) (container member : Node) (newCount : Usize) :
    Aeneas.Std.Array Node capacity :=
  let children := Aeneas.Std.Array.set nodes child { member with next := successor }
  let last := if successor = NO_NODE then child else container.last
  let afterLast := if successor = NO_NODE then
    Aeneas.Std.Array.set children parent { container with last } else children
  Aeneas.Std.Array.set afterLast parent { container with last, members := newCount }

private theorem link_tail {capacity : Usize} (index : parse.Index capacity)
    (nodes : Aeneas.Std.Array Node capacity) (parent child successor newCount : Usize)
    (container member : Node)
    (parentRead : Aeneas.Std.Array.index_usize nodes parent = ok container)
    (childRead : Aeneas.Std.Array.index_usize nodes child = ok member)
    (different : child ≠ parent)
    (increments : container.members + 1#usize = ok newCount) :
    (do
      let (current, putChild) ← Aeneas.Std.Array.index_mut_usize nodes child
      let withLast ←
        if successor = NO_NODE then
          let (currentParent, putParent) ←
            Aeneas.Std.Array.index_mut_usize (putChild { current with next := successor }) parent
          ok (putParent { currentParent with last := child })
        else ok (putChild { current with next := successor })
      let counted ← Aeneas.Std.Array.index_usize withLast parent
      let count ← counted.members + 1#usize
      let (currentParent, putParent) ← Aeneas.Std.Array.index_mut_usize withLast parent
      ok { index with nodes := putParent { currentParent with members := count } }) =
      ok { index with nodes := linkedNodes nodes parent child successor container member newCount } := by
  rw [mutable_lookup nodes child member childRead, bind_ok]
  dsimp only [uncurry]
  have afterChild := lookup_set_other parentRead different { member with next := successor }
  by_cases last : successor = NO_NODE
  · rw [ite_eq_left last]
    rw [mutable_lookup _ _ _ afterChild, bind_ok]
    dsimp only [uncurry]
    have afterLast := lookup_set_same afterChild { container with last := child }
    rw [bind_ok, afterLast, bind_ok, increments, bind_ok, mutable_lookup _ _ _ afterLast, bind_ok]
    simp [linkedNodes, last]
  · rw [ite_eq_right last, bind_ok, afterChild, bind_ok, increments, bind_ok,
      mutable_lookup _ _ _ afterChild, bind_ok]
    simp [linkedNodes, last]

/-- Inserting at the head changes the parent's first link. Inserting after
a predecessor changes that child's next link. The remainder of the splice
has the same array and count effects in either case. -/
theorem link_refines {capacity : Usize} (index : parse.Index capacity)
    (parent child previous newCount : Usize) (container member predecessor : Node)
    (parentRead : Aeneas.Std.Array.index_usize index.nodes parent = ok container)
    (childRead : Aeneas.Std.Array.index_usize index.nodes child = ok member)
    (previousRead : previous ≠ NO_NODE →
      Aeneas.Std.Array.index_usize index.nodes previous = ok predecessor)
    (distinctChild : child ≠ parent)
    (distinctPrevious : previous ≠ NO_NODE → previous ≠ parent ∧ previous ≠ child)
    (increments : container.members + 1#usize = ok newCount) :
    let head := if previous = NO_NODE then
      (Aeneas.Std.Array.set index.nodes parent { container with first := child },
        container.first, { container with first := child })
    else
      (Aeneas.Std.Array.set index.nodes previous { predecessor with next := child },
        predecessor.next, container)
    parse.Index.link index parent child previous =
      ok { index with nodes := linkedNodes head.1 parent child head.2.1 head.2.2 member newCount } := by
  unfold parse.Index.link
  dsimp only
  by_cases first : previous = NO_NODE
  · simp only [first, ↓reduceIte, parentRead, bind_ok,
      mutable_lookup index.nodes parent container parentRead, uncurry]
    let updated := { container with first := child }
    exact link_tail index _ parent child container.first newCount updated member
      (lookup_set_same parentRead updated)
      (lookup_set_other childRead (Ne.symm distinctChild) updated) distinctChild increments
  · have read := previousRead first
    simp only [first, ↓reduceIte, read, bind_ok,
      mutable_lookup index.nodes previous predecessor read, uncurry]
    let updated := { predecessor with next := child }
    exact link_tail index _ parent child predecessor.next newCount container member
      (lookup_set_other parentRead (distinctPrevious first).1 updated)
      (lookup_set_other childRead (distinctPrevious first).2 updated) distinctChild increments

theorem link_preserves_length {capacity : Usize} {index next : parse.Index capacity}
    {parent child previous : Usize}
    (linked : parse.Index.link index parent child previous = ok next) :
    next.len = index.len := by
  unfold parse.Index.link at linked
  obtain ⟨_, _, linked⟩ := (bind_returns _ _ _).mp linked
  obtain ⟨_, _, linked⟩ := (bind_returns _ _ _).mp linked
  obtain ⟨_, _, linked⟩ := (bind_returns _ _ _).mp linked
  obtain ⟨_, _, linked⟩ := (bind_returns _ _ _).mp linked
  obtain ⟨_, _, linked⟩ := (bind_returns _ _ _).mp linked
  obtain ⟨_, _, linked⟩ := (bind_returns _ _ _).mp linked
  have same := ok_injective linked
  rw [← same]

theorem link_child_shape {capacity : Usize} {index next : parse.Index capacity}
    {owner child previous : Usize} {member : Node}
    (stored : Aeneas.Std.Array.index_usize index.nodes child = ok member)
    (distinct : owner ≠ child)
    (linked : parse.Index.link index owner child previous = ok next) :
    ∃ row, Aeneas.Std.Array.index_usize next.nodes child = ok row ∧
      row.parent = member.parent ∧ row.kind = member.kind := by
  unfold parse.Index.link at linked
  obtain ⟨⟨staged, successor⟩, first, linked⟩ := (bind_returns _ _ _).mp linked
  have stagedRead : ∃ row, Aeneas.Std.Array.index_usize staged child = ok row ∧
      row.parent = member.parent ∧ row.kind = member.kind := by
    split at first
    · obtain ⟨_, _, first⟩ := (bind_returns _ _ _).mp first
      obtain ⟨⟨old, back⟩, mutRead, first⟩ := (bind_returns _ _ _).mp first
      have mutEq := mutable_lookup index.nodes owner old (index_usize_of_mut mutRead)
      rw [mutEq] at mutRead
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_injective mutRead)
      have pairEq := ok_injective first
      have stagedEq : staged = Aeneas.Std.Array.set index.nodes owner { old with first := child } :=
        (congrArg Prod.fst pairEq).symm
      rw [stagedEq]
      exact ⟨member, lookup_set_other stored distinct _, rfl, rfl⟩
    · obtain ⟨_, _, first⟩ := (bind_returns _ _ _).mp first
      obtain ⟨⟨old, back⟩, mutRead, first⟩ := (bind_returns _ _ _).mp first
      have readPrev : Aeneas.Std.Array.index_usize index.nodes previous = ok old :=
        index_usize_of_mut mutRead
      have mutEq := mutable_lookup index.nodes previous old readPrev
      rw [mutEq] at mutRead
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_injective mutRead)
      have pairEq := ok_injective first
      have stagedEq : staged = Aeneas.Std.Array.set index.nodes previous { old with next := child } :=
        (congrArg Prod.fst pairEq).symm
      rw [stagedEq]
      by_cases same : previous = child
      · subst previous
        have eqOld : old = member := ok_injective (readPrev.symm.trans stored)
        subst eqOld
        exact ⟨{ old with next := child }, lookup_set_same stored _, rfl, rfl⟩
      · exact ⟨member, lookup_set_other stored same _, rfl, rfl⟩
  obtain ⟨row1, read1, par1, kind1⟩ := stagedRead
  obtain ⟨⟨cur, putChild⟩, mutChild, linked⟩ := (bind_returns _ _ _).mp linked
  have mutEq1 := mutable_lookup staged child row1 read1
  rw [mutEq1] at mutChild
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_injective mutChild)
  have afterChildRead : Aeneas.Std.Array.index_usize
      (Aeneas.Std.Array.set staged child { row1 with next := successor }) child =
      ok { row1 with next := successor } := lookup_set_same read1 _
  obtain ⟨withLast, lastStep, linked⟩ := (bind_returns _ _ _).mp linked
  have afterLastRead : Aeneas.Std.Array.index_usize withLast child = ok { row1 with next := successor } := by
    split at lastStep
    · obtain ⟨⟨p, putP⟩, mutP, lastStep⟩ := (bind_returns _ _ _).mp lastStep
      have readP : Aeneas.Std.Array.index_usize
          (Aeneas.Std.Array.set staged child { row1 with next := successor }) owner = ok p :=
        index_usize_of_mut mutP
      rw [mutable_lookup _ owner p readP] at mutP
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_injective mutP)
      rw [← ok_injective lastStep]
      exact lookup_set_other afterChildRead distinct _
    · rw [← ok_injective lastStep]
      exact afterChildRead
  obtain ⟨_, _, linked⟩ := (bind_returns _ _ _).mp linked
  obtain ⟨_, _, linked⟩ := (bind_returns _ _ _).mp linked
  obtain ⟨⟨p2, putP2⟩, mutP2, linked⟩ := (bind_returns _ _ _).mp linked
  have readP2 : Aeneas.Std.Array.index_usize withLast owner = ok p2 :=
    index_usize_of_mut mutP2
  rw [mutable_lookup withLast owner p2 readP2] at mutP2
  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_injective mutP2)
  rw [← ok_injective linked]
  exact ⟨{ row1 with next := successor }, lookup_set_other afterLastRead distinct _, par1, kind1⟩

/-! ### `parse.Index.close` -/

theorem close_next_err {capacity : Usize} (index : parse.Index capacity)
    (cursor : parse.Cursor) (position : Usize) (isNext : cursor.phase = .Next) :
    parse.Index.close index cursor position = ok (.Err .Syntax, index) := by
  simp [parse.Index.close, isNext]

/-- Decomposed effect of a successful `parse.Index.close`. -/
structure CloseOk {capacity : Usize} (index next : parse.Index capacity)
    (cursor following : parse.Cursor) (position : Usize) where
  not_next : cursor.phase ≠ .Next
  parentNode : Node
  parent_read : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parentNode
  end_pos : Usize
  end_advance : position + 1#usize = ok end_pos
  end_val : end_pos.val = position.val + 1
  next_depth : Usize
  depth_sub : cursor.depth - 1#usize = ok next_depth
  depth_val : next_depth.val = cursor.depth.val - 1
  len_eq : next.len = index.len
  nodes_eq : next.nodes =
    Aeneas.Std.Array.set index.nodes cursor.parent
      { parentNode with span := { parentNode.span with «end» := end_pos } }
  following_eq : following =
    parse.Cursor.mk parentNode.parent end_pos next_depth .After

theorem close_ok_of_eval {capacity : Usize} {index next : parse.Index capacity}
    {cursor following : parse.Cursor} {position : Usize}
    (closed : parse.Index.close index cursor position = ok (.Ok following, next)) :
    Nonempty (CloseOk index next cursor following position) := by
  unfold parse.Index.close at closed
  cases hp : cursor.phase with
  | Next => simp [hp] at closed
  | First | After =>
    simp only [hp, bind_ok, Bool.false_eq_true, ↓reduceIte] at closed
    obtain ⟨endPos, endAdv, closed⟩ := (bind_returns _ _ _).mp closed
    obtain ⟨⟨pNode, putP⟩, mutRead, closed⟩ := (bind_returns _ _ _).mp closed
    have parentRead : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok pNode :=
      index_usize_of_mut mutRead
    rw [mutable_lookup index.nodes cursor.parent pNode parentRead] at mutRead
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_injective mutRead)
    let updated := { pNode with span := { pNode.span with «end» := endPos } }
    have readUpdated := lookup_set_same parentRead updated
    dsimp only [updated] at readUpdated
    simp only [uncurry_apply_pair] at closed
    rw [readUpdated, bind_ok] at closed
    obtain ⟨nextDepth, depthSub, closed⟩ := (bind_returns _ _ _).mp closed
    have depthArith := UScalar.sub_equiv cursor.depth 1#usize
    rw [depthSub] at depthArith
    have pairEq := ok_injective closed
    have folEq := core.result.Result.Ok.inj (congrArg Prod.fst pairEq)
    have nextEq : { index with nodes := index.nodes.set cursor.parent updated } = next :=
      congrArg Prod.snd pairEq
    subst nextEq
    exact
      ⟨{ not_next := by simp [hp]
         parentNode := pNode
         parent_read := parentRead
         end_pos := endPos
         end_advance := endAdv
         end_val := advance_value endAdv
         next_depth := nextDepth
         depth_sub := depthSub
         depth_val := by
           have := depthArith.2.1
           change cursor.depth.val = nextDepth.val + 1 at this
           omega
         len_eq := rfl
         nodes_eq := rfl
         following_eq := folEq.symm }⟩

theorem close_eq_of_ready {capacity : Usize} {index : parse.Index capacity}
    {cursor : parse.Cursor} {position endPos nextDepth : Usize} {parentNode : Node}
    (notNext : cursor.phase ≠ .Next)
    (endAdv : position + 1#usize = ok endPos)
    (parentRead : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parentNode)
    (depthSub : cursor.depth - 1#usize = ok nextDepth) :
    parse.Index.close index cursor position =
      ok (.Ok (parse.Cursor.mk parentNode.parent endPos nextDepth .After),
        { index with
          nodes := Aeneas.Std.Array.set index.nodes cursor.parent
            { parentNode with span := { parentNode.span with «end» := endPos } } }) := by
  let updated := { parentNode with span := { parentNode.span with «end» := endPos } }
  have readUpdated := lookup_set_same parentRead updated
  cases h : cursor.phase with
  | Next => exact (notNext h).elim
  | First | After =>
    simp [parse.Index.close, h, endAdv, mutable_lookup index.nodes cursor.parent parentNode parentRead,
      updated, readUpdated, depthSub]

/-! ### `parse.Index.child` -/

/-- Decomposed stages of a successful `parse.Index.child` call. -/
structure ChildOk {capacity : Usize} (index next : parse.Index capacity) (input : Slice U8)
    (cursor following : parse.Cursor) (position : Usize) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) where
  parent : Node
  start : Usize
  nameSpan : Span
  node : Node
  slot : Usize
  staged : parse.Index capacity
  previous : Usize
  parent_read : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent
  prefix_read : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan))
  parsed : parse.value input start cursor.depth limits mode = ok (.Ok node)
  pushed : parse.Index.push index
    { node with «name» := nameSpan, parent := cursor.parent } =
    ok (.Ok slot, staged)
  predecessor : parse.child_predecessor input staged parent nameSpan mode = ok (.Ok previous)
  linked : parse.Index.link staged cursor.parent slot previous = ok next
  entered : parse.enter slot { node with «name» := nameSpan, parent := cursor.parent }
    cursor.depth = ok following

theorem child_ok_of_eval {capacity : Usize} {index next : parse.Index capacity}
    {input : Slice U8} {cursor following : parse.Cursor} {position : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (added : parse.Index.child index input cursor position limits mode = ok (.Ok following, next)) :
    Nonempty (ChildOk index next input cursor following position limits mode) := by
  unfold parse.Index.child at added
  obtain ⟨parent, parentRead, added⟩ := (bind_returns _ _ _).mp added
  obtain ⟨prefRes, prefRead, added⟩ := (bind_returns _ _ _).mp added
  cases prefRes with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at added
  | Ok prefPair =>
    obtain ⟨start, nameSpan⟩ := prefPair
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at added
    obtain ⟨valRes, valParts, added⟩ := (bind_returns _ _ _).mp added
    cases valRes with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at added
    | Ok valPair =>
      obtain ⟨kind, valSpan⟩ := valPair
      simp only [bind_ok, uncurry_apply_pair] at added
      rw [push_parts_eq_push] at added
      obtain ⟨⟨pushRes, staged⟩, pushEval, added⟩ := (bind_returns _ _ _).mp added
      cases pushRes with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at added
      | Ok slot =>
        simp only [bind_ok, uncurry_apply_pair] at added
        rw [child_predecessor_congr input staged
          { Node.EMPTY with kind := parent.kind, first := parent.first, last := parent.last }
          parent nameSpan mode rfl rfl rfl] at added
        obtain ⟨predRes, predEval, added⟩ := (bind_returns _ _ _).mp added
        cases predRes with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at added
        | Ok previous =>
          simp only [bind_ok] at added
          obtain ⟨linkedIdx, linkEval, added⟩ := (bind_returns _ _ _).mp added
          obtain ⟨enteredCur, enterEval, added⟩ := (bind_returns _ _ _).mp added
          have pairEq := ok_injective added
          have curEq := core.result.Result.Ok.inj (congrArg Prod.fst pairEq)
          have idxEq := congrArg Prod.snd pairEq
          subst curEq idxEq
          let valNode := { Node.EMPTY with kind, span := valSpan }
          exact
            ⟨{ parent := parent
               start := start
               nameSpan := nameSpan
               node := valNode
               slot := slot
               staged := staged
               previous := previous
               parent_read := parentRead
               prefix_read := prefRead
               parsed := value_eq_of_parts_ok valParts
               pushed := pushEval
               predecessor := predEval
               linked := linkEval
               entered := by rw [enter_eq_enter_parts]; exact enterEval }⟩

theorem child_eq_of_stages {capacity : Usize} {index staged next : parse.Index capacity}
    {input : Slice U8} {cursor following : parse.Cursor} {position start slot previous : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {parent : Node} {nameSpan valSpan : Span} {kind : Kind}
    (parentRead : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
    (prefixRead : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan)))
    (partsRead : parse.value_parts input start cursor.depth limits mode = ok (.Ok (kind, valSpan)))
    (pushed : parse.Index.push index
      { Node.EMPTY with kind, span := valSpan, «name» := nameSpan, parent := cursor.parent } =
      ok (.Ok slot, staged))
    (predecessor : parse.child_predecessor input staged parent nameSpan mode = ok (.Ok previous))
    (linked : parse.Index.link staged cursor.parent slot previous = ok next)
    (entered : parse.enter_parts slot kind valSpan.end cursor.parent cursor.depth = ok following) :
    parse.Index.child index input cursor position limits mode = ok (.Ok following, next) := by
  unfold parse.Index.child
  rw [parentRead, bind_ok, prefixRead, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair]
  rw [partsRead, bind_ok]
  simp only [bind_ok, uncurry_apply_pair]
  rw [push_parts_eq_push, pushed, bind_ok]
  simp only [bind_ok, uncurry_apply_pair]
  rw [child_predecessor_congr input staged
    { Node.EMPTY with kind := parent.kind, first := parent.first, last := parent.last }
    parent nameSpan mode rfl rfl rfl, predecessor, bind_ok]
  simp only [bind_ok]
  rw [linked, bind_ok, entered, bind_ok]

theorem child_eq_of_value_stages {capacity : Usize} {index staged next : parse.Index capacity}
    {input : Slice U8} {cursor following : parse.Cursor} {position start slot previous : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {parent node : Node} {nameSpan : Span}
    (parentRead : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
    (prefixRead : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan)))
    (parsed : parse.value input start cursor.depth limits mode = ok (.Ok node))
    (pushed : parse.Index.push index
      { node with «name» := nameSpan, parent := cursor.parent } = ok (.Ok slot, staged))
    (predecessor : parse.child_predecessor input staged parent nameSpan mode = ok (.Ok previous))
    (linked : parse.Index.link staged cursor.parent slot previous = ok next)
    (entered : parse.enter slot { node with «name» := nameSpan, parent := cursor.parent } cursor.depth =
      ok following) :
    parse.Index.child index input cursor position limits mode = ok (.Ok following, next) := by
  obtain ⟨kind, valSpan, partsRead, rfl⟩ := (value_ok_iff ..).mp parsed
  rw [enter_eq_enter_parts] at entered
  exact child_eq_of_stages parentRead prefixRead partsRead pushed predecessor linked entered

theorem child_prefix_err_eq {capacity : Usize} {index : parse.Index capacity} {input : Slice U8}
    {cursor : parse.Cursor} {position : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {parent : Node} {err : fictionet_proto_json.Error}
    (parentRead : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
    (refused : parse.child_prefix input parent position limits mode = ok (.Err err)) :
    parse.Index.child index input cursor position limits mode = ok (.Err err, index) := by
  simp [parse.Index.child, parentRead, refused, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem child_value_err_eq {capacity : Usize} {index : parse.Index capacity} {input : Slice U8}
    {cursor : parse.Cursor} {position start : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {parent : Node} {nameSpan : Span} {err : fictionet_proto_json.Error}
    (parentRead : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
    (prefixRead : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan)))
    (refused : parse.value_parts input start cursor.depth limits mode = ok (.Err err)) :
    parse.Index.child index input cursor position limits mode = ok (.Err err, index) := by
  simp [parse.Index.child, parentRead, prefixRead, refused, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem child_push_err_eq {capacity : Usize} {index staged : parse.Index capacity} {input : Slice U8}
    {cursor : parse.Cursor} {position start : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {parent : Node} {nameSpan valSpan : Span} {kind : Kind}
    {err : fictionet_proto_json.Error}
    (parentRead : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
    (prefixRead : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan)))
    (partsRead : parse.value_parts input start cursor.depth limits mode = ok (.Ok (kind, valSpan)))
    (refused : parse.Index.push index
      { Node.EMPTY with kind, span := valSpan, «name» := nameSpan, parent := cursor.parent } =
      ok (.Err err, staged)) :
    parse.Index.child index input cursor position limits mode = ok (.Err err, staged) := by
  unfold parse.Index.child
  rw [parentRead, bind_ok, prefixRead, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair]
  rw [partsRead, bind_ok]
  simp only [bind_ok, uncurry_apply_pair]
  rw [push_parts_eq_push, refused, bind_ok]
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem child_predecessor_err_eq {capacity : Usize} {index staged : parse.Index capacity}
    {input : Slice U8} {cursor : parse.Cursor} {position start slot : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {parent : Node}
    {nameSpan valSpan : Span} {kind : Kind} {err : fictionet_proto_json.Error}
    (parentRead : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
    (prefixRead : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan)))
    (partsRead : parse.value_parts input start cursor.depth limits mode = ok (.Ok (kind, valSpan)))
    (pushed : parse.Index.push index
      { Node.EMPTY with kind, span := valSpan, «name» := nameSpan, parent := cursor.parent } =
      ok (.Ok slot, staged))
    (refused : parse.child_predecessor input staged parent nameSpan mode = ok (.Err err)) :
    parse.Index.child index input cursor position limits mode = ok (.Err err, staged) := by
  unfold parse.Index.child
  rw [parentRead, bind_ok, prefixRead, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair]
  rw [partsRead, bind_ok]
  simp only [bind_ok, uncurry_apply_pair]
  rw [push_parts_eq_push, pushed, bind_ok]
  simp only [bind_ok, uncurry_apply_pair]
  rw [child_predecessor_congr input staged
    { Node.EMPTY with kind := parent.kind, first := parent.first, last := parent.last }
    parent nameSpan mode rfl rfl rfl, refused, bind_ok]
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Refusal branches of `parse.Index.child`. -/
inductive ChildErr {capacity : Usize} (index next : parse.Index capacity) (input : Slice U8)
    (cursor : parse.Cursor) (position : Usize) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (err : fictionet_proto_json.Error) : Prop where
  | prefix_err (parent : Node)
      (parent_read : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
      (refused : parse.child_prefix input parent position limits mode = ok (.Err err))
      (unchanged : next = index)
  | value_err (parent : Node) (start : Usize) (nameSpan : Span)
      (parent_read : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
      (prefix_read : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan)))
      (refused : parse.value input start cursor.depth limits mode = ok (.Err err))
      (unchanged : next = index)
  | push_err (parent : Node) (start : Usize) (nameSpan : Span) (node : Node)
      (parent_read : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
      (prefix_read : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan)))
      (parsed : parse.value input start cursor.depth limits mode = ok (.Ok node))
      (refused : parse.Index.push index
        { Node.EMPTY with kind := node.kind, span := node.span, «name» := nameSpan, parent := cursor.parent } =
        ok (.Err err, next))
  | predecessor_err (parent : Node) (start : Usize) (nameSpan : Span) (node : Node) (slot : Usize)
      (parent_read : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
      (prefix_read : parse.child_prefix input parent position limits mode = ok (.Ok (start, nameSpan)))
      (parsed : parse.value input start cursor.depth limits mode = ok (.Ok node))
      (pushed : parse.Index.push index
        { Node.EMPTY with kind := node.kind, span := node.span, «name» := nameSpan, parent := cursor.parent } =
        ok (.Ok slot, next))
      (refused : parse.child_predecessor input next parent nameSpan mode = ok (.Err err))

theorem child_err_of_eval {capacity : Usize} {index next : parse.Index capacity}
    {input : Slice U8} {cursor : parse.Cursor} {position : Usize}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {err : fictionet_proto_json.Error}
    (refused : parse.Index.child index input cursor position limits mode = ok (.Err err, next)) :
    ChildErr index next input cursor position limits mode err := by
  unfold parse.Index.child at refused
  obtain ⟨parent, parentRead, refused⟩ := (bind_returns _ _ _).mp refused
  obtain ⟨prefRes, prefRead, refused⟩ := (bind_returns _ _ _).mp refused
  cases prefRes with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at refused
    exact .prefix_err parent parentRead (refused.1 ▸ prefRead) refused.2.symm
  | Ok prefPair =>
    obtain ⟨start, nameSpan⟩ := prefPair
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at refused
    obtain ⟨valRes, valParts, refused⟩ := (bind_returns _ _ _).mp refused
    cases valRes with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at refused
      exact .value_err parent start nameSpan parentRead prefRead
        (value_eq_of_parts_err (refused.1 ▸ valParts)) refused.2.symm
    | Ok valPair =>
      obtain ⟨kind, valSpan⟩ := valPair
      simp only [bind_ok, uncurry_apply_pair] at refused
      rw [push_parts_eq_push] at refused
      obtain ⟨⟨pushRes, staged⟩, pushEval, refused⟩ := (bind_returns _ _ _).mp refused
      cases pushRes with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at refused
        let node := { Node.EMPTY with kind, span := valSpan }
        exact .push_err parent start nameSpan node parentRead prefRead
          (value_eq_of_parts_ok valParts) (by rw [← refused.1, ← refused.2]; exact pushEval)
      | Ok slot =>
        simp only [bind_ok, uncurry_apply_pair] at refused
        rw [child_predecessor_congr input staged
          { Node.EMPTY with kind := parent.kind, first := parent.first, last := parent.last }
          parent nameSpan mode rfl rfl rfl] at refused
        obtain ⟨predRes, predEval, refused⟩ := (bind_returns _ _ _).mp refused
        cases predRes with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at refused
          let node := { Node.EMPTY with kind, span := valSpan }
          exact .predecessor_err parent start nameSpan node slot parentRead prefRead
            (value_eq_of_parts_ok valParts) (refused.2 ▸ pushEval)
            (by rw [← refused.1, ← refused.2]; exact predEval)
        | Ok previous =>
          simp only [bind_ok] at refused
          obtain ⟨_, _, refused⟩ := (bind_returns _ _ _).mp refused
          obtain ⟨_, _, refused⟩ := (bind_returns _ _ _).mp refused
          simp at refused

/-! ### `parse.Index.step` -/

/-- The closing delimiter byte for a container kind. -/
def closeDelimiter (kind : Kind) : U8 :=
  match kind with
  | .Object => 125#u8
  | _ => 93#u8

/-- Successful branches of `parse.Index.step`. -/
inductive StepOk {capacity : Usize} (index next : parse.Index capacity) (input : Slice U8)
    (cursor following : parse.Cursor) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) : Prop where
  | close (position : Usize) (parent : Node) (token : U8)
      (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (parent_read : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
      (byte_read : parse.byte input position = ok token)
      (is_close : token = closeDelimiter parent.kind)
      (closed : parse.Index.close index cursor position = ok (.Ok following, next))
  | child (position : Usize) (parent : Node) (token : U8)
      (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (parent_read : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
      (byte_read : parse.byte input position = ok token)
      (not_close : token ≠ closeDelimiter parent.kind)
      (phase_ok : cursor.phase = .First ∨ cursor.phase = .Next)
      (added : parse.Index.child index input cursor position limits mode = ok (.Ok following, next))
  | comma (position nextPos : Usize) (parent : Node)
      (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (parent_read : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
      (byte_read : parse.byte input position = ok 44#u8)
      (not_close : (44#u8 : U8) ≠ closeDelimiter parent.kind)
      (is_after : cursor.phase = .After)
      (advance : position + 1#usize = ok nextPos)
      (advance_val : nextPos.val = position.val + 1)
      (following_eq : following = { cursor with position := nextPos, phase := .Next })
      (unchanged : next = index)

theorem step_ok_of_eval {capacity : Usize} {index next : parse.Index capacity}
    {input : Slice U8} {cursor following : parse.Cursor}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (step : parse.Index.step index input cursor limits mode = ok (.Ok following, next)) :
    StepOk index next input cursor following limits mode := by
  unfold parse.Index.step at step
  obtain ⟨skipRes, skipped, step⟩ := (bind_returns _ _ _).mp step
  cases skipRes with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
  | Ok position =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
    obtain ⟨parent, parentRead, step⟩ := (bind_returns _ _ _).mp step
    obtain ⟨closeByte, closeEq, step⟩ := (bind_returns _ _ _).mp step
    have hClose : closeByte = closeDelimiter parent.kind := by
      cases hk : parent.kind <;> simp [hk, closeDelimiter] at closeEq ⊢ <;> exact closeEq.symm
    subst hClose
    obtain ⟨token, byteRead, step⟩ := (bind_returns _ _ _).mp step
    by_cases isClose : token = closeDelimiter parent.kind
    · simp only [isClose, ↓reduceIte] at step
      exact .close position parent token skipped parentRead byteRead isClose step
    · simp only [isClose, ↓reduceIte] at step
      cases hp : cursor.phase with
      | First =>
        simp only [hp] at step
        exact .child position parent token skipped parentRead byteRead isClose (Or.inl hp) step
      | Next =>
        simp only [hp] at step
        exact .child position parent token skipped parentRead byteRead isClose (Or.inr hp) step
      | After =>
        simp only [hp] at step
        by_cases isComma : token = 44#u8
        · subst isComma
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at step
          obtain ⟨nextPos, adv, step⟩ := (bind_returns _ _ _).mp step
          have pairEq := ok_injective step
          have curEq := core.result.Result.Ok.inj (congrArg Prod.fst pairEq)
          have idxEq := congrArg Prod.snd pairEq
          exact .comma position nextPos parent skipped parentRead byteRead isClose hp adv
            (advance_value adv) curEq.symm idxEq.symm
        · have neq : (token != 44#u8) = true := by simp [isComma]
          simp [neq] at step

/-- Refusal branches of `parse.Index.step`. -/
inductive StepErr {capacity : Usize} (index next : parse.Index capacity) (input : Slice U8)
    (cursor : parse.Cursor) (limits : fictionet_proto_json.Limits)
    (mode : Spelling) (err : fictionet_proto_json.Error) : Prop where
  | skip_err
      (skipped : parse.skip input cursor.position mode = ok (.Err err))
      (unchanged : next = index)
  | close_err (position : Usize) (parent : Node) (token : U8)
      (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (parent_read : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
      (byte_read : parse.byte input position = ok token)
      (is_close : token = closeDelimiter parent.kind)
      (closed : parse.Index.close index cursor position = ok (.Err err, next))
  | child_err (position : Usize) (parent : Node) (token : U8)
      (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (parent_read : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
      (byte_read : parse.byte input position = ok token)
      (not_close : token ≠ closeDelimiter parent.kind)
      (phase_ok : cursor.phase = .First ∨ cursor.phase = .Next)
      (refused : parse.Index.child index input cursor position limits mode = ok (.Err err, next))
  | comma_err (position : Usize) (parent : Node) (token : U8)
      (skipped : parse.skip input cursor.position mode = ok (.Ok position))
      (parent_read : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
      (byte_read : parse.byte input position = ok token)
      (not_close : token ≠ closeDelimiter parent.kind)
      (is_after : cursor.phase = .After)
      (not_comma : token ≠ 44#u8)
      (err_eq : err = .Syntax)
      (unchanged : next = index)

theorem step_err_of_eval {capacity : Usize} {index next : parse.Index capacity}
    {input : Slice U8} {cursor : parse.Cursor}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {err : fictionet_proto_json.Error}
    (refused : parse.Index.step index input cursor limits mode = ok (.Err err, next)) :
    StepErr index next input cursor limits mode err := by
  unfold parse.Index.step at refused
  obtain ⟨skipRes, skipped, refused⟩ := (bind_returns _ _ _).mp refused
  cases skipRes with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at refused
    exact .skip_err (refused.1 ▸ skipped) refused.2.symm
  | Ok position =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at refused
    obtain ⟨parent, parentRead, refused⟩ := (bind_returns _ _ _).mp refused
    obtain ⟨closeByte, closeEq, refused⟩ := (bind_returns _ _ _).mp refused
    have hClose : closeByte = closeDelimiter parent.kind := by
      cases hk : parent.kind <;> simp [hk, closeDelimiter] at closeEq ⊢ <;> exact closeEq.symm
    subst hClose
    obtain ⟨token, byteRead, refused⟩ := (bind_returns _ _ _).mp refused
    by_cases isClose : token = closeDelimiter parent.kind
    · simp only [isClose, ↓reduceIte] at refused
      exact .close_err position parent token skipped parentRead byteRead isClose refused
    · simp only [isClose, ↓reduceIte] at refused
      cases hp : cursor.phase with
      | First =>
        simp only [hp] at refused
        exact .child_err position parent token skipped parentRead byteRead isClose (Or.inl hp) refused
      | Next =>
        simp only [hp] at refused
        exact .child_err position parent token skipped parentRead byteRead isClose (Or.inr hp) refused
      | After =>
        simp only [hp] at refused
        by_cases isComma : token = 44#u8
        · subst isComma
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at refused
          obtain ⟨_, _, refused⟩ := (bind_returns _ _ _).mp refused
          simp at refused
        · have neq : (token != 44#u8) = true := by simp [isComma]
          simp only [neq, ↓reduceIte, ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at refused
          exact .comma_err position parent token skipped parentRead byteRead isClose hp isComma
            refused.1.symm refused.2.symm

theorem step_close_eq {capacity : Usize} {index : parse.Index capacity} {input : Slice U8}
    {cursor : parse.Cursor} {position : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {parent : Node} {token : U8}
    (skipped : parse.skip input cursor.position mode = ok (.Ok position))
    (parentRead : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
    (byteRead : parse.byte input position = ok token)
    (isClose : token = closeDelimiter parent.kind) :
    parse.Index.step index input cursor limits mode = parse.Index.close index cursor position := by
  unfold parse.Index.step
  rw [skipped, bind_ok]
  cases hk : parent.kind <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch, parentRead, byteRead, isClose, hk, closeDelimiter]

theorem step_child_eq {capacity : Usize} {index : parse.Index capacity} {input : Slice U8}
    {cursor : parse.Cursor} {position : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {parent : Node} {token : U8}
    (skipped : parse.skip input cursor.position mode = ok (.Ok position))
    (parentRead : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
    (byteRead : parse.byte input position = ok token)
    (notClose : token ≠ closeDelimiter parent.kind)
    (phaseOk : cursor.phase = .First ∨ cursor.phase = .Next) :
    parse.Index.step index input cursor limits mode =
      parse.Index.child index input cursor position limits mode := by
  unfold parse.Index.step
  rw [skipped, bind_ok]
  rcases phaseOk with hp | hp <;> cases hk : parent.kind <;> (
    simp only [hk, closeDelimiter] at notClose
    simp [core.result.Result.Insts.CoreOpsTry.branch, parentRead, byteRead, notClose, hk, hp])

theorem step_comma_eq {capacity : Usize} {index : parse.Index capacity} {input : Slice U8}
    {cursor : parse.Cursor} {position nextPos : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {parent : Node}
    (skipped : parse.skip input cursor.position mode = ok (.Ok position))
    (parentRead : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
    (byteRead : parse.byte input position = ok 44#u8)
    (isAfter : cursor.phase = .After)
    (advance : position + 1#usize = ok nextPos) :
    parse.Index.step index input cursor limits mode =
      ok (.Ok { cursor with position := nextPos, phase := .Next }, index) := by
  unfold parse.Index.step
  rw [skipped, bind_ok]
  cases hk : parent.kind <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch, parentRead, byteRead, hk, isAfter, advance]

theorem step_eq_at_skip_err {capacity : Usize} {index : parse.Index capacity} {input : Slice U8}
    {cursor : parse.Cursor} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {err : fictionet_proto_json.Error}
    (skipped : parse.skip input cursor.position mode = ok (.Err err)) :
    parse.Index.step index input cursor limits mode = ok (.Err err, index) := by
  simp [parse.Index.step, skipped, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem step_syntax_err_eq {capacity : Usize} {index : parse.Index capacity} {input : Slice U8}
    {cursor : parse.Cursor} {position : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {parent : Node} {token : U8}
    (skipped : parse.skip input cursor.position mode = ok (.Ok position))
    (parentRead : Aeneas.Std.Array.index_usize index.nodes cursor.parent = ok parent)
    (byteRead : parse.byte input position = ok token)
    (notClose : token ≠ closeDelimiter parent.kind)
    (isAfter : cursor.phase = .After)
    (notComma : token ≠ 44#u8) :
    parse.Index.step index input cursor limits mode = ok (.Err .Syntax, index) := by
  unfold parse.Index.step
  rw [skipped, bind_ok]
  have notCommaVal : token.val ≠ 44 := fun h => notComma (UScalar.eq_of_val_eq h)
  cases hk : parent.kind <;> (
    simp only [hk, closeDelimiter] at notClose
    simp [core.result.Result.Insts.CoreOpsTry.branch, parentRead, byteRead, notClose, hk,
      isAfter, notCommaVal])

end JsonProtoSpec.Runtime

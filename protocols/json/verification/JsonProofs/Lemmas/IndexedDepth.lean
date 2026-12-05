module

public import JsonProofs.Lemmas.ParserMembers

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- Every stored container, even after it closes, has a path of containing
containers shorter than the configured depth limit. -/
def IndexDepth {capacity : Usize} (index : parse.Index capacity) (depthMax : Usize) : Prop :=
  ∀ slot node, slot.val < index.len.val → readNode index slot = ok node →
    node.kind = .Object ∨ node.kind = .Array →
    ∃ depth, ParentPath index node.parent depth ∧ depth < depthMax.val

private theorem IndexDepth.after_frame {capacity : Usize} {index next : parse.Index capacity}
    {edited depthMax : Usize} (before : IndexDepth index depthMax)
    (bound : index.len.val ≤ capacity.val) (frame : MemberFrame index next edited)
    (fresh : ∀ slot node, index.len.val ≤ slot.val → slot.val < next.len.val →
      readNode next slot = ok node → node.kind = .Object ∨ node.kind = .Array →
      ∃ depth, ParentPath next node.parent depth ∧ depth < depthMax.val) :
    IndexDepth next depthMax := by
  intro slot node occupied stored container
  by_cases older : slot.val < index.len.val
  · obtain ⟨prior, found⟩ := node_room (index := index) (older.trans_le bound)
    obtain ⟨row, read, _, parent, _, _, opening⟩ := frame.read slot prior older found
    have same := ok_injective (read.symm.trans stored)
    subst row
    obtain ⟨depth, path, fits⟩ := before slot prior older found (opening.kind ▸ container)
    exact ⟨depth, parent ▸ path.transport frame, fits⟩
  · exact fresh slot node (by omega) occupied stored container

private theorem link_child_shape {capacity : Usize} {index next : parse.Index capacity}
    {owner child previous : Usize} {member : Node}
    (stored : readNode index child = ok member) (distinct : owner ≠ child)
    (linked : parse.Index.link index owner child previous = ok next) :
    ∃ row, readNode next child = ok row ∧ row.parent = member.parent ∧ row.kind = member.kind := by
  unfold parse.Index.link at linked
  obtain ⟨⟨staged, successor⟩, first, linked⟩ := (bind_returns _ _ _).mp linked
  have stagedRead : ∃ row, Aeneas.Std.Array.index_usize staged child = ok row ∧
      row.parent = member.parent ∧ row.kind = member.kind := by
    split at first
    · obtain ⟨node, read, first⟩ := (bind_returns _ _ _).mp first
      rw [mutable_lookup _ _ _ read, bind_ok] at first
      have same := congrArg Prod.fst (ok_injective first)
      dsimp only at same
      rw [← same]
      exact ⟨member, lookup_set_other stored distinct _, rfl, rfl⟩
    · obtain ⟨node, read, first⟩ := (bind_returns _ _ _).mp first
      rw [mutable_lookup _ _ _ read, bind_ok] at first
      have same := congrArg Prod.fst (ok_injective first)
      dsimp only at same
      rw [← same]
      by_cases equal : previous = child
      · subst previous
        have nodeEq := ok_injective (read.symm.trans stored)
        subst node
        exact ⟨_, lookup_set_same stored _, rfl, rfl⟩
      · exact ⟨member, lookup_set_other stored equal _, rfl, rfl⟩
  obtain ⟨row, located, parent, kind⟩ := stagedRead
  dsimp only [uncurry] at linked
  rw [mutable_lookup _ _ _ located, bind_ok] at linked
  dsimp only [uncurry] at linked
  obtain ⟨saved, write, linked⟩ := (bind_returns _ _ _).mp linked
  let childRow := {row with next := successor}
  have updated := lookup_set_same located childRow
  have childRead : Aeneas.Std.Array.index_usize saved child = ok childRow := by
    split at write
    · obtain ⟨⟨_, _⟩, mutableRead, _⟩ := (bind_returns _ _ _).mp write
      unfold Aeneas.Std.Array.index_mut_usize at mutableRead
      obtain ⟨ownerRow, found, _⟩ := (bind_returns _ _ _).mp mutableRead
      rw [mutable_lookup _ _ _ found, bind_ok] at write
      rw [← ok_injective write]
      exact lookup_set_other updated distinct _
    · rw [← ok_injective write]
      exact updated
  obtain ⟨ownerRow, ownerRead, linked⟩ := (bind_returns _ _ _).mp linked
  obtain ⟨_, _, linked⟩ := (bind_returns _ _ _).mp linked
  rw [mutable_lookup _ _ _ ownerRead, bind_ok] at linked
  have result := congrArg parse.Index.nodes (ok_injective linked)
  refine ⟨childRow, ?_, parent, kind⟩
  change Aeneas.Std.Array.index_usize next.nodes child = _
  rw [← result]
  exact lookup_set_other childRead distinct _

private theorem child_depth {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {cursor following : parse.Cursor} {position : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} (before : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (inside : cursor.parent.val < index.len.val)
    (depths : IndexDepth index limits.depth_max)
    (added : parse.Index.child index input cursor position limits mode = ok (.Ok following, next)) :
    IndexDepth next limits.depth_max := by
  obtain ⟨_, _, _, frame, _⟩ := child_refines before inside valid added
  obtain ⟨_, _, _, parsed, slot, staged, _, _, _, valueRead, pushed, _, linked, _⟩ := child_stages added
  obtain ⟨slotEq, length, _, stored, _⟩ := push_reads pushed
  have nextLength := link_preserves_length linked
  have distinct : cursor.parent ≠ slot := by
    intro same
    rw [same, slotEq] at inside
    omega
  obtain ⟨row, rowRead, parent, kind⟩ := link_child_shape stored distinct linked
  refine depths.after_frame before.1 frame ?_
  intro new candidate older occupied loaded container
  have newEq : new = slot := by
    apply UScalar.eq_of_val_eq
    rw [nextLength, length] at occupied
    rw [slotEq]
    omega
  subst new
  have candidateEq := ok_injective (loaded.symm.trans rowRead)
  subst candidate
  change row.parent = cursor.parent at parent
  change row.kind = parsed.kind at kind
  exact ⟨cursor.depth.val, parent.symm ▸ valid.1.transport frame,
    value_depth_room valueRead valid.2 (kind ▸ container)⟩

private theorem step_depth {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {cursor following : parse.Cursor} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (before : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (running : cursor.parent ≠ NO_NODE)
    (depths : IndexDepth index limits.depth_max)
    (step : parse.Index.step index input cursor limits mode = ok (.Ok following, next)) :
    IndexDepth next limits.depth_max := by
  have inside := valid.1.occupied running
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
    · obtain ⟨_, _, _, frame, _, _, _⟩ := close_refines before valid running read step
      have size := (close_progress step).1
      exact depths.after_frame before.1 frame (by intro _ _ older occupied; rw [size] at occupied; omega)
    · cases phase : cursor.phase <;> rw [phase] at step
      · exact child_depth before valid inside depths step
      · exact child_depth before valid inside depths step
      · dsimp only at step
        split at step
        · cases congrArg Prod.fst (ok_injective step)
        · obtain ⟨_, _, returned⟩ := (bind_returns _ _ _).mp step
          have same : index = next := congrArg Prod.snd (ok_injective returned)
          exact same ▸ depths

private theorem ParserSteps.depth {capacity : Usize} {input : Slice U8} {index ending : parse.Index capacity}
    {cursor finalCursor : parse.Cursor} {limits : fictionet_proto_json.Limits}
    (trace : ParserSteps input limits mode index cursor count ending finalCursor)
    (before : IndexMembers input index limits.object_members_max.val)
    (cursorIn : CursorValid index limits.depth_max cursor)
    (depths : IndexDepth index limits.depth_max) : IndexDepth ending limits.depth_max := by
  induction trace with
  | stopped => exact depths
  | continued openContainer step _ ih =>
    obtain ⟨maintained, following⟩ := step_members before cursorIn openContainer step
    exact ih maintained following (step_depth before cursorIn openContainer depths step)

/-- Every returned array and object was opened below the configured depth
limit, measured by its actual ancestor path in the returned index. -/
theorem document_index_depth {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document)) :
    IndexDepth document.index limits.depth_max := by
  obtain ⟨_, root, slot, index, cursor, _, read, pushed, entered, loop⟩ :=
    decode_initial_stages (document_parse_result decoded).2.2
  obtain ⟨initialized, cursorIn, cursorWithin⟩ := initialized_parser read pushed entered
  obtain ⟨slotEq, size, _, stored, _⟩ := push_reads pushed
  have initial : IndexDepth index limits.depth_max := by
    intro used node occupied loaded container
    have uniqueSlot : used = slot := by
      apply UScalar.eq_of_val_eq
      change index.len.val = 1 at size
      change slot = 0#usize at slotEq
      rw [slotEq]
      change used.val = 0
      omega
    subst used
    have same := ok_injective (stored.symm.trans loaded)
    subst node
    have rootParent := (value_empty_member_links read).2.2.2.2
    exact ⟨0, rootParent ▸ .completed, value_depth_room read (Nat.zero_le _) container⟩
  obtain ⟨_, _, _, trace, stop⟩ := decode_loop_trace input limits mode index cursor
    (.Ok document.index) cursorWithin loop
  rcases stop with ⟨_, finished⟩ | ⟨_, _, _, _, refused⟩
  · exact finish_preserves_index finished ▸ trace.depth initialized cursorIn initial
  · cases refused

end JsonProtoSpec.Runtime

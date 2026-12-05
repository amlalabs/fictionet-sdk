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
    obtain ⟨fr⟩ := frame.read slot prior older found
    have same := ok_injective (fr.read.symm.trans stored)
    subst same
    obtain ⟨depth, path, fits⟩ := before slot prior older found (fr.same_opening.kind ▸ container)
    exact ⟨depth, fr.same_parent ▸ path.transport frame, fits⟩
  · exact fresh slot node (by omega) occupied stored container

private theorem child_depth {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {cursor following : parse.Cursor} {position : Usize} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} (before : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (inside : cursor.parent.val < index.len.val)
    (depths : IndexDepth index limits.depth_max)
    (added : parse.Index.child index input cursor position limits mode = ok (.Ok following, next)) :
    IndexDepth next limits.depth_max := by
  obtain ⟨cr⟩ := child_refines before inside valid added
  obtain ⟨st⟩ := child_stages added
  have pr := push_reads st.pushed
  have nextLength := link_preserves_length st.linked
  have distinct : cursor.parent ≠ st.slot := by
    intro same
    rw [same, pr.slot_eq] at inside
    omega
  obtain ⟨row, rowRead, parent, kind⟩ := link_child_shape pr.read_new distinct st.linked
  refine depths.after_frame before.1 cr.frame ?_
  intro new candidate older occupied loaded container
  have newEq : new = st.slot := by
    apply UScalar.eq_of_val_eq
    rw [nextLength, pr.len_val] at occupied
    rw [pr.slot_eq]
    omega
  subst new
  have candidateEq := ok_injective (loaded.symm.trans rowRead)
  subst candidate
  change row.parent = cursor.parent at parent
  change row.kind = st.node.kind at kind
  exact ⟨cursor.depth.val, parent.symm ▸ valid.1.transport cr.frame,
    value_depth_room st.parsed valid.2 (kind ▸ container)⟩

private theorem step_depth {capacity : Usize} {input : Slice U8} {index next : parse.Index capacity}
    {cursor following : parse.Cursor} {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (before : IndexMembers input index limits.object_members_max.val)
    (valid : CursorValid index limits.depth_max cursor) (running : cursor.parent ≠ NO_NODE)
    (depths : IndexDepth index limits.depth_max)
    (step : parse.Index.step index input cursor limits mode = ok (.Ok following, next)) :
    IndexDepth next limits.depth_max := by
  have inside := valid.1.occupied running
  cases step_ok_of_eval step with
  | close _ _ _ _ parentRead _ _ closed =>
    have cr := close_refines before valid running parentRead closed
    have size := (close_progress closed).1
    exact depths.after_frame before.1 cr.frame (by intro _ _ older occupied; rw [size] at occupied; omega)
  | child _ _ _ _ _ _ _ _ added =>
    exact child_depth before valid inside depths added
  | comma _ _ _ _ _ _ _ _ _ _ _ unchanged =>
    exact unchanged ▸ depths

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
  obtain ⟨rootSt⟩ := decode_initial_stages (document_parse_result decoded).2.2
  obtain ⟨initialized, cursorIn, _⟩ := initialized_parser rootSt.parsed rootSt.pushed rootSt.entered
  have pr := push_reads rootSt.pushed
  have initial : IndexDepth rootSt.index limits.depth_max := by
    intro used node occupied loaded container
    have uniqueSlot : used = rootSt.slot := by
      apply UScalar.eq_of_val_eq
      have size : rootSt.index.len.val = 1 := by simpa [emptyIndex] using pr.len_val
      have slotEq : rootSt.slot = 0#usize := pr.slot_eq
      rw [slotEq]
      change used.val = 0
      omega
    subst used
    have same := ok_injective (pr.read_new.symm.trans loaded)
    subst node
    have rootParent := (value_empty_member_links rootSt.parsed).parent
    exact ⟨0, rootParent ▸ .completed, value_depth_room rootSt.parsed (Nat.zero_le _) container⟩
  obtain ⟨tr⟩ := decode_loop_trace input limits mode rootSt.index rootSt.cursor
    (.Ok document.index) rootSt.trace
  cases tr.stop with
  | finished _ finished =>
    exact finish_preserves_index finished ▸ tr.steps.depth initialized cursorIn initial
  | refused _ _ _ _ eqErr => cases eqErr

end JsonProtoSpec.Runtime

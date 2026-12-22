module

public import JsonProofs.Effect.Parser.Decode
import all FictionetProtoJson.Groups.parse_value_end

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- On successful close the translated cursor consumes the closing delimiter
and preserves the number of occupied slots. -/
theorem close_progress {capacity : Usize} {index next : parse.Index capacity}
    {cursor following : parse.Cursor} {position : Usize}
    (closed : parse.Index.close index cursor position = ok (.Ok following, next)) :
    next.len = index.len ∧ following.position.val = position.val + 1 := by
  obtain ⟨ok⟩ := close_ok_of_eval closed
  exact ⟨ok.len_eq, by rw [ok.following_eq]; exact ok.end_val⟩

/-- An object parent at the member limit refuses a new child prefix. -/
theorem child_prefix_at_member_limit (input : Slice U8) (parent : Node) (position : Usize)
    (limits : fictionet_proto_json.Limits) (spelling : Spelling)
    (isObject : parent.kind = .Object) (full : parent.members = limits.object_members_max) :
    parse.child_prefix input parent position limits spelling = ok (.Err .MemberLimit) :=
  child_prefix_member_limit input parent position limits spelling isObject full

/-- Opening a container at the depth limit refuses with `DepthLimit`. -/
theorem container_at_depth_limit (input : Slice U8) (position depth : Usize) (kind : Kind)
    (limits : fictionet_proto_json.Limits) (spelling : Spelling)
    (container : kind = .Object ∨ kind = .Array) (atLimit : depth = limits.depth_max) :
    parse.value_end input position kind depth limits spelling = ok (.Err .DepthLimit) := by
  rcases container with rfl | rfl
  · simp [value_end_object_eq, atLimit]
  · simp [value_end_array_eq, atLimit]

/-- Decomposed stages of a successful `parse.Index.child` call. -/
theorem child_stages {capacity : Usize} {index next : parse.Index capacity}
    {input : Slice U8} {cursor following : parse.Cursor} {position : Usize}
    {limits : fictionet_proto_json.Limits} {spelling : Spelling}
    (added : parse.Index.child index input cursor position limits spelling = ok (.Ok following, next)) :
    Nonempty (ChildOk index next input cursor following position limits spelling) :=
  child_ok_of_eval added

/-- Adding a child increments the index length by one within capacity. -/
theorem child_progress {capacity : Usize} {index next : parse.Index capacity}
    {input : Slice U8} {cursor following : parse.Cursor} {position : Usize}
    {limits : fictionet_proto_json.Limits} {spelling : Spelling}
    (inserted : parse.Index.child index input cursor position limits spelling = ok (.Ok following, next)) :
    next.len.val = index.len.val + 1 ∧ next.len.val ≤ capacity.val := by
  obtain ⟨st⟩ := child_stages inserted
  have push := push_ok_of_eval st.pushed
  have sameLen := link_preserves_length st.linked
  rw [sameLen]
  exact ⟨push.len_eq, push.len_le⟩

/-- A successful outer step either preserves the node count or adds one node
within capacity. -/
theorem step_node_progress {capacity : Usize} {index next : parse.Index capacity}
    {input : Slice U8} {cursor following : parse.Cursor}
    {limits : fictionet_proto_json.Limits} {spelling : Spelling}
    (step : parse.Index.step index input cursor limits spelling = ok (.Ok following, next)) :
    next.len = index.len ∨ (next.len.val = index.len.val + 1 ∧ next.len.val ≤ capacity.val) := by
  cases step_ok_of_eval step with
  | close _ _ _ _ _ _ _ closed => exact Or.inl (close_progress closed).1
  | child _ _ _ _ _ _ _ _ added => exact Or.inr (child_progress added)
  | comma _ _ _ _ _ _ _ _ _ _ _ unchanged => exact Or.inl (congrArg parse.Index.len unchanged)

theorem finish_preserves_index {capacity : Usize} {index final : parse.Index capacity}
    {input : Slice U8} {position : Usize} {spelling : Spelling}
    (finished : parse.finish input index position spelling = ok (.Ok final)) : final = index :=
  ((finish_ok_iff ..).mp finished).1

/-- Every successful run of the outer loop keeps the occupied slot count
between the initial count and the configured capacity. -/
theorem decode_loop_node_bound {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {spelling : Spelling}
    {index final : parse.Index capacity} {cursor : parse.Cursor}
    (bounded : index.len.val ≤ capacity.val)
    (trace : DecodeLoopTrace input limits spelling index cursor (.Ok final)) :
    index.len.val ≤ final.len.val ∧ final.len.val ≤ capacity.val := by
  refine trace.ind_ok (motive := fun index _ =>
      index.len.val ≤ capacity.val → index.len.val ≤ final.len.val ∧ final.len.val ≤ capacity.val)
    (fun _ finished hBound => by rw [finish_preserves_index finished]; exact ⟨Nat.le_refl _, hBound⟩)
    (fun _ stepped _ ih hBound => by
      rcases step_node_progress stepped with same | ⟨advanced, within⟩
      · obtain ⟨remaining, withinFinal⟩ := ih (by rw [same]; exact hBound)
        exact ⟨by rw [← same]; exact remaining, withinFinal⟩
      · obtain ⟨remaining, withinFinal⟩ := ih within
        exact ⟨by omega, withinFinal⟩) bounded

/-- The decoder skips the leading whitespace, reads the root, installs it in
an empty index and enters it before running the outer loop. -/
theorem decode_initial_stages {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {spelling : Spelling} {final : parse.Index capacity}
    (decoded : parse.decode capacity input limits spelling = ok (.Ok final)) :
    Nonempty (DecodeRootOk input limits spelling final) :=
  decode_ok_of_eval decoded

/-- A successful parse contains a root and stays within the fixed node capacity
in either spelling mode. -/
theorem decode_node_bound {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {spelling : Spelling} {final : parse.Index capacity}
    (decoded : parse.decode capacity input limits spelling = ok (.Ok final)) :
    1 ≤ final.len.val ∧ final.len.val ≤ capacity.val := by
  obtain ⟨root⟩ := decode_initial_stages decoded
  have push := push_ok_of_eval root.pushed
  have result := decode_loop_node_bound push.len_le root.trace
  have one : root.index.len.val = 1 := by simpa [emptyIndex] using push.len_eq
  simpa [one] using result

/-- A public decode uses the same source, limits and index as the internal
parse represented by its returned document. -/
theorem document_parse_result {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {spelling : Spelling}
    {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits spelling = ok (.Ok document)) :
    document.input = input ∧ document.limits = limits ∧
      parse.decode capacity input limits spelling = ok (.Ok document.index) := by
  obtain ⟨index, parsed, docEq⟩ := (decode_with_ok_iff ..).mp decoded
  rw [docEq]
  exact ⟨rfl, rfl, parsed⟩

/-- Either public decoding mode produces an index with an occupied root and
at most the configured number of occupied slots. -/
theorem document_node_bound {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {spelling : Spelling}
    {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits spelling = ok (.Ok document)) :
    1 ≤ document.index.len.val ∧ document.index.len.val ≤ capacity.val :=
  decode_node_bound (document_parse_result decoded).2.2

end JsonProtoSpec.Runtime

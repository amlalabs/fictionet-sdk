module

public import FictionetProtoJson.Groups.parse_finish
public import FictionetProtoJson.Groups.encode_Writer
public import FictionetProtoJson.Groups.Error
public import JsonProtoSpec.NameComparison

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

private theorem ok_value {α : Type} {call : Result α} {p : α → Prop}
    (spec : WP.spec call p) : ∃ value, call = ok value ∧ p value := by
  cases call <;> simp_all

private theorem exact_value {α : Type} {call : Result α} {value : α}
    (spec : WP.spec call (· = value)) : call = ok value := by
  obtain ⟨actual, result, equals⟩ := ok_value spec
  exact equals ▸ result

/-- Opening a value with no available node leaves the index exactly as it was. -/
theorem push_full
    {capacity : Usize} (index : parse.Index capacity) (node : Node)
    (full : capacity.val ≤ index.len.val) :
    parse.Index.push index node = ok (.Err .ValueLimit, index) := by
  have h : capacity ≤ index.len := by scalar_tac
  simp [parse.Index.push, h]

/-- A successful append occupies exactly one previously unused node slot. -/
theorem push_room
    {capacity : Usize} (index : parse.Index capacity) (node : Node)
    (room : index.len.val < capacity.val) :
    ∃ next, parse.Index.push index node = ok (.Ok index.len, next) ∧
      next.nodes = Aeneas.Std.Array.set index.nodes index.len node ∧
      next.len.val = index.len.val + 1 ∧ next.len.val ≤ capacity.val := by
  have notFull : ¬ capacity ≤ index.len := by scalar_tac
  have arrayRoom : index.len.val < index.nodes.length := by simpa using room
  have nextFits : index.len.val + 1 ≤ Usize.max := by scalar_tac
  obtain ⟨nodes, update, nodesEq⟩ :=
    ok_value (Aeneas.Std.Array.update_spec index.nodes index.len node arrayRoom)
  obtain ⟨len, increment, lenEq⟩ := ok_value
    (Usize.add_spec (x := index.len) (y := 1#usize) (by simpa using nextFits))
  refine ⟨{nodes, len}, ?_, nodesEq, ?_, ?_⟩
  · simp [parse.Index.push, notFull, update, increment]
  · simpa using lenEq
  · have : len.val = index.len.val + 1 := by simpa using lenEq
    change len.val ≤ capacity.val
    omega

/-- The translated writer enforces both the protocol size and output capacity
before updating a byte. A successful write advances exactly one position. -/
theorem put_room
    (writer : encode.Writer) (byte : U8)
    (limit : writer.position.val < writer.bytes_max.val)
    (room : writer.position.val < writer.output.val.length) :
    ∃ next back, encode.Writer.put writer byte = ok (.Ok (), next, back) ∧
      next.output = Slice.set writer.output writer.position byte ∧
      next.output.val.length = writer.output.val.length ∧
      next.position.val = writer.position.val + 1 ∧ next.position.val ≤ writer.bytes_max.val := by
  have within : ¬ writer.bytes_max ≤ writer.position := by scalar_tac
  have outputRoom : ¬ Slice.len writer.output ≤ writer.position := by scalar_tac
  have nextFits : writer.position.val + 1 ≤ Usize.max := by scalar_tac
  obtain ⟨output, update, outputEq⟩ :=
    ok_value (Slice.update_spec writer.output writer.position byte room)
  obtain ⟨position, increment, positionEq⟩ := ok_value
    (Usize.add_spec (x := writer.position) (y := 1#usize) (by simpa using nextFits))
  refine ⟨{writer with output, position}, fun next => {writer with output := next.output},
    ?_, outputEq, ?_, ?_, ?_⟩
  · simp [encode.Writer.put, within, outputRoom, update, increment]
  · simp [outputEq, Slice.set, Slice.setAtNat]
  · simpa using positionEq
  · have : position.val = writer.position.val + 1 := by simpa using positionEq
    change position.val ≤ writer.bytes_max.val
    omega

/-- An oversize input is refused before the decoder constructs an index. -/
theorem decode_input_limit
    (capacity : Usize) (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (spelling : Spelling) (oversize : limits.input_bytes_max.val < input.val.length) :
    parse.decode capacity input limits spelling = ok (.Err .InputLimit) := by
  have h : limits.input_bytes_max < Slice.len input := by scalar_tac
  simp [parse.decode, h]

/-- The canonical entry point regards every successful result as a view of
exactly the input supplied by its caller, with the original limits. -/
theorem canonical_source
    {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {document : fictionet_proto_json.Document capacity}
    (accepted : decode_canonical capacity input limits = ok (.Ok document)) :
    document.input = input ∧ document.limits = limits := by
  unfold decode_canonical decode_with at accepted
  cases h : parse.decode capacity input limits .Canonical with
  | ret parsed =>
      simp only [h, bind_ok] at accepted
      cases parsed with
      | Ok idx =>
          have branched := exact_value
            (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec
              (E := fictionet_proto_json.Error) idx)
          simp [branched] at accepted
          subst document
          exact ⟨rfl, rfl⟩
      | Err error =>
          have branched := exact_value
            (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := parse.Index capacity) error)
          have residual := exact_value
            (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
              (fictionet_proto_json.Document capacity) (core.convert.FromSame fictionet_proto_json.Error)
              error error rfl)
          simp [branched, residual] at accepted
  | vis instruction continuation =>
      simp [h, bind_vis, vis_not_ok] at accepted
  | div =>
      simp [h] at accepted

/-- Every successfully decoded document stores exactly its configured number
of node slots. The input remains an external borrowed slice. -/
theorem indexed_storage_length
    {capacity : Usize} (document : fictionet_proto_json.Document capacity) :
    document.index.nodes.val.length = capacity.val :=
  Aeneas.Std.Array.property document.index.nodes

/-- The finish stage accepts only if the cursor is at the end after consuming
the whitespace permitted by the selected mode. -/
theorem finish_requires_end
    {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (position last : Usize) (spelling : Spelling)
    (skipped : parse.skip input position spelling = ok (.Ok last)) :
    parse.finish input index position spelling =
      ok (if last = Slice.len input then .Ok index else .Err .Syntax) := by
  have branched := exact_value
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec
      (E := fictionet_proto_json.Error) last)
  simp [parse.finish, skipped, branched]
  split <;> rfl

/-- Either decoder refuses a member that compares equal to the last indexed
name in its object. -/
theorem duplicate_at_last_member
    {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (parent previous : Node) (memberName : Span) (spelling : Spelling)
    (object : parent.kind = .Object) (hasLast : parent.last ≠ NO_NODE)
    (lookup : Aeneas.Std.Array.index_usize index.nodes parent.last = ok previous)
    (equal : lex.compare_strings input previous.name.start memberName.start = ok (.Ok .Equal)) :
    parse.child_predecessor input index parent memberName spelling = ok (.Err .DuplicateName) := by
  have branched := exact_value
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec
      (E := fictionet_proto_json.Error) lex.NameOrder.Equal)
  simp [parse.child_predecessor, object, hasLast, lookup, equal, branched]

/-- In canonical mode the translated predecessor check can append to a
nonempty object exactly when the new decoded name follows the last name. -/
theorem canonical_predecessor_iff
    {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (parent previous : Node) (memberName : Span) (previousBody memberBody : Usize)
    (object : parent.kind = .Object) (hasLast : parent.last ≠ NO_NODE)
    (lookup : Aeneas.Std.Array.index_usize index.nodes parent.last = ok previous)
    (previousAdvance : previous.name.start + 1#usize = ok previousBody)
    (memberAdvance : memberName.start + 1#usize = ok memberBody)
    (previousName : NameScalars input previousBody last)
    (newName : NameScalars input memberBody candidate) :
    (parse.child_predecessor input index parent memberName .Canonical =
      ok (.Ok parent.last)) ↔ NameBefore last candidate := by
  obtain ⟨_, ordered⟩ := translated_quoted_names previous.name.start memberName.start
    previousBody memberBody previousAdvance memberAdvance previousName newName
  have compare := compareNames previousName newName
  have known : lex.compare_strings input previous.name.start memberName.start =
      ok (.Ok (scalarNameOrder last candidate)) := by
    simp [lex.compare_strings, previousAdvance, memberAdvance, compare]
  rw [← ordered, known]
  cases order : scalarNameOrder last candidate <;>
    simp [parse.child_predecessor, object, hasLast, lookup, known, order,
      core.result.Result.Insts.CoreOpsTry.branch]

end JsonProtoSpec.Runtime

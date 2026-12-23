module

public import JsonProofs.Lemmas.ParserBounds
public import JsonProofs.Lemmas.EncodeRefinement
public import FictionetProtoJson.Groups.Error
public import JsonProofs.Lemmas.NameComparison

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

/-- An oversize input is refused before the decoder constructs an index. -/
theorem decode_input_limit
    (capacity : Usize) (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (spelling : Spelling) (oversize : limits.input_bytes_max.val < input.val.length) :
    parse.decode capacity input limits spelling = ok (.Err .InputLimit) :=
  decode_input_limit_eq capacity input limits spelling oversize

/-- The canonical entry point regards every successful result as a view of
exactly the input supplied by its caller, with the original limits. -/
theorem canonical_source
    {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {document : fictionet_proto_json.Document capacity}
    (accepted : decode_canonical capacity input limits = ok (.Ok document)) :
    document.input = input ∧ document.limits = limits := by
  have parsed := document_parse_result
    ((decode_canonical_eq_decode_with capacity input limits).symm.trans accepted)
  exact ⟨parsed.1, parsed.2.1⟩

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
  by_cases atEnd : last = Slice.len input
  · subst atEnd
    rw [ite_eq_left rfl]
    exact (finish_ok_iff ..).mpr ⟨rfl, skipped⟩
  · rw [ite_eq_right atEnd]
    exact finish_trailing_err skipped atEnd

/-- Either decoder refuses a member that compares equal to the last indexed
name in its object. -/
theorem duplicate_at_last_member
    {capacity : Usize} (input : Slice U8) (index : parse.Index capacity)
    (parent previous : Node) (memberName : Span) (spelling : Spelling)
    (object : parent.kind = .Object) (hasLast : parent.last ≠ NO_NODE)
    (lookup : Aeneas.Std.Array.index_usize index.nodes parent.last = ok previous)
    (equal : lex.compare_strings input previous.name.start memberName.start = ok (.Ok .Equal)) :
    parse.child_predecessor input index parent memberName spelling = ok (.Err .DuplicateName) :=
  child_predecessor_object_eq input index parent previous memberName spelling object hasLast lookup equal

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
  have known := compare_strings_eq previous.name.start memberName.start previousBody memberBody
    previousAdvance memberAdvance previousName newName
  rw [← ordered, known]
  cases hOrd : scalarNameOrder last candidate <;> (
    rw [hOrd] at known
    rw [child_predecessor_object_eq input index parent previous memberName .Canonical object hasLast lookup known]
    simp)

end JsonProtoSpec.Runtime

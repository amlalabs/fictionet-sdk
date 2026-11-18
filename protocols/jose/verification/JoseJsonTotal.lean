module

public import JsonProtoSpec.ParserWork
public import JoseSnapshotCodec

@[expose] public section

namespace JoseCodec.JsonChains

open Aeneas Aeneas.Std Result fictionet_proto_json
open JsonProtoSpec.Runtime

/-- From the actual root initialization every structural parse reaches
the finish or reports a Rust refusal. Count includes the terminal entry. -/
theorem initialized_parse_work {capacity : Usize} {input : Slice U8} {limits : Limits}
    {start slot : Usize} {root : Node} {initial : parse.Index capacity} {cursor : parse.Cursor}
    (read : parse.value input start 0#usize limits .Alternate = ok (.Ok root))
    (push : parse.Index.push ⟨Array.repeat capacity Node.EMPTY, 0#usize⟩ root = ok (.Ok slot, initial))
    (enter : parse.enter 0#usize root 0#usize = ok cursor) :
    ∃ outcome count ending finalCursor,
      parse.decode_loop input limits.input_bytes_max limits.depth_max limits.object_members_max
        limits.string_bytes_max .Alternate initial cursor = ok outcome ∧
      ParserSteps input limits .Alternate initial cursor count ending finalCursor ∧
      count + 1 ≤ input.length - cursor.position.val + 1 ∧
      ((finalCursor.parent = NO_NODE ∧ parse.finish input ending finalCursor.position .Alternate = ok outcome) ∨
        (finalCursor.parent ≠ NO_NODE ∧ ∃ error refused,
          parse.Index.step ending input finalCursor limits .Alternate = ok (.Err error, refused) ∧
          outcome = .Err error)) := by
  obtain ⟨initialized, valid, within⟩ := initialized_parser read push enter
  exact decode_loop_attempt_bound input limits .Alternate initial cursor initialized valid within

theorem decode_returns (capacity : Usize) (input : Slice U8) (limits : Limits) :
    ∃ outcome, fictionet_proto_json.decode capacity input limits = ok outcome :=
  decode_total capacity input limits .Alternate

/-- The scalar comparisons of all successful JSON structural steps in
a JOSE snapshot share the same budget as the underlying decoder. -/
theorem snapshot_name_work {capacity : Usize} {input : Slice U8} {limits : Limits}
    {snapshot : fictionet_proto_jose.indexed.IndexedObject capacity}
    (parsed : fictionet_proto_jose.indexed.object capacity input limits = ok (.Ok snapshot)) :
    ∃ document index first last work,
      fictionet_proto_json.decode capacity input limits = ok (.Ok document) ∧
      ParserNameWork input limits .Alternate index first work document.index last ∧
      work ≤ input.length * ((min capacity.val limits.object_members_max.val + 1) *
        (limits.string_bytes_max.val + 1)) := by
  obtain ⟨document, _, decoded, _, _⟩ :=
    (translated_object_acceptance capacity input limits).mp ⟨snapshot, parsed⟩
  obtain ⟨index, first, last, work, charged, bound⟩ := document_name_work_bound
    (show decode_with capacity input limits .Alternate = ok (.Ok document) from decoded)
  exact ⟨document, index, first, last, work, decoded, charged, bound⟩

/-- The JOSE adapter returns either a bounded object snapshot or a Rust
error for every input and configuration. -/
theorem snapshot_object_returns (capacity : Usize) (input : Slice U8) (limits : Limits) :
    ∃ outcome, fictionet_proto_jose.indexed.object capacity input limits = ok outcome := by
  obtain ⟨outcome, read⟩ := decode_returns capacity input limits
  cases outcome with
  | Err error => cases error <;> simp [fictionet_proto_jose.indexed.object, read]
  | Ok doc =>
    obtain ⟨_, fits, root, accessor, _⟩ := translated_json_root read
    cases kind : root.kind
    case Object =>
      obtain ⟨result, copied, _⟩ := translated_object_of_json input limits doc root read fits accessor kind
      exact ⟨.Ok result, copied⟩
    all_goals simp [fictionet_proto_jose.indexed.object, read, accessor, Node.impl.kind, kind]

end JoseCodec.JsonChains

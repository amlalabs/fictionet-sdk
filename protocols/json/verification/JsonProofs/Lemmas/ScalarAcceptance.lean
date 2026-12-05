module

public import JsonProofs.Lemmas.IndexedAcceptance
public import JsonProofs.Lemmas.ParserStepReadiness
public import JsonProofs.Lemmas.ParserValueReadiness
public import JsonProofs.Lemmas.ScalarWireAgreement
public import JsonProofs.Lemmas.GrammarNames
import all JsonProtoSpec.Grammar
import all JsonProofs.Lemmas.Interface

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem scalar_token_shape {limits : fictionet_proto_json.Limits} {capacity : Usize}
    {canonical : Bool} {tokens : List Token} {value : Value} {count : Nat}
    (grammar : JsonProtoSpec.Document tokens value) (scalar : IsScalarValue value)
    (fits : Fits (profileLimits limits capacity) canonical 0 value count) :
    ∃ token kind, tokens = [token] ∧ tokenValueKind token = some kind ∧
      tokenValueFits limits 0#usize token ∧ kind ≠ .Object ∧ kind ≠ .Array := by
  obtain ⟨_, read⟩ := grammar
  cases read
  case null => exact ⟨.null, .Null, rfl, rfl, trivial, Kind.noConfusion, Kind.noConfusion⟩
  case boolean value =>
    cases value
    · exact ⟨.boolean false, .False, rfl, rfl, trivial, Kind.noConfusion, Kind.noConfusion⟩
    · exact ⟨.boolean true, .True, rfl, rfl, trivial, Kind.noConfusion, Kind.noConfusion⟩
  case number => exact ⟨_, .Number, rfl, rfl, trivial, Kind.noConfusion, Kind.noConfusion⟩
  case string =>
    cases fits with
    | string valid => exact ⟨_, .String, rfl, rfl, valid, Kind.noConfusion, Kind.noConfusion⟩
  case array | object => exact scalar.elim

private theorem scalar_equivalent_eq (scalar : IsScalarValue wire)
    (equivalent : Equivalent wire indexed) : wire = indexed := by
  cases equivalent <;> first | rfl | exact scalar.elim

/-- Every independently accepted bounded scalar document reaches the public
decoder in its selected mode, with that exact value in the root slot. -/
theorem scalar_acceptance_complete {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {canonical : Bool} {value : Value}
    (accepted : Accepts (profileLimits limits capacity) canonical (inputByteArray input) value)
    (scalar : IsScalarValue value) :
    ∃ document, decode_with capacity input limits (if canonical then .Canonical else .Alternate) = ok (.Ok document) ∧
      document.index.len.val = 1 ∧ IndexedValue input document.index 0#usize value := by
  obtain ⟨inputRoom, chars, tokens, count, source, lexed, grammar, bounded, fits⟩ := acceptance_source accepted
  obtain ⟨token, kind, tokenList, hasKind, tokenFits, noObject, noArray⟩ := scalar_token_shape grammar scalar fits
  subst tokens
  have space : 0 < capacity.val := (fits_positive_count fits).trans_le bounded
  obtain ⟨start, body, tail, byte, leading, wire, _, first, trailing, _⟩ := lexed_next_ready lexed source
  obtain ⟨root, parsed, opened, remaining⟩ := parse_value_prefix_ready first hasKind tokenFits wire
  let mode : Spelling := if canonical then .Canonical else .Alternate
  let initial : parse.Index capacity := ⟨Aeneas.Std.Array.repeat capacity Node.EMPTY, 0#usize⟩
  obtain ⟨index, reserved, _, one, _⟩ := push_room initial root space
  have parent := (value_empty_member_links parsed).2.2.2.2
  let cursor : parse.Cursor := ⟨NO_NODE, root.span.end, 0#usize, .After⟩
  have entered : parse.enter 0#usize root 0#usize = ok cursor := by
    have notObject : root.kind ≠ .Object := opened.symm ▸ noObject
    have notArray : root.kind ≠ .Array := opened.symm ▸ noArray
    unfold parse.enter
    cases read : root.kind <;> first
      | exact (notObject read).elim
      | exact (notArray read).elim
      | simp only [parse.enter_parts, cursor, parent]
  have trailingSkip := lexed_end_ready trailing (value_progress parsed).2.2 remaining
  have decoded := decode_trace_ready (mode := mode) inputRoom leading parsed
    (show parse.Index.push initial root = ok (.Ok 0#usize, index) from reserved) entered
    (ParserSteps.stopped (index := index) (cursor := cursor)) rfl trailingSkip
  refine ⟨⟨input, index, limits⟩, decoded, one, ?_⟩
  cases canonical with
  | false =>
    have general : fictionet_proto_json.decode capacity input limits = ok (.Ok ⟨input, index, limits⟩) := decoded
    obtain ⟨wireValue, indexed, independently, found, equivalent⟩ := general_decode_accepts general
    have same := accepts_unique independently accepted
    subst wireValue
    exact (scalar_equivalent_eq scalar equivalent).symm ▸ found
  | true =>
    have canonical : decode_canonical capacity input limits = ok (.Ok ⟨input, index, limits⟩) := decoded
    obtain ⟨actual, independently, indexed⟩ := canonical_decode_accepts canonical
    exact accepts_unique independently accepted ▸ indexed

end JsonProtoSpec.Runtime

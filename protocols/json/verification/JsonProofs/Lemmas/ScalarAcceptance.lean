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

private structure ScalarTokenShape (limits : fictionet_proto_json.Limits) (tokens : List Token) where
  token : Token
  kind : Kind
  tokens_eq : tokens = [token]
  has_kind : tokenValueKind token = some kind
  fits : tokenValueFits limits 0#usize token
  not_object : kind ≠ .Object
  not_array : kind ≠ .Array

private theorem scalar_token_shape {limits : fictionet_proto_json.Limits} {capacity : Usize}
    {canonical : Bool} {tokens : List Token} {value : Value} {count : Nat}
    (grammar : JsonProtoSpec.Document tokens value) (scalar : IsScalarValue value)
    (fits : Fits (profileLimits limits capacity) canonical 0 value count) :
    Nonempty (ScalarTokenShape limits tokens) := by
  obtain ⟨_, read⟩ := grammar
  cases read
  case null =>
    exact ⟨{
      token := .null
      kind := .Null
      tokens_eq := rfl
      has_kind := rfl
      fits := trivial
      not_object := Kind.noConfusion
      not_array := Kind.noConfusion
    }⟩
  case boolean value =>
    cases value
    · exact ⟨{
        token := .boolean false
        kind := .False
        tokens_eq := rfl
        has_kind := rfl
        fits := trivial
        not_object := Kind.noConfusion
        not_array := Kind.noConfusion
      }⟩
    · exact ⟨{
        token := .boolean true
        kind := .True
        tokens_eq := rfl
        has_kind := rfl
        fits := trivial
        not_object := Kind.noConfusion
        not_array := Kind.noConfusion
      }⟩
  case number =>
    exact ⟨{
      token := _
      kind := .Number
      tokens_eq := rfl
      has_kind := rfl
      fits := trivial
      not_object := Kind.noConfusion
      not_array := Kind.noConfusion
    }⟩
  case string =>
    cases fits with
    | string valid =>
      exact ⟨{
        token := _
        kind := .String
        tokens_eq := rfl
        has_kind := rfl
        fits := valid
        not_object := Kind.noConfusion
        not_array := Kind.noConfusion
      }⟩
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
  obtain ⟨src⟩ := acceptance_source accepted
  obtain ⟨st⟩ := scalar_token_shape src.grammar scalar src.fits
  have space : 0 < capacity.val := (fits_positive_count src.fits).trans_le src.bounded
  obtain ⟨nxt⟩ := lexed_next_ready (st.tokens_eq ▸ src.lexed) src.source
  obtain ⟨root, parsed, opened, remaining⟩ := parse_value_prefix_ready nxt.head st.has_kind st.fits nxt.wire
  let mode : Spelling := if canonical then .Canonical else .Alternate
  obtain ⟨pRoom⟩ := push_room (emptyIndex capacity) root space
  have parent := (value_empty_member_links parsed).parent
  let cursor : parse.Cursor := parse.Cursor.mk NO_NODE root.span.end 0#usize .After
  have entered : parse.enter 0#usize root 0#usize = ok cursor := by
    have notObject : root.kind ≠ .Object := opened.symm ▸ st.not_object
    have notArray : root.kind ≠ .Array := opened.symm ▸ st.not_array
    rw [enter_eq_enter_parts, enter_parts_scalar_eq notObject notArray, parent]
  have trailingSkip := lexed_end_ready nxt.rest (value_progress parsed).2.2 remaining
  have decoded := decode_trace_ready (mode := mode) src.input_room nxt.skipped parsed
    (show parse.Index.push (emptyIndex capacity) root = ok (.Ok 0#usize, pRoom.next) from pRoom.pushed) entered
    (ParserSteps.stopped (index := pRoom.next) (cursor := cursor)) rfl trailingSkip
  refine ⟨Document.mk input pRoom.next limits, decoded, by simpa [emptyIndex] using pRoom.len_val, ?_⟩
  cases canonical with
  | false =>
    have general : fictionet_proto_json.decode capacity input limits = ok (.Ok (Document.mk input pRoom.next limits)) :=
      (decode_eq_decode_with capacity input limits).trans decoded
    obtain ⟨wireValue, indexed, h⟩ := general_decode_accepts_ok general
    have same := accepts_unique h.accepted accepted
    subst wireValue
    exact (scalar_equivalent_eq scalar h.agreement).symm ▸ h.found
  | true =>
    have canonical : decode_canonical capacity input limits = ok (.Ok (Document.mk input pRoom.next limits)) :=
      (decode_canonical_eq_decode_with capacity input limits).trans decoded
    obtain ⟨actual, independently, indexed⟩ := canonical_decode_accepts canonical
    exact accepts_unique independently accepted ▸ indexed

end JsonProtoSpec.Runtime

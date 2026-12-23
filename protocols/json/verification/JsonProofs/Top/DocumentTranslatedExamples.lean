module

import all JsonProofs.Lemmas.ParserTotal
import all JsonProofs.Lemmas.ParserWhitespace
import all JsonProofs.Lemmas.EncoderValue
import all JsonProofs.Lemmas.Render
import JsonProofs.Lemmas.ScalarAcceptance
import JsonProofs.Effect.Parser.Decode
public import JsonProofs.Lemmas.GrammarNames
import all JsonProtoSpec.Grammar
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProtoSpec.Lexical
public import FictionetProtoJson.Groups.Document
public import FictionetProtoJson.Groups.Kind
public import FictionetProtoJson.Groups.Limits
public import FictionetProtoJson.Groups.NO_NODE
public import FictionetProtoJson.Groups.Node_EMPTY
public import FictionetProtoJson.Groups.Span
public import FictionetProtoJson.Groups.decode
public import FictionetProtoJson.Groups.decode_canonical
public import FictionetProtoJson.Groups.parse_Index_child
public import FictionetProtoJson.Groups.parse_Index_close
public import FictionetProtoJson.Groups.parse_Index_push
public import FictionetProtoJson.Groups.parse_Index_step
public import FictionetProtoJson.Groups.parse_NO_NAME
public import FictionetProtoJson.Groups.parse_Phase
public import FictionetProtoJson.Groups.parse_byte
public import FictionetProtoJson.Groups.parse_child_prefix
public import FictionetProtoJson.Groups.parse_decode_loop
public import FictionetProtoJson.Groups.parse_enter
public import FictionetProtoJson.Groups.parse_finish
public import FictionetProtoJson.Groups.parse_skip_loop
public import FictionetProtoJson.Groups.parse_value
public import FictionetProtoJson.Groups.parse_value_end
public import FictionetProtoJson.Groups.parse_value_parts

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private def emptyArray : Slice U8 := Slice.from [91#u8, 93#u8] (by simp; scalar_tac)

private def unclosedArray : Slice U8 := Slice.from [91#u8] (by simp; scalar_tac)

private def spacedNull : Slice U8 :=
  Slice.from [9#u8, 110#u8, 117#u8, 108#u8, 108#u8, 13#u8] (by simp; scalar_tac)

private def limits : fictionet_proto_json.Limits :=
  fictionet_proto_json.Limits.mk 2#usize 1#usize 0#usize 0#usize

private def root : Node := {Node.EMPTY with kind := .Array, span := Span.mk 0#usize 1#usize}

private def cursor : parse.Cursor := parse.Cursor.mk 0#usize 1#usize 1#usize .First

private def initial : parse.Index 1#usize := emptyIndex 1#usize

private theorem skips_at_nonspace {input : Slice U8} {position : Usize}
    (nonspace : ¬ WhitespaceAt input position.val) :
    parse.skip input position .Canonical = ok (.Ok position) := by
  obtain ⟨outcome, skipped, evidence⟩ := ok_value (skip_spec input position .Canonical)
  cases outcome with
  | Err _ => exact (nonspace evidence.2.2).elim
  | Ok ending => exact evidence.canonical_eq rfl ▸ skipped

private theorem skip_oracle (input : Slice U8) (offset : Usize)
    (nonspace : (input.val[offset.val]?.map jsonWhitespace).getD false = false) :
    parse.skip input offset .Canonical = ok (.Ok offset) := by
  apply skips_at_nonspace
  intro ⟨byte, atOffset, space⟩
  simp [atOffset, space] at nonspace

private theorem byte_oracle (input : Slice U8) (offset : Usize) :
    parse.byte input offset = ok (input.val[offset.val]?.getD 0#u8) := by
  obtain ⟨byte, read, exactByte⟩ := ok_value (parser_byte_spec input offset)
  exact exactByte ▸ read

private theorem add_oracle (left right value : Usize) (same : left.val + right.val = value.val) :
    left + right = ok value := by
  obtain ⟨result, added, exactSum⟩ := ok_value (Usize.add_spec (x := left) (y := right) (by rw [same]; scalar_tac))
  exact UScalar.eq_of_val_eq (exactSum.trans same) ▸ added

private theorem enters : parse.enter 0#usize root 0#usize = ok cursor := by
  rw [enter_eq_enter_parts]
  exact enter_parts_array_eq (add_oracle 0#usize 1#usize 1#usize rfl)

private theorem value_root (input : Slice U8) (first : input.val[0]? = some 91#u8) :
    parse.value input 0#usize 0#usize limits .Canonical = ok (.Ok root) := by
  have head : parse.byte input 0#usize = ok 91#u8 := by simpa [first] using byte_oracle input 0#usize
  have valEnd : parse.value_end input 0#usize .Array 0#usize limits .Canonical = ok (.Ok 1#usize) := by
    rw [value_end_array_eq]
    simp [limits, add_oracle 0#usize 1#usize 1#usize rfl]
  exact value_eq_of_parts_ok (value_parts_of_end_ok head rfl valEnd)

/-- The actual translated decoder closes an empty root container and returns
the occupied root with its full source span. -/
private theorem accepts_empty_array : ∃ document : fictionet_proto_json.Document 1#usize,
    decode_canonical 1#usize emptyArray limits = ok (.Ok document) ∧
    document.index.len.val = 1 ∧
    readNode document.index 0#usize = ok {root with span := Span.mk 0#usize 2#usize} := by
  obtain ⟨pRoom⟩ := push_room initial root (by decide +kernel)
  have pushed : parse.Index.push initial root = ok (.Ok 0#usize, pRoom.next) := pRoom.pushed
  have pr := push_reads pushed
  have read : Aeneas.Std.Array.index_usize pRoom.next.nodes 0#usize = ok root := pr.read_new
  let closedRoot := {root with span := Span.mk 0#usize 2#usize}
  let closedIndex := {pRoom.next with nodes := Aeneas.Std.Array.set pRoom.next.nodes 0#usize closedRoot}
  let finalCursor : parse.Cursor := parse.Cursor.mk NO_NODE 2#usize 0#usize .After
  have readable := lookup_set_same read closedRoot
  have noSpace := skip_oracle emptyArray 1#usize (by decide +kernel)
  have rightBracket : parse.byte emptyArray 1#usize = ok 93#u8 := byte_oracle emptyArray 1#usize
  have finalSkip := skip_oracle emptyArray 2#usize (by decide +kernel)
  have depthZero : 1#usize - 1#usize = ok 0#usize := by
    obtain ⟨result, decreased, zero, _⟩ := ok_value
      (Usize.sub_spec (x := 1#usize) (y := 1#usize) (by decide +kernel))
    have resultZero : result = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
    exact resultZero ▸ decreased
  have rootParent : root.parent = NO_NODE := Node_EMPTY_parent
  have closedEval : parse.Index.close pRoom.next cursor 1#usize = ok (.Ok finalCursor, closedIndex) := by
    have h := close_eq_of_ready (index := pRoom.next) (cursor := cursor) (position := 1#usize)
      (endPos := 2#usize) (nextDepth := 0#usize) (parentNode := root)
      (by intro h; cases h) (add_oracle 1#usize 1#usize 2#usize rfl) read depthZero
    simpa [cursor, root, finalCursor, closedIndex, closedRoot, rootParent, Node_EMPTY_parent] using h
  have step : parse.Index.step pRoom.next emptyArray cursor limits .Canonical = ok (.Ok finalCursor, closedIndex) := by
    rw [step_close_eq noSpace read rightBracket (by decide)]
    exact closedEval
  have full : Slice.len emptyArray = 2#usize := by decide +kernel
  have fin : parse.finish emptyArray closedIndex finalCursor.position .Canonical = ok (.Ok closedIndex) :=
    (finish_ok_iff emptyArray closedIndex closedIndex finalCursor.position .Canonical).mpr
      ⟨rfl, full ▸ finalSkip⟩
  have notSentinel : cursor.parent ≠ NO_NODE := slot_not_sentinel_of_lt (bound := 1#usize) (by decide +kernel)
  have loopTrace : DecodeLoopTrace emptyArray limits .Canonical pRoom.next cursor (.Ok closedIndex) :=
    .step_ok notSentinel step (.done rfl fin)
  have skipStart := skip_oracle emptyArray 0#usize (by decide +kernel)
  have completed : parse.decode 1#usize emptyArray limits .Canonical = ok (.Ok closedIndex) :=
    decode_eq_of_root_trace (by decide +kernel) skipStart (value_root emptyArray (by decide +kernel))
      pushed enters loopTrace
  have one : closedIndex.len.val = 1 := by simpa [closedIndex, initial, emptyIndex] using pRoom.len_val
  refine ⟨Document.mk emptyArray closedIndex limits, ?_, one, readable⟩
  rw [decode_canonical_eq_decode_with]
  exact (decode_with_ok_iff 1#usize emptyArray limits .Canonical
    (Document.mk emptyArray closedIndex limits)).mpr ⟨closedIndex, completed, rfl⟩

example : ∃ document : fictionet_proto_json.Document 1#usize,
    decode_canonical 1#usize emptyArray limits = ok (.Ok document) ∧
    Nonempty (DocumentTokens emptyArray limits .Canonical document.index [.leftBracket, .rightBracket]) := by
  obtain ⟨document, decoded, _, _⟩ := accepts_empty_array
  obtain ⟨wg⟩ := canonical_decode_wire_grammar decoded
  have source : sourceSuffix emptyArray 0#usize = wireBytes "[]".toList := rfl
  have sameText := Option.some.inj (wg.utf8.symm.trans (source_utf8 source))
  have independent : canonicalTokens (String.ofList "[]".toList).toList = some [.leftBracket, .rightBracket] := rfl
  have sameTokens := Option.some.inj ((sameText ▸ wg.lexed).symm.trans independent)
  exact ⟨document, decoded, ⟨sameTokens ▸ wg.observed⟩⟩

example : ∃ document : fictionet_proto_json.Document 1#usize,
    decode_canonical 1#usize emptyArray limits = ok (.Ok document) ∧
    Canonical (profileLimits limits 1#usize) (inputByteArray emptyArray) (.array []) ∧
    IndexedValue emptyArray document.index 0#usize (.array []) := by
  obtain ⟨document, decoded, _, _⟩ := accepts_empty_array
  obtain ⟨value, accepted, indexed⟩ := canonical_decode_accepts decoded
  obtain ⟨text, tokens, dw⟩ := accepted.decoded
  have source : sourceSuffix emptyArray 0#usize = wireBytes "[]".toList := rfl
  have textEq := Option.some.inj (dw.utf8.symm.trans (source_utf8 source))
  subst text
  have independent : canonicalTokens (String.ofList "[]".toList).toList = some [.leftBracket, .rightBracket] := rfl
  have sameTokens := Option.some.inj (dw.lexed.symm.trans independent)
  subst tokens
  have sameValue := document_unique dw.document
    (⟨2, .array .emptyItems⟩ : JsonProtoSpec.Document [.leftBracket, .rightBracket] (.array []))
  subst value
  exact ⟨document, decoded, accepted, indexed⟩

/-- The complete general decoder accepts a scalar with independent leading
and trailing whitespace, using the same one-node budget as canonical null. -/
example : ∃ document : fictionet_proto_json.Document 1#usize,
    fictionet_proto_json.decode 1#usize spacedNull (fictionet_proto_json.Limits.mk 6#usize 0#usize 0#usize 0#usize) = ok (.Ok document) ∧
    document.index.len.val = 1 ∧ IndexedValue spacedNull document.index 0#usize .null := by
  let caps : fictionet_proto_json.Limits := fictionet_proto_json.Limits.mk 6#usize 0#usize 0#usize 0#usize
  have wire : sourceSuffix spacedNull 0#usize = wireBytes "\tnull\r".toList := rfl
  have accepted : General (profileLimits caps 1#usize) (inputByteArray spacedNull) .null := {
    size_le := by decide
    decoded := ⟨String.ofList "\tnull\r".toList, [.null], {
      utf8 := source_utf8 wire
      lexed := rfl
      document := ⟨1, .null⟩
    }⟩
    within := ⟨1, by decide, .null⟩
  }
  rw [decode_eq_decode_with]
  exact scalar_acceptance_complete accepted trivial

/-- The same two-byte array is the exact payload of the translated encoder
for its decoded semantic tree. -/
example : ∃ document : fictionet_proto_json.Document 1#usize,
    decode_canonical 1#usize emptyArray limits = ok (.Ok document) ∧
    IndexedValue emptyArray document.index 0#usize (.array []) ∧
    DocumentEmits document emptyArray emptyArray.val := by
  obtain ⟨document, decoded, _, read⟩ := accepts_empty_array
  have meaning : IndexedValue emptyArray document.index 0#usize (.array []) := by
    refine .array read rfl ?_ (by simp) .nil
    have first : ({root with span := Span.mk 0#usize 2#usize} : Node).first = NO_NODE := Node_EMPTY_first
    rw [first]
    exact .empty
  have decodedWith : decode_with 1#usize emptyArray limits .Canonical = ok (.Ok document) := by
    rw [← decode_canonical_eq_decode_with]; exact decoded
  obtain ⟨payload, exactBytes, emitted⟩ := encode_indexed_value decodedWith meaning
  have sameOctets : List.map (fun byte : U8 => UInt8.ofNat byte.val) payload =
      List.map (fun byte : U8 => UInt8.ofNat byte.val) emptyArray.val := by
    rw [exactBytes, render_array_ordered]
    rfl
  have injective : Function.Injective (fun byte : U8 => UInt8.ofNat byte.val) := by
    intro left right same
    apply UScalar.eq_of_val_eq
    have leftFits : left.val < 256 := by scalar_tac
    have rightFits : right.val < 256 := by scalar_tac
    have natural := congrArg UInt8.toNat same
    simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt leftFits, Nat.mod_eq_of_lt rightFits] using natural
  have same := List.map_injective_iff.mpr injective sameOctets
  subst payload
  exact ⟨document, decoded, meaning, emitted emptyArray (by decide +kernel) (by decide +kernel)⟩

/-- The actual translated decoder refuses an unmatched root opener. -/
example : decode_canonical 1#usize unclosedArray limits = ok (.Err .Syntax) := by
  obtain ⟨pRoom⟩ := push_room initial root (by decide +kernel)
  have pushed : parse.Index.push initial root = ok (.Ok 0#usize, pRoom.next) := pRoom.pushed
  have pr := push_reads pushed
  have read : Aeneas.Std.Array.index_usize pRoom.next.nodes 0#usize = ok root := pr.read_new
  have skipEnd := skip_oracle unclosedArray 1#usize (by decide +kernel)
  have atEnd : parse.byte unclosedArray 1#usize = ok 0#u8 := byte_oracle unclosedArray 1#usize
  have valueRefused : parse.value_parts unclosedArray 1#usize 1#usize limits .Canonical = ok (.Err .Syntax) := by
    rw [value_parts_at_byte atEnd]
    rfl
  have prefOk : parse.child_prefix unclosedArray root 1#usize limits .Canonical = ok (.Ok (1#usize, parse.NO_NAME)) :=
    child_prefix_non_object unclosedArray root 1#usize limits .Canonical (by intro h; cases h)
  have childRefused : parse.Index.child pRoom.next unclosedArray cursor 1#usize limits .Canonical =
      ok (.Err .Syntax, pRoom.next) :=
    child_value_err_eq read prefOk valueRefused
  have refused : parse.Index.step pRoom.next unclosedArray cursor limits .Canonical =
      ok (.Err .Syntax, pRoom.next) := by
    rw [step_child_eq skipEnd read atEnd (by decide) (Or.inl rfl)]
    exact childRefused
  have notSentinel : cursor.parent ≠ NO_NODE := slot_not_sentinel_of_lt (bound := 1#usize) (by decide +kernel)
  have loopTrace : DecodeLoopTrace unclosedArray limits .Canonical pRoom.next cursor (.Err .Syntax) :=
    .step_err notSentinel refused
  have skipStart := skip_oracle unclosedArray 0#usize (by decide +kernel)
  have parsed : parse.decode 1#usize unclosedArray limits .Canonical = ok (.Err .Syntax) :=
    decode_eq_of_root_trace (by decide +kernel) skipStart (value_root unclosedArray (by decide +kernel))
      pushed enters loopTrace
  rw [decode_canonical_eq_decode_with]
  exact (decode_with_err_iff 1#usize unclosedArray limits .Canonical .Syntax).mpr parsed

end JsonProtoSpec.Runtime

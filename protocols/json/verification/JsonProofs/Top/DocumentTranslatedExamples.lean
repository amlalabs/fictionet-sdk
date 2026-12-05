module

import all JsonProofs.Lemmas.ParserTotal
import all JsonProofs.Lemmas.ParserWhitespace
import all JsonProofs.Lemmas.EncoderValue
import all JsonProofs.Lemmas.Render
import JsonProofs.Lemmas.ScalarAcceptance
public import JsonProofs.Lemmas.GrammarNames
import all JsonProtoSpec.Grammar
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProtoSpec.Lexical

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private def emptyArray : Slice U8 := Slice.from [91#u8, 93#u8] (by simp; scalar_tac)

private def unclosedArray : Slice U8 := Slice.from [91#u8] (by simp; scalar_tac)

private def spacedNull : Slice U8 :=
  Slice.from [9#u8, 110#u8, 117#u8, 108#u8, 108#u8, 13#u8] (by simp; scalar_tac)

private def limits : fictionet_proto_json.Limits := ⟨2#usize, 1#usize, 0#usize, 0#usize⟩

private def root : Node := {Node.EMPTY with kind := .Array, span := ⟨0#usize, 1#usize⟩}

private def cursor : parse.Cursor := ⟨0#usize, 1#usize, 1#usize, .First⟩

private def initial : parse.Index 1#usize := ⟨Aeneas.Std.Array.repeat 1#usize Node.EMPTY, 0#usize⟩

private theorem skips_at_nonspace {input : Slice U8} {position : Usize}
    (nonspace : ¬ WhitespaceAt input position.val) :
    parse.skip input position .Canonical = ok (.Ok position) := by
  obtain ⟨outcome, skipped, evidence⟩ := ok_value (skip_spec input position .Canonical)
  cases outcome with
  | Err _ => exact (nonspace evidence.2.2).elim
  | Ok ending => exact evidence.2.2.2.2 rfl ▸ skipped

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
  simp [parse.enter, parse.enter_parts, root, cursor, add_oracle 0#usize 1#usize 1#usize rfl]

private theorem value_root (input : Slice U8) (first : input.val[0]? = some 91#u8) :
    parse.value input 0#usize 0#usize limits .Canonical = ok (.Ok root) := by
  have head : parse.byte input 0#usize = ok 91#u8 := by simpa [first] using byte_oracle input 0#usize
  rw [parse.value, parse.value_parts, head, bind_ok]
  split
  all_goals first
    | contradiction
    | simp [parse.value_end, limits, root, add_oracle 0#usize 1#usize 1#usize rfl,
        core.result.Result.Insts.CoreOpsTry.branch]

private theorem decoding (input : Slice U8) (index : parse.Index 1#usize)
    (first : input.val[0]? = some 91#u8) (fits : ¬ Slice.len input > limits.input_bytes_max)
    (pushed : parse.Index.push initial root = ok (.Ok 0#usize, index)) :
    parse.decode 1#usize input limits .Canonical =
      parse.decode_loop input limits.input_bytes_max limits.depth_max limits.object_members_max
        limits.string_bytes_max .Canonical index cursor := by
  have skipStart := skip_oracle input 0#usize (by
    simp only [show (0#usize).val = 0 from rfl, first, Option.map_some, Option.getD_some]
    decide +kernel)
  unfold parse.decode
  simp only [fits, ↓reduceIte, skipStart, bind_ok, value_root input first,
    core.result.Result.Insts.CoreOpsTry.branch]
  rw [show parse.Index.push ⟨Aeneas.Std.Array.repeat 1#usize Node.EMPTY, 0#usize⟩ root =
    ok (.Ok 0#usize, index) from pushed, bind_ok]
  simp [enters]

/-- The actual translated decoder closes an empty root container and returns
the occupied root with its full source span. -/
private theorem accepts_empty_array : ∃ document : fictionet_proto_json.Document 1#usize,
    decode_canonical 1#usize emptyArray limits = ok (.Ok document) ∧
    document.index.len.val = 1 ∧
    readNode document.index 0#usize = ok {root with span := ⟨0#usize, 2#usize⟩} := by
  obtain ⟨index, pushed, _, size, _⟩ := push_room initial root (by decide +kernel)
  change parse.Index.push initial root = ok (.Ok 0#usize, index) at pushed
  obtain ⟨_, _, _, read, _⟩ := push_reads pushed
  change Aeneas.Std.Array.index_usize index.nodes 0#usize = ok root at read
  let closedRoot := {root with span := ⟨0#usize, 2#usize⟩}
  let closedIndex := {index with nodes := Aeneas.Std.Array.set index.nodes 0#usize closedRoot}
  let finalCursor : parse.Cursor := ⟨NO_NODE, 2#usize, 0#usize, .After⟩
  have readable := lookup_set_same read closedRoot
  have noSpace := skip_oracle emptyArray 1#usize (by decide +kernel)
  have rightBracket : parse.byte emptyArray 1#usize = ok 93#u8 := byte_oracle emptyArray 1#usize
  have finalSkip := skip_oracle emptyArray 2#usize (by decide +kernel)
  have depthZero : 1#usize - 1#usize = ok 0#usize := by
    obtain ⟨result, decreased, zero, _⟩ := ok_value
      (Usize.sub_spec (x := 1#usize) (y := 1#usize) (by decide +kernel))
    have resultZero : result = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
    exact resultZero ▸ decreased
  have step : parse.Index.step index emptyArray cursor limits .Canonical = ok (.Ok finalCursor, closedIndex) := by
    unfold parse.Index.step
    simp only [cursor, noSpace, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      read, root, rightBracket, ↓reduceIte]
    unfold parse.Index.close
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, add_oracle 1#usize 1#usize 2#usize rfl,
      mutable_lookup index.nodes 0#usize root read]
    dsimp only [uncurry]
    change (do
      let stored ← Aeneas.Std.Array.index_usize closedIndex.nodes 0#usize
      let depth ← 1#usize - 1#usize
      ok (core.result.Result.Ok (⟨stored.parent, 2#usize, depth, .After⟩ : parse.Cursor), closedIndex)) =
        ok (core.result.Result.Ok finalCursor, closedIndex)
    rw [show Aeneas.Std.Array.index_usize closedIndex.nodes 0#usize = ok closedRoot from readable, bind_ok,
      depthZero, bind_ok]
    simp [finalCursor, closedRoot, root, Node.EMPTY]
  have completed : parse.decode 1#usize emptyArray limits .Canonical = ok (.Ok closedIndex) := by
    rw [decoding emptyArray index (by decide +kernel) (by decide +kernel) pushed, parse.decode_loop]
    have notSentinel : cursor.parent ≠ NO_NODE := slot_not_sentinel_of_lt (bound := 1#usize) (by decide +kernel)
    rw [ite_eq_right notSentinel, step, bind_ok]
    dsimp only [uncurry]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [parse.decode_loop]
    have full : Slice.len emptyArray = 2#usize := by decide +kernel
    simp [finalCursor, parse.finish, finalSkip, core.result.Result.Insts.CoreOpsTry.branch, full]
  have one : closedIndex.len.val = 1 := by simpa [closedIndex, initial] using size
  refine ⟨⟨emptyArray, closedIndex, limits⟩, ?_, one, readable⟩
  simp [decode_canonical, decode_with, completed, core.result.Result.Insts.CoreOpsTry.branch]

example : ∃ document : fictionet_proto_json.Document 1#usize,
    decode_canonical 1#usize emptyArray limits = ok (.Ok document) ∧
    DocumentTokens emptyArray limits .Canonical document.index [.leftBracket, .rightBracket] := by
  obtain ⟨document, decoded, _, _⟩ := accepts_empty_array
  obtain ⟨text, tokens, _, utf8, lexed, _, trace⟩ := canonical_decode_wire_grammar decoded
  have source : sourceSuffix emptyArray 0#usize = wireBytes "[]".toList := rfl
  have sameText := Option.some.inj (utf8.symm.trans (source_utf8 source))
  subst text
  have independent : canonicalTokens (String.ofList "[]".toList).toList = some [.leftBracket, .rightBracket] := rfl
  have sameTokens := Option.some.inj (lexed.symm.trans independent)
  exact ⟨document, decoded, sameTokens ▸ trace⟩

example : ∃ document : fictionet_proto_json.Document 1#usize,
    decode_canonical 1#usize emptyArray limits = ok (.Ok document) ∧
    Canonical (profileLimits limits 1#usize) (inputByteArray emptyArray) (.array []) ∧
    IndexedValue emptyArray document.index 0#usize (.array []) := by
  obtain ⟨document, decoded, _, _⟩ := accepts_empty_array
  obtain ⟨value, accepted, indexed⟩ := canonical_decode_accepts decoded
  have evidence := accepted
  obtain ⟨_, text, tokens, utf8, lexed, grammar, _⟩ := evidence
  have source : sourceSuffix emptyArray 0#usize = wireBytes "[]".toList := rfl
  have textEq := Option.some.inj (utf8.symm.trans (source_utf8 source))
  subst text
  have independent : canonicalTokens (String.ofList "[]".toList).toList = some [.leftBracket, .rightBracket] := rfl
  have sameTokens := Option.some.inj (lexed.symm.trans independent)
  subst tokens
  have sameValue := document_unique grammar
    (⟨2, .array .emptyItems⟩ : JsonProtoSpec.Document [.leftBracket, .rightBracket] (.array []))
  subst value
  exact ⟨document, decoded, accepted, indexed⟩

/-- The complete general decoder accepts a scalar with independent leading
and trailing whitespace, using the same one-node budget as canonical null. -/
example : ∃ document : fictionet_proto_json.Document 1#usize,
    fictionet_proto_json.decode 1#usize spacedNull ⟨6#usize, 0#usize, 0#usize, 0#usize⟩ = ok (.Ok document) ∧
    document.index.len.val = 1 ∧ IndexedValue spacedNull document.index 0#usize .null := by
  let caps : fictionet_proto_json.Limits := ⟨6#usize, 0#usize, 0#usize, 0#usize⟩
  have wire : sourceSuffix spacedNull 0#usize = wireBytes "\tnull\r".toList := rfl
  have accepted : General (profileLimits caps 1#usize) (inputByteArray spacedNull) .null :=
    ⟨by decide, String.ofList "\tnull\r".toList, [.null], source_utf8 wire,
      rfl, ⟨1, .null⟩, 1, by decide, .null⟩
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
    have first : ({root with span := ⟨0#usize, 2#usize⟩} : Node).first = NO_NODE := by
      simp [root, Node.EMPTY]
    rw [first]
    exact .empty
  obtain ⟨payload, exactBytes, emitted⟩ := encode_indexed_value decoded meaning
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
  obtain ⟨index, pushed, _, _, _⟩ := push_room initial root (by decide +kernel)
  change parse.Index.push initial root = ok (.Ok 0#usize, index) at pushed
  obtain ⟨_, _, _, read, _⟩ := push_reads pushed
  change Aeneas.Std.Array.index_usize index.nodes 0#usize = ok root at read
  have skipEnd := skip_oracle unclosedArray 1#usize (by decide +kernel)
  have atEnd : parse.byte unclosedArray 1#usize = ok 0#u8 := byte_oracle unclosedArray 1#usize
  have valueRefused : parse.value_parts unclosedArray 1#usize 1#usize limits .Canonical = ok (.Err .Syntax) := by
    rw [parse.value_parts, atEnd, bind_ok]
    rfl
  have refused : parse.Index.step index unclosedArray cursor limits .Canonical = ok (.Err .Syntax, index) := by
    simp [parse.Index.step, cursor, skipEnd, read, root, atEnd, parse.Index.child,
      parse.child_prefix, valueRefused, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  have parsed : parse.decode 1#usize unclosedArray limits .Canonical = ok (.Err .Syntax) := by
    rw [decoding unclosedArray index (by decide +kernel) (by decide +kernel) pushed, parse.decode_loop]
    have notSentinel : cursor.parent ≠ NO_NODE := slot_not_sentinel_of_lt (bound := 1#usize) (by decide +kernel)
    rw [ite_eq_right notSentinel, refused, bind_ok]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  simp [decode_canonical, decode_with, parsed, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end JsonProtoSpec.Runtime

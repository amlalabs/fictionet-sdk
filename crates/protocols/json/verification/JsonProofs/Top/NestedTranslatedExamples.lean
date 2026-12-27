module

import JsonProofs.Lemmas.DocumentRoundtrip
import JsonProofs.Effect.Parser.Decode
public import JsonProofs.Lemmas.GrammarNames
import all JsonProtoSpec.Grammar
import all JsonProofs.Lemmas.IndexedFits
import all JsonProofs.Lemmas.Interface
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProtoSpec.Lexical
import all JsonProofs.Lemmas.Render
import all JsonProtoSpec.Rfc
public import FictionetProtoJson.Groups.Document
public import FictionetProtoJson.Groups.Limits
public import FictionetProtoJson.Groups.decode_canonical

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private def nestedInput : Slice U8 :=
  Slice.from [123#u8, 34#u8, 97#u8, 34#u8, 58#u8, 91#u8, 110#u8, 117#u8, 108#u8,
    108#u8, 93#u8, 125#u8] (by simp; scalar_tac)

private def nestedOutput : Slice U8 :=
  Slice.from (List.replicate 13 255#u8) (by simp; scalar_tac)

private def nestedLimits : fictionet_proto_json.Limits :=
  fictionet_proto_json.Limits.mk 12#usize 2#usize 1#usize 1#usize

private def nestedValue : Value := .object [(['a'], .array [.null])]

private theorem accepts_nested :
    Canonical (profileLimits nestedLimits 3#usize) (inputByteArray nestedInput) nestedValue := by
  have source : sourceSuffix nestedInput 0#usize = wireBytes "{\"a\":[null]}".toList := rfl
  refine {
    size_le := by decide +kernel
    decoded := ⟨String.ofList "{\"a\":[null]}".toList,
      [.leftBrace, .string ['a'], .colon, .leftBracket, .null, .rightBracket, .rightBrace],
      { utf8 := source_utf8 source
        lexed := rfl
        document := ⟨7, .object (.firstMember (.array (.firstItem .null .closeItems)) .closeMembers)⟩ }⟩
    within := ⟨3, by decide +kernel, ?_⟩
  }
  change Fits (profileLimits nestedLimits 3#usize) true 0 (.object [(['a'], .array [.null])]) 3
  refine .object (by decide +kernel) (by decide +kernel) (by simp) (fun _ => by simp) (.cons ?_ ?_ .nil)
  · refine ⟨by decide +kernel, ?_⟩
    intro scalar member
    obtain rfl := List.mem_singleton.mp member
    unfold interoperableScalar Rfc.InteroperableScalar
    decide +kernel
  · exact .array (by decide +kernel) (.cons .null .nil)

private structure NestedRoundtripWitness where
  document : fictionet_proto_json.Document 3#usize
  recovered : fictionet_proto_json.Document 3#usize
  written : Usize
  result : Slice U8
  decoded : decode_canonical 3#usize nestedInput nestedLimits = ok (.Ok document)
  indexed : IndexedValue nestedInput document.index 0#usize nestedValue
  encoded : document.encode nestedOutput = ok (.Ok written, result)
  written_val : written.val = 12
  untouched : result.val[12]? = some 255#u8
  redecoded : decode_canonical 3#usize (documentEncodedPrefix result written) nestedLimits = ok (.Ok recovered)
  recovered_value : IndexedValue (documentEncodedPrefix result written) recovered.index 0#usize nestedValue

/-- The translated decoder reads an object containing an array, and encoding
it into a larger buffer preserves the byte after the recovered document. -/
example : Nonempty NestedRoundtripWitness := by
  obtain ⟨document, decoded, indexed⟩ := canonical_decode_complete accepts_nested
  have decodedWith : decode_with 3#usize nestedInput nestedLimits .Canonical = ok (.Ok document) := by
    rw [← decode_canonical_eq_decode_with]; exact decoded
  obtain ⟨payload, rendered, roundtrip⟩ := encode_decode_roundtrip decodedWith indexed
  have text : renderValue nestedValue = "{\"a\":[null]}".toList := by
    rw [nestedValue, render_object_ordered (by simp)]
    simp only [List.map_cons, List.map_nil, List.intercalate_singleton, renderMember,
      render_array_ordered, renderValue]
    rfl
  have length : payload.length = 12 := by
    have size := congrArg List.length rendered
    rw [List.length_map, text] at size
    exact size
  obtain ⟨written, result, recovered, rt⟩ :=
    roundtrip nestedOutput (by rw [length]; decide +kernel) (by rw [length]; decide +kernel)
  have untouched := rt.emitted.bytes 12
  rw [length] at untouched
  exact ⟨{
    document := document
    recovered := recovered
    written := written
    result := result
    decoded := decoded
    indexed := indexed
    encoded := rt.emitted.encoded
    written_val := rt.emitted.size_eq.trans length
    untouched := untouched
    redecoded := rt.decoded
    recovered_value := rt.meaning
  }⟩

end JsonProtoSpec.Runtime

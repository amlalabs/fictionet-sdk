module

import JsonProofs.Lemmas.DocumentRoundtrip
public import JsonProofs.Lemmas.GrammarNames
import all JsonProtoSpec.Grammar
import all JsonProofs.Lemmas.IndexedFits
import all JsonProofs.Lemmas.Interface
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProtoSpec.Lexical
import all JsonProofs.Lemmas.Render
import all JsonProtoSpec.Rfc

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private def nestedInput : Slice U8 :=
  Slice.from [123#u8, 34#u8, 97#u8, 34#u8, 58#u8, 91#u8, 110#u8, 117#u8, 108#u8,
    108#u8, 93#u8, 125#u8] (by simp; scalar_tac)

private def nestedOutput : Slice U8 :=
  Slice.from (List.replicate 13 255#u8) (by simp; scalar_tac)

private def nestedLimits : fictionet_proto_json.Limits := ⟨12#usize, 2#usize, 1#usize, 1#usize⟩

private def nestedValue : Value := .object [(['a'], .array [.null])]

private theorem accepts_nested :
    Canonical (profileLimits nestedLimits 3#usize) (inputByteArray nestedInput) nestedValue := by
  have source : sourceSuffix nestedInput 0#usize = wireBytes "{\"a\":[null]}".toList := rfl
  refine ⟨?_, String.ofList "{\"a\":[null]}".toList,
    [.leftBrace, .string ['a'], .colon, .leftBracket, .null, .rightBracket, .rightBrace],
    source_utf8 source, rfl, ⟨7, .object (.firstMember (.array (.firstItem .null .closeItems)) .closeMembers)⟩,
    3, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · change Fits (profileLimits nestedLimits 3#usize) true 0 (.object [(['a'], .array [.null])]) 3
    refine .object (by decide +kernel) (by decide +kernel) (by simp) (fun _ => by simp) (.cons ?_ ?_ .nil)
    · refine ⟨by decide +kernel, ?_⟩
      intro scalar member
      obtain rfl := List.mem_singleton.mp member
      unfold interoperableScalar Rfc.InteroperableScalar
      decide +kernel
    · exact .array (by decide +kernel) (.cons .null .nil)

/-- The translated decoder reads an object containing an array, and encoding
it into a larger buffer preserves the byte after the recovered document. -/
example : ∃ (document recovered : fictionet_proto_json.Document 3#usize)
    (written : Usize) (result : Slice U8),
    decode_canonical 3#usize nestedInput nestedLimits = ok (.Ok document) ∧
    IndexedValue nestedInput document.index 0#usize nestedValue ∧
    document.encode nestedOutput = ok (.Ok written, result) ∧ written.val = 12 ∧
    result.val[12]? = some 255#u8 ∧
    decode_canonical 3#usize (documentEncodedPrefix result written) nestedLimits = ok (.Ok recovered) ∧
    IndexedValue (documentEncodedPrefix result written) recovered.index 0#usize nestedValue := by
  obtain ⟨document, decoded, indexed⟩ := canonical_decode_complete accepts_nested
  obtain ⟨payload, rendered, roundtrip⟩ := encode_decode_roundtrip decoded indexed
  have text : renderValue nestedValue = "{\"a\":[null]}".toList := by
    rw [nestedValue, render_object_ordered (by simp)]
    simp only [List.map_cons, List.map_nil, List.intercalate_singleton, renderMember,
      render_array_ordered, renderValue]
    rfl
  have length : payload.length = 12 := by
    have size := congrArg List.length rendered
    rw [List.length_map, text] at size
    exact size
  obtain ⟨written, result, recovered, encoded, size, _, bytes, canonical, exactValue⟩ :=
    roundtrip nestedOutput (by rw [length]; decide +kernel) (by rw [length]; decide +kernel)
  have untouched := bytes 12
  rw [length] at untouched
  exact ⟨document, recovered, written, result, decoded, indexed, encoded, size.trans length,
    untouched, canonical, exactValue⟩

end JsonProtoSpec.Runtime

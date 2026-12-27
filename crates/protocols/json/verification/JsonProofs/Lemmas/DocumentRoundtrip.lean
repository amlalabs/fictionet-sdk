module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.ParserReplay
public import JsonProofs.Lemmas.IndexedNumberRendering
import all JsonProofs.Lemmas.ScalarRoundtrip
import all JsonProofs.Lemmas.CanonicalWireTrace
import all JsonProofs.Lemmas.Interface

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- The independent canonical grammar accepts an emitted document when
its bytes fit under the original input limit. Its recursive budgets are
those of the original indexed value. -/
theorem rendered_document_accepts {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity} {value : Value}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    (indexed : IndexedValue input document.index 0#usize value) {wire : Slice U8}
    (fitsWire : wire.length ≤ limits.input_bytes_max.val)
    (bytes : wire.val.map (fun byte => UInt8.ofNat byte.val) = (renderValue value).flatMap String.utf8EncodeChar) :
    Canonical (profileLimits limits capacity) (inputByteArray wire) value := by
  obtain ⟨count, within, fits⟩ := indexed_root_within decoded indexed true
  have decimals := indexed_root_renderable_decimals decoded indexed
  obtain ⟨tokens, lexed, grammar⟩ := canonical_render_document fits decimals
  have source : sourceSuffix wire 0#usize = wireBytes (renderValue value) := by
    simpa [sourceSuffix, wireBytes] using bytes
  exact {
    size_le := by simpa [inputByteArray, sourceSuffix, profileLimits, Slice.length] using fitsWire
    decoded := ⟨String.ofList (renderValue value), tokens, {
      utf8 := source_utf8 source
      lexed := by simpa only [String.toList_ofList, ite_true] using lexed
      document := grammar
    }⟩
    within := ⟨count, within, fits⟩
  }

structure DocumentRoundtripResult {capacity : Usize} (limits : fictionet_proto_json.Limits)
    (document : fictionet_proto_json.Document capacity) (output : Slice U8) (payload : List U8)
    (value : Value) (written : Usize) (result : Slice U8)
    (recovered : fictionet_proto_json.Document capacity) : Prop where
  emitted : DocumentEmission document output payload written result
  decoded : decode_canonical capacity (documentEncodedPrefix result written) limits = ok (.Ok recovered)
  meaning : IndexedValue (documentEncodedPrefix result written) recovered.index 0#usize value

/-- The public encoder writes the same recursively indexed value in a
canonical spelling. Canonical decoding of the returned prefix recovers that
value and encoding preserves every caller-buffer byte beyond the prefix. -/
theorem encode_decode_roundtrip {capacity : Usize} {input : Slice U8} {limits : fictionet_proto_json.Limits}
    {mode : Spelling} {document : fictionet_proto_json.Document capacity} {value : Value}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    (indexed : IndexedValue input document.index 0#usize value) :
    ∃ payload : List U8,
      payload.map (fun byte => UInt8.ofNat byte.val) = (renderValue value).flatMap String.utf8EncodeChar ∧
      ∀ output : Slice U8, payload.length ≤ limits.input_bytes_max.val → payload.length ≤ output.length →
        ∃ (written : Usize) (result : Slice U8) (recovered : fictionet_proto_json.Document capacity),
          DocumentRoundtripResult limits document output payload value written result recovered := by
  obtain ⟨payload, rendered, emitted⟩ := encode_indexed_value decoded indexed
  refine ⟨payload, rendered, ?_⟩
  intro output limit room
  obtain ⟨written, result, em⟩ := emitted output limit room
  have source := emitted_prefix written result payload em.size_eq em.bytes
  have fitsWire : (documentEncodedPrefix result written).length ≤ limits.input_bytes_max.val := by
    simpa [Slice.length, source] using limit
  obtain ⟨recovered, returned, meaning⟩ := canonical_decode_complete
    (rendered_document_accepts decoded indexed fitsWire (by simpa [source] using rendered))
  exact ⟨written, result, recovered, { emitted := em, decoded := returned, meaning := meaning }⟩

end JsonProtoSpec.Runtime

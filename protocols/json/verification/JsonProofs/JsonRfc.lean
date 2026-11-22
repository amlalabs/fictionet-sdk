module

public import JsonProofs.IndexedAcceptance
public import JsonProofs.ScalarAcceptance
import all JsonProofs.CanonicalWireTrace
import all JsonProtoSpec.Rfc
import all JsonProtoSpec.Lexical

/-! # The translated JSON decoders accept only I-JSON texts

Each statement names only the translated decoders and `rfc/json`'s
`JsonProtoSpec.Rfc.IJsonText` (RFC 8259 §§2–8 with RFC 7493 §2). -/

public section

namespace JsonRfc

open Aeneas Aeneas.Std Result fictionet_proto_json JsonProtoSpec JsonProtoSpec.Runtime

private theorem input_wire (input : Slice U8) :
    JsonProtoSpec.Runtime.inputByteArray input =
      (input.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray := by
  simp [JsonProtoSpec.Runtime.inputByteArray, JsonProtoSpec.Runtime.sourceSuffix]

/-- RFC 8259 §§2–8 and RFC 7493 §2: every input the translated general
decoder accepts is an I-JSON text: UTF-8 without a byte order mark, one JSON
value under the RFC grammar, strings and names free of surrogates and
noncharacters after unescaping, and object names distinct after unescaping. -/
theorem decode_ijson (capacity : Usize) (input : Slice U8) (limits : fictionet_proto_json.Limits)
    (document : fictionet_proto_json.Document capacity)
    (decoded : fictionet_proto_json.decode capacity input limits = ok (.Ok document)) :
    ∃ value, Rfc.IJsonText (input.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray value := by
  rw [← input_wire]
  exact Runtime.decode_refines_ijson (mode := .Alternate) decoded

/-- The same for the translated canonical decoder. -/
theorem decode_canonical_ijson (capacity : Usize) (input : Slice U8)
    (limits : fictionet_proto_json.Limits) (document : fictionet_proto_json.Document capacity)
    (decoded : decode_canonical capacity input limits = ok (.Ok document)) :
    ∃ value, Rfc.IJsonText (input.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray value := by
  rw [← input_wire]
  exact Runtime.decode_refines_ijson (mode := .Canonical) decoded

/-- The four bytes `null`. -/
def nullText : Slice U8 := Slice.from [110#u8, 117#u8, 108#u8, 108#u8] (by simp; scalar_tac)

/-- Limits that admit `null`. -/
def nullLimits : fictionet_proto_json.Limits := ⟨4#usize, 0#usize, 0#usize, 0#usize⟩

/-- Both translated decoders accept `null` with one value node. -/
theorem null_decodes (canonical : Bool) :
    ∃ document, decode_with 1#usize nullText nullLimits
      (if canonical then .Canonical else .Alternate) = ok (.Ok document) := by
  have wire : sourceSuffix nullText 0#usize = wireBytes "null".toList := rfl
  have accepted : Accepts (profileLimits nullLimits 1#usize) canonical (inputByteArray nullText) .null := by
    cases canonical
    · exact ⟨by decide, String.ofList "null".toList, [.null], source_utf8 wire,
        rfl, ⟨1, .null⟩, 1, by decide, .null⟩
    · exact ⟨by decide, String.ofList "null".toList, [.null], source_utf8 wire,
        rfl, ⟨1, .null⟩, 1, by decide, .null⟩
  obtain ⟨document, decoded, _⟩ := Runtime.scalar_acceptance_complete accepted trivial
  exact ⟨document, decoded⟩

/-- The general decoder accepts `null`. -/
theorem null_decode : ∃ document, fictionet_proto_json.decode 1#usize nullText nullLimits = ok (.Ok document) := by
  obtain ⟨document, decoded⟩ := null_decodes false
  exact ⟨document, by simpa [fictionet_proto_json.decode] using decoded⟩

/-- The canonical decoder accepts `null`. -/
theorem null_decode_canonical :
    ∃ document, decode_canonical 1#usize nullText nullLimits = ok (.Ok document) := by
  obtain ⟨document, decoded⟩ := null_decodes true
  exact ⟨document, by simpa [decode_canonical] using decoded⟩

/-- The single byte `x`. -/
def xText : Slice U8 := Slice.from [120#u8] (by simp; scalar_tac)

/-- `x` is no JSON text: RFC 8259 §3 has no such token. -/
theorem x_not_json :
    ¬ ∃ value, Rfc.IJsonText (xText.val.map (fun byte => UInt8.ofNat byte.val)).toByteArray value := by
  rintro ⟨value, ⟨text, tokens, utf8, lexed, _⟩, _⟩
  have bytes : xText.val.map (fun byte => UInt8.ofNat byte.val) = [120] := rfl
  rw [bytes] at utf8
  have same : text = "x" := by
    have known : String.fromUTF8? [(120 : UInt8)].toByteArray = some "x" := by
      decide
    exact Option.some.inj (utf8.symm.trans known)
  subst same
  have refused : rfcTokens "x".toList = none := by decide
  rw [refused] at lexed
  cases lexed

end JsonRfc

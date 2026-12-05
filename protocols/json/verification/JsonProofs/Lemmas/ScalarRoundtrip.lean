module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.CanonicalLiteralRoot
public import JsonProofs.Lemmas.CanonicalNumberRender
public import JsonProofs.Lemmas.CanonicalStringRender
public import JsonProofs.Lemmas.EncoderValue
import all JsonProofs.Lemmas.CanonicalLiteralRoot
import all JsonProofs.Lemmas.CanonicalScalarRoot
import all JsonProofs.Lemmas.Render

public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- Restrict the translated encoder's buffer to its returned byte count. -/
def documentEncodedPrefix (output : Slice U8) (written : Usize) : Slice U8 :=
  Slice.from (output.val.take written.val) (by
    have size := output.length_ineq
    simp only [List.length_take]
    omega)

private theorem emitted_prefix (written : Usize) {output : Slice U8} (result : Slice U8) (payload : List U8)
    (size : written.val = payload.length)
    (bytes : ∀ offset, result.val[offset]? =
      if offset < payload.length then payload[offset]? else output.val[offset]?) :
    (documentEncodedPrefix result written).val = payload := by
  rw [documentEncodedPrefix, Slice.from_val]
  apply List.ext_getElem?
  intro offset
  by_cases inside : offset < payload.length
  · rw [List.getElem?_take_of_lt (by omega), bytes, ite_eq_left inside]
  · have taken : (result.val.take written.val).length ≤ offset := by
      rw [List.length_take, size]
      omega
    rw [List.getElem?_eq_none taken, List.getElem?_eq_none (Nat.le_of_not_gt inside)]

private theorem encode_redecode_rendered {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {document : fictionet_proto_json.Document capacity}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    (meaning : IndexedValue input document.index 0#usize value)
    (redecode : ∀ wireInput : Slice U8, wireInput.length ≤ limits.input_bytes_max.val →
      wireInput.val.map (fun byte => UInt8.ofNat byte.val) = (renderValue value).flatMap String.utf8EncodeChar →
      ∃ recovered : fictionet_proto_json.Document capacity,
        decode_canonical capacity wireInput limits = ok (.Ok recovered) ∧
        recovered.index.len.val = 1 ∧ IndexedValue wireInput recovered.index 0#usize value) :
    ∃ payload : List U8,
      payload.map (fun byte => UInt8.ofNat byte.val) = (renderValue value).flatMap String.utf8EncodeChar ∧
      ∀ output : Slice U8, payload.length ≤ limits.input_bytes_max.val →
        payload.length ≤ output.length →
        ∃ (written : Usize) (result : Slice U8) (recovered : fictionet_proto_json.Document capacity),
          document.encode output = ok (.Ok written, result) ∧ written.val = payload.length ∧
          result.length = output.length ∧
          (∀ offset, result.val[offset]? =
            if offset < payload.length then payload[offset]? else output.val[offset]?) ∧
          decode_canonical capacity (documentEncodedPrefix result written) limits = ok (.Ok recovered) ∧
          recovered.index.len.val = 1 ∧
          IndexedValue (documentEncodedPrefix result written) recovered.index 0#usize value := by
  obtain ⟨payload, rendered, emitted⟩ := encode_indexed_value decoded meaning
  refine ⟨payload, rendered, ?_⟩
  intro output limit room
  obtain ⟨written, result, encodeOk, size, unchanged, bytes⟩ := emitted output limit room
  have wireInputBytes := emitted_prefix written result payload size bytes
  obtain ⟨recovered, decodeOk, count, recoveredMeaning⟩ :=
    redecode (documentEncodedPrefix result written) (by simpa [Slice.length, wireInputBytes] using limit)
      (by simpa [wireInputBytes] using rendered)
  exact ⟨written, result, recovered, encodeOk, size, unchanged, bytes, decodeOk, count, recoveredMeaning⟩

/-- A string row retains the translated scanner's interoperability and
decoded UTF-8 length constraints. -/
theorem decoded_string_within {input : Slice U8} {node : Node}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {chars : List Char}
    (origin : OpeningOrigin input limits mode node)
    (meaning : ScalarMeaning input node (.string chars)) :
    (∀ c ∈ chars, Rfc.InteroperableScalar c) ∧ stringBytes chars ≤ limits.string_bytes_max.val := by
  cases meaning with
  | string kind advance names =>
    obtain ⟨depth, parsed, read, kindMatch, endMatch⟩ := origin.value
    have ending := value_end_read read
    rw [kindMatch, endMatch (by simp [kind]) (by simp [kind]), kind, parse.value_end] at ending
    obtain ⟨_, _, _, quoted, _⟩ := string_progress ending
    obtain ⟨actual, _, _, _, advances, body, room⟩ := quoted
    have aligned := ok_injective (advance.symm.trans advances)
    subst actual
    obtain ⟨scalars, found, exactCodes, valid⟩ := body.name_scalars
    have same := names.unique found
    subst scalars
    exact ⟨valid, (body.decoded_bytes exactCodes).le.trans room⟩

/-- Rendering a parsed number row gives a canonical number lexeme with
the same exact decimal. -/
theorem decoded_number_readable {input : Slice U8} {node : Node}
    {limits : fictionet_proto_json.Limits} {mode : Spelling} {decimal : Decimal}
    (origin : OpeningOrigin input limits mode node)
    (meaning : ScalarMeaning input node (.number decimal)) :
    canonicalNumber (renderDecimal decimal) = some decimal := by
  cases meaning with
  | number kind exactSpan =>
    obtain ⟨_, parsed, read, kindMatch, endMatch⟩ := origin.value
    have ending := value_end_read read
    rw [kindMatch, endMatch (by simp [kind]) (by simp [kind]), kind] at ending
    obtain ⟨number, scanned, exactEnd⟩ := number_value_scan ending
    rw [← exactEnd] at exactSpan
    have general := scan_general_number_span scanned
    have rendered := render_scanned_number_readable scanned
    cases magnitude : number.magnitude <;> rw [magnitude] at general rendered
    · have same := Option.some.inj (exactSpan.symm.trans general)
      exact same ▸ rendered
    · obtain ⟨digits, run, found⟩ := general
      obtain ⟨other, otherRun, rendered⟩ := rendered
      rw [significant_digits_unique run otherRun] at found
      have same := Option.some.inj (exactSpan.symm.trans found)
      exact same ▸ rendered

/-- Canonical redecoding of a rendered decimal recovers its exact value
when the rendered text satisfies the independent canonical number grammar. -/
theorem decode_rendered_number_root {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {decimal : Decimal}
    (inputRoom : input.length ≤ limits.input_bytes_max.val) (nodeRoom : 0 < capacity.val)
    (read : canonicalNumber (renderDecimal decimal) = some decimal)
    (wire : input.val.map (fun byte => UInt8.ofNat byte.val) =
      (renderValue (.number decimal)).flatMap String.utf8EncodeChar) :
    ∃ document : fictionet_proto_json.Document capacity,
      decode_canonical capacity input limits = ok (.Ok document) ∧
      document.index.len.val = 1 ∧ IndexedValue input document.index 0#usize (.number decimal) := by
  rw [renderValue, ← canonical_number_utf8 read] at wire
  exact decode_canonical_number_root inputRoom nodeRoom
    (List.map_injective_iff.mpr u8_utf8Octet_injective wire) read

/-- Canonical redecoding of independently rendered interoperable scalars
recovers the same string when its UTF-8 bytes fit the configured limits. -/
theorem decode_rendered_string_root {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {chars : List Char}
    (inputRoom : input.length ≤ limits.input_bytes_max.val) (nodeRoom : 0 < capacity.val)
    (valid : ∀ c ∈ chars, Rfc.InteroperableScalar c)
    (room : stringBytes chars ≤ limits.string_bytes_max.val)
    (wire : input.val.map (fun byte => UInt8.ofNat byte.val) =
      (renderValue (.string chars)).flatMap String.utf8EncodeChar) :
    ∃ document : fictionet_proto_json.Document capacity,
      decode_canonical capacity input limits = ok (.Ok document) ∧
      document.index.len.val = 1 ∧ IndexedValue input document.index 0#usize (.string chars) := by
  obtain ⟨body, rendered, read⟩ := render_string_readable chars []
  have canonical := read (chars.length + 1) (by omega)
  rw [List.append_nil] at canonical
  rw [renderValue, rendered] at wire
  exact decode_canonical_string_root inputRoom nodeRoom canonical valid wire room

/-- Every decoded scalar survives canonical encoding and
redecoding of the returned prefix in the same limits when the bytes fit. -/
theorem encode_decode_scalar_roundtrip {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {document : fictionet_proto_json.Document capacity} {value : Value}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    {node : Node} (stored : readNode document.index 0#usize = ok node)
    (scalarMeaning : ScalarMeaning input node value) :
    ∃ payload : List U8,
      payload.map (fun byte => UInt8.ofNat byte.val) = (renderValue value).flatMap String.utf8EncodeChar ∧
      ∀ output : Slice U8, payload.length ≤ limits.input_bytes_max.val →
        payload.length ≤ output.length →
        ∃ (written : Usize) (result : Slice U8) (recovered : fictionet_proto_json.Document capacity),
          document.encode output = ok (.Ok written, result) ∧ written.val = payload.length ∧
          result.length = output.length ∧
          (∀ offset, result.val[offset]? =
            if offset < payload.length then payload[offset]? else output.val[offset]?) ∧
          decode_canonical capacity (documentEncodedPrefix result written) limits = ok (.Ok recovered) ∧
          recovered.index.len.val = 1 ∧
          IndexedValue (documentEncodedPrefix result written) recovered.index 0#usize value := by
  have ⟨occupied, bound⟩ := document_node_bound decoded
  have nodeRoom : 0 < capacity.val := by omega
  apply encode_redecode_rendered decoded (.scalar stored scalarMeaning)
  intro inputPrefix limit wire
  have origin := (document_opening_origins decoded 0#usize node occupied stored).1
  cases value with
  | null => exact decode_canonical_literal_root limit nodeRoom (.inl rfl) wire
  | boolean b => exact decode_canonical_literal_root limit nodeRoom (.inr ⟨b, rfl⟩) wire
  | string chars =>
    obtain ⟨valid, room⟩ := decoded_string_within origin scalarMeaning
    exact decode_rendered_string_root limit nodeRoom valid room wire
  | number decimal =>
    exact decode_rendered_number_root limit nodeRoom (decoded_number_readable origin scalarMeaning) wire
  | array _ => cases scalarMeaning
  | object _ => cases scalarMeaning

end JsonProtoSpec.Runtime

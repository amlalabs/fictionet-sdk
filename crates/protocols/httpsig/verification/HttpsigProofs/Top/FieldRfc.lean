module

public import HttpsigProofs.Lemmas.RoundTrip
public import HttpsigProofs.Lemmas.RawBase64
public import StructuredFields.Minimums
public import HttpsigProofs.Lemmas.ByteSequenceDecode

@[expose] public section

/-! # The Structured Fields codec against RFC 9651

The top theorems of the Structured Fields codec, each stated with the
translated functions and `rfc/httpsig` (`StructuredFields`) only: the
octets of a slice are read as `UInt8` values (`fun b => UInt8.ofNat b.val`)
and as characters (`fun b => Char.ofNat b.val`), the RFC's own reading of
octets as ASCII. They are checked by `ProtoHttpsigAcceptance.lean`. -/

namespace HttpsigInterface

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

theorem charOf_toNat (b : U8) : (charOf b).toNat = b.val := by
  have byte : b.val < 256 := by scalar_tac
  have valid : b.val.isValidChar := Or.inl (by omega)
  simp [charOf, Char.ofNat, valid, Char.ofNatAux, Char.toNat]

theorem octets_toNat (b : U8) : (UInt8.ofNat b.val).toNat = b.val := by
  have byte : b.val < 256 := by scalar_tac
  exact UInt8.toNat_ofNat_of_lt' byte

/-- The RFC's ASCII reading of the octets of a slice. -/
theorem octets_chars (bytes : List U8) :
    (bytes.map fun b => UInt8.ofNat b.val).map (fun b => Char.ofNat b.toNat) = bytes.map charOf := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply, octets_toNat, charOf]

theorem chars_octets (bytes : List U8) :
    (bytes.map charOf).map (fun c => UInt8.ofNat c.toNat) = bytes.map fun b => UInt8.ofNat b.val := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply, charOf_toNat]

private theorem field_translated (input : Slice U8) (nodes : Slice sf.Node) (kind : StructuredFields.Kind)
    (room : input.val.length + 1 < nodes.val.length) :
    (StructuredFields.parseBytes kind (input.val.map fun b => UInt8.ofNat b.val) = none →
      ∃ out, sf.parse input (translatedKind kind) nodes = .ok (.Err .Syntax, out)) ∧
    ∀ value, StructuredFields.Parses kind (input.val.map fun b => UInt8.ofNat b.val) value →
      ∃ used stored wire, sf.parse input (translatedKind kind) nodes = .ok (.Ok used, stored) ∧
        StructuredFields.Serializes value wire ∧
        ∀ out : Slice U8, wire.length ≤ out.val.length →
          ∃ written encoded, sf.serialize.write_node input stored 0#usize out = .ok (.Ok written, encoded) ∧
            (encoded.val.take written.val).map (fun b => UInt8.ofNat b.val) = wire ∧
            encoded.val.drop written.val = out.val.drop written.val := by
  simp only [StructuredFields.Parses, StructuredFields.parseBytes, octets_chars]
  obtain ⟨out, _, agrees⟩ := translated_field_grammar input nodes kind room
  refine ⟨fun rejected => ?_, fun value accepted => ?_⟩
  · rw [rejected] at agrees
    exact ⟨out, agrees⟩
  · rw [accepted] at agrees
    obtain ⟨used, read, _, _, represented⟩ := agrees
    obtain ⟨_, chars, canonical⟩ := StructuredFields.parsed_field_serializes kind _ value accepted
    refine ⟨used, out, chars.map fun c => UInt8.ofNat c.toNat, read,
      by simp [StructuredFields.Serializes, StructuredFields.serializeBytes, canonical], fun target fits => ?_⟩
    simp only [List.length_map] at fits
    obtain ⟨written, encoded, octets, write, count, named, layout⟩ :=
      write_represented_field input target used 0#usize out value chars represented canonical fits
    have size : octets.length = written.val := by
      rw [count, ← named, List.length_map]
    refine ⟨written, encoded, write, ?_, ?_⟩
    · rw [layout, ← size, List.take_left, ← named, chars_octets]
    · rw [layout, ← size, List.drop_left]

/-- The public Structured Fields parser decides the RFC 9651 §4.2 grammar of
    the selected field type: it refuses with `Syntax` exactly the octets the
    RFC parser refuses, and on the octets the RFC parses to `value` it
    succeeds with an arena that the public writer serializes to the RFC's
    canonical serialization of `value` (§4.1). The arena has one node per
    input octet and one more. -/
theorem field_rfc (input : Slice U8) (nodes : Slice sf.Node) (kind : StructuredFields.Kind)
    (room : input.val.length + 1 < nodes.val.length) :
    (StructuredFields.parseBytes kind (input.val.map fun b => UInt8.ofNat b.val) = none →
      ∃ out, sf.parse input (match kind with
        | .item => .Item | .list => .List | .dictionary => .Dictionary) nodes = .ok (.Err .Syntax, out)) ∧
    ∀ value, StructuredFields.Parses kind (input.val.map fun b => UInt8.ofNat b.val) value →
      ∃ used stored wire, sf.parse input (match kind with
        | .item => .Item | .list => .List | .dictionary => .Dictionary) nodes = .ok (.Ok used, stored) ∧
        StructuredFields.Serializes value wire ∧
        ∀ out : Slice U8, wire.length ≤ out.val.length →
          ∃ written encoded, sf.serialize.write_node input stored 0#usize out = .ok (.Ok written, encoded) ∧
            (encoded.val.take written.val).map (fun b => UInt8.ofNat b.val) = wire ∧
            encoded.val.drop written.val = out.val.drop written.val := by
  cases kind <;> exact field_translated input nodes _ room

/-- RFC 9651 §§3.1–3.3.7: the public parser supports every field whose sizes
    are within the minimum sizes the RFC requires a parser to support (and
    any larger field), given an arena of one node per input octet and one
    more. -/
theorem minimum_rfc (limits : StructuredFields.Limits) (_minimum : StructuredFields.MeetsMinimum limits)
    (input : Slice U8) (nodes : Slice sf.Node) (kind : StructuredFields.Kind) (value : StructuredFields.Field)
    (parsed : StructuredFields.Parses kind (input.val.map fun b => UInt8.ofNat b.val) value)
    (_within : StructuredFields.FieldWithin limits value)
    (room : input.val.length + 1 < nodes.val.length) :
    ∃ used stored, sf.parse input (match kind with
      | .item => .Item | .list => .List | .dictionary => .Dictionary) nodes = .ok (.Ok used, stored) := by
  obtain ⟨used, stored, _, run, _⟩ := (field_rfc input nodes kind room).2 value parsed
  exact ⟨used, stored, run⟩

/-- The public payload decoder on the content of a Byte Sequence (the
    octets between its colons) returns the RFC 9651 §4.2.7 base64 decoding
    of that content, writing it at the start of the output and leaving the
    rest as it was, or refuses with `Syntax`, before writing, exactly where
    the RFC decoding fails. A short output takes the prefix that fits and
    reports `Capacity`. -/
theorem byte_sequence_decode_rfc (input out : Slice U8) (span : sf.Span)
    (ordered : span.start.val ≤ span.end.val) (inside : span.end.val ≤ input.val.length) :
    match StructuredFields.decode64 (((input.val.drop span.start.val).take
        (span.end.val - span.start.val)).map fun b => Char.ofNat b.val) with
    | none => sf.payload.decode_payload input (.Bytes span) out = .ok (.Err .Syntax, out)
    | some value =>
      ∃ status after, sf.payload.decode_payload input (.Bytes span) out = .ok (status, after) ∧
        after.val.length = out.val.length ∧
        after.val.map (fun b => UInt8.ofNat b.val) =
          value.take out.val.length ++ (out.val.map fun b => UInt8.ofNat b.val).drop value.length ∧
        if value.length ≤ out.val.length then ∃ count, status = .Ok count ∧ count.val = value.length
        else status = .Err .Capacity := by
  have stores := byte_sequence_decode_refines input out span
  rw [ite_eq_left (And.intro ordered inside)] at stores
  unfold StoresByteSequence at stores
  simp only [List.slice] at stores
  split
  · rename_i refused
    have refused' : StructuredFields.decode64 (((input.val.drop span.start.val).take
        (span.end.val - span.start.val)).map charOf) = none := refused
    rw [refused'] at stores
    exact stores
  · rename_i value decoded
    have decoded' : StructuredFields.decode64 (((input.val.drop span.start.val).take
        (span.end.val - span.start.val)).map charOf) = some value := decoded
    rw [decoded'] at stores
    exact stores

/-- The public Byte Sequence writer emits the RFC 9651 §4.1.8 serialization
    of the octets it is given, and leaves the rest of the output as it was. -/
theorem byte_sequence_write_rfc (value out : Slice U8) (wire : List Char)
    (serialized : StructuredFields.serializeBare
      (.bytes (value.val.map fun b => UInt8.ofNat b.val)) = some wire)
    (room : wire.length ≤ out.val.length) :
    ∃ written encoded, sf.payload.write_bytes value out = .ok (.Ok written, encoded) ∧
      encoded.val.length = out.val.length ∧
      (encoded.val.take written.val).map (fun b => Char.ofNat b.val) = wire ∧
      encoded.val.drop written.val = out.val.drop written.val := by
  simp only [StructuredFields.serializeBare, Option.some.injEq] at serialized
  subst wire
  obtain ⟨written, encoded, octets, write, count, layout, named⟩ :=
    write_raw_byte_sequence_refines value out (by simp at room; omega)
  have whole := outputAt_zero out encoded octets layout
  refine ⟨written, encoded, write, layout.1, ?_, ?_⟩
  · rw [whole, count, List.take_left]
    exact named
  · rw [whole, count, List.drop_left]

end HttpsigInterface

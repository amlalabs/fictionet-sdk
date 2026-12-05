module

public import HttpsigProofs.Lemmas.QueryEncoding
public import HttpsigProofs.Lemmas.QueryUtf8Write
public import HttpsigProofs.Top.FieldRfc

@[expose] public section

/-! # The query parameter codec against RFC 9421 §2.2.8

The `@query-param` component reads names and values with the HTML URL form
decoding RFC 9421 §2.2.8 names (`SignatureBase.decodeFormOctets`, then
`SignatureBase.decodeUtf8`) and writes them re-encoded
(`SignatureBase.encodeFormText`). These are the translated decoder, encoder
and comparison against those rules. -/

namespace HttpsigInterface

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

private theorem byte_octet (b : UInt8) : queryByte (queryOctet b) = b := by
  simp [queryByte, queryOctet]

private theorem bytes_octets (bytes : List UInt8) :
    (bytes.map queryOctet).map (fun b => UInt8.ofNat b.val) = bytes := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id bytes]
  apply List.map_congr_left
  intro b _
  exact byte_octet b

/-- The form decoder writes the RFC 9421 §2.2.8 form decoding
    (`application/x-www-form-urlencoded` percent and plus decoding) of its
    input at the start of the output, and leaves the rest as it was. -/
theorem form_decode_rfc (raw out : Slice U8)
    (room : (SignatureBase.decodeFormOctets (raw.val.map fun b => UInt8.ofNat b.val)).length ≤
      out.val.length) :
    ∃ stop final, signature.query.decode_form raw out = .ok (.Ok stop, final) ∧
      final.val.length = out.val.length ∧
      (final.val.take stop.val).map (fun b => UInt8.ofNat b.val) =
        SignatureBase.decodeFormOctets (raw.val.map fun b => UInt8.ofNat b.val) ∧
      final.val.drop stop.val = out.val.drop stop.val := by
  obtain ⟨stop, final, run, count, layout⟩ := query_decode_form_refines raw out room
  have flat := outputAt_zero out final _ layout
  have size : stop.val = ((SignatureBase.decodeFormOctets (raw.val.map queryByte)).map queryOctet).length :=
    count
  refine ⟨stop, final, run, layout.1, ?_, ?_⟩
  · rw [flat, size, List.take_left, bytes_octets]
    rfl
  · rw [flat, size, List.drop_left]

/-- The form encoder writes the RFC 9421 §2.2.8 re-encoding
    (`SignatureBase.encodeFormText`) of the text its input decodes to as
    UTF-8, at the start of the output, and leaves the rest as it was. -/
theorem form_encode_rfc (decoded out : Slice U8)
    (room : (SignatureBase.encodeFormText (SignatureBase.decodeUtf8
      (decoded.val.map fun b => UInt8.ofNat b.val) .initial)).toUTF8.toList.length ≤ out.val.length) :
    ∃ stop final, signature.query.write_encoded decoded out = .ok (.Ok stop, final) ∧
      final.val.length = out.val.length ∧
      (final.val.take stop.val).map (fun b => UInt8.ofNat b.val) =
        (SignatureBase.encodeFormText (SignatureBase.decodeUtf8
          (decoded.val.map fun b => UInt8.ofNat b.val) .initial)).toUTF8.toList ∧
      final.val.drop stop.val = out.val.drop stop.val := by
  have text := query_encoded_text_eq (SignatureBase.decodeUtf8 (decoded.val.map queryByte) .initial)
  obtain ⟨final, stop, run, count, layout⟩ := query_write_encoded_refines decoded out (by
    rw [text, List.length_map]
    exact room)
  rw [text] at count layout
  have flat := outputAt_zero out final _ layout
  refine ⟨stop, final, run, layout.1, ?_, ?_⟩
  · rw [flat, count, List.take_left, bytes_octets]
    rfl
  · rw [flat, count, List.drop_left]

/-- The comparison the `@query-param` lookup uses holds exactly when the
    RFC 9421 §2.2.8 re-encoding of the decoded name is the encoded name. -/
theorem form_matches_rfc (decoded encoded : Slice U8) :
    signature.query.matches_encoded decoded encoded = .ok
      (decide ((SignatureBase.encodeFormText (SignatureBase.decodeUtf8
        (decoded.val.map fun b => UInt8.ofNat b.val) .initial)).toUTF8.toList =
          encoded.val.map fun b => UInt8.ofNat b.val)) := by
  rw [query_matches_encoded_refines, query_encoded_text_eq]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · intro same
    rw [← same, bytes_octets]
    rfl
  · intro same
    have back := congrArg (List.map queryOctet) same
    rw [List.map_map] at back
    have octets : ∀ b : U8, queryOctet (UInt8.ofNat b.val) = b := by
      intro b
      apply UScalar.eq_imp
      simp [queryOctet, Nat.mod_eq_of_lt (show b.val < 256 by scalar_tac)]
    rw [show (queryOctet ∘ fun b : U8 => UInt8.ofNat b.val) = id from funext octets, List.map_id] at back
    exact back

end HttpsigInterface

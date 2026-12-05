module

public import JsonProofs.Lemmas.EncoderUtf8
public import JsonProofs.Lemmas.StringRefinement
public import JsonProofs.Effect.Lex.Utf8
public import JsonProofs.Effect.Lex.Escape

public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

theorem scalar_at_leading (input : Slice U8) (start : Usize) (byte : U8)
    (tail : List U8) (source : input.val.drop start.val = byte :: tail)
    (nonAscii : 127 < byte.val) :
    lex.scalar_at input start = lex.utf8_at input start byte := by
  have inside : start.val < input.length := by
    by_contra! outside
    rw [List.drop_eq_nil_of_le outside] at source
    contradiction
  have same : input.val[start.val] = byte := List.cons.inj
    ((List.drop_eq_getElem_cons inside).symm.trans source) |>.1
  exact scalar_at_utf8_lead input start byte (same ▸ lexerByteInBounds input start inside) nonAscii

/-- Outcome of `lex.scalar_at` reading a canonical UTF-8 literal scalar. -/
structure ScalarUtf8Eval (input : Slice U8) (start : Usize) (scalar : Char) where
  ending : Usize
  code : U32
  eval : lex.scalar_at input start = ok (.Ok (ending, code, .Canonical))
  end_val : ending.val = start.val + scalar.utf8Size
  code_val : code.val = scalar.toNat

theorem scalar_at_utf8_bytes (input : Slice U8) (start : Usize) (scalar : Char)
    (rest : List U8) (wire : input.val.drop start.val = Runtime.utf8Bytes scalar.toNat ++ rest)
    (multibyte : 127 < scalar.toNat) (interoperable : Rfc.InteroperableScalar scalar) :
    Nonempty (ScalarUtf8Eval input start scalar) := by
  obtain ⟨encoded⟩ := utf8_at_encoded_bytes input start scalar rest wire multibyte interoperable
  exact
    ⟨{ ending := encoded.ending
       code := encoded.code
       eval := by
         rw [scalar_at_leading input start encoded.head encoded.tail encoded.wire encoded.non_ascii]
         exact encoded.eval
       end_val := encoded.end_val
       code_val := encoded.code_val }⟩

private theorem toLeanOctet_injective :
    ∀ a b : U8, UInt8.ofNat a.val = UInt8.ofNat b.val → a = b := by
  intro a b same
  apply UScalar.eq_of_val_eq
  have values := congrArg UInt8.toNat same
  have aBound : a.val < 256 := by scalar_tac
  have bBound : b.val < 256 := by scalar_tac
  simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt aBound, Nat.mod_eq_of_lt bBound] using values

/-- On the independent UTF-8 encoding of any interoperable multibyte
character, the translated scalar reader returns that character, consumes its
exact UTF-8 byte count, and classifies the literal as canonical. -/
theorem scalar_at_utf8_literal (input : Slice U8) (start : Usize) (scalar : Char) (rest : List U8)
    (wire : (input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val) =
      String.utf8EncodeChar scalar ++ rest.map (fun byte => UInt8.ofNat byte.val))
    (multibyte : 127 < scalar.toNat) (interoperable : Rfc.InteroperableScalar scalar) :
    Nonempty (ScalarUtf8Eval input start scalar) := by
  rw [← Runtime.utf8Bytes_agrees, ← List.map_append] at wire
  exact scalar_at_utf8_bytes input start scalar rest
    ((List.map_inj_right toLeanOctet_injective).mp wire) multibyte interoperable

/-- A successful independent UTF-8 decode of the source suffix determines
the translated literal read, including the decoder's byte advance. -/
theorem scalar_at_utf8_decoded (input : Slice U8) (start : Usize) (scalar : Char)
    (read : ((input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val)).toByteArray.utf8DecodeChar? 0 =
      some scalar)
    (multibyte : 127 < scalar.toNat) (interoperable : Rfc.InteroperableScalar scalar) :
    Nonempty (ScalarUtf8Eval input start scalar) := by
  obtain ⟨suffix, split⟩ := ByteArray.exists_of_utf8DecodeChar?_eq_some read
  have wire := congrArg (fun bytes : ByteArray => bytes.data.toList) split
  simp only [List.data_toByteArray, ByteArray.toList_data_append, List.toList_toArray] at wire
  have matchingSuffix := congrArg (List.drop (String.utf8EncodeChar scalar).length) wire
  rw [List.drop_left, ← List.map_drop] at matchingSuffix
  rw [← matchingSuffix] at wire
  exact scalar_at_utf8_literal input start scalar _ wire multibyte interoperable

end JsonProtoSpec

module

public import HttpsigProofs.Lemmas.SignatureLowercase
public import HttpsigProofs.Top.FieldRfc
public import SignatureBase

@[expose] public section

/-! # The lowercase writer against RFC 9421 §2.2.3 and §2.2.4

`signature::value::write_lowercase` writes the scheme and the authority of
a request lowercased, the RFC's `SignatureBase.lowercase` (ASCII lowercase,
`StructuredFields.lowerASCII`). -/

namespace HttpsigInterface

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

private theorem lowercase_octet_char (b : U8) :
    charOf (lowercaseOctet b) = StructuredFields.lowerASCII (charOf b) := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256,
      charOf (lowercaseOctet (octet i)) = StructuredFields.lowerASCII (charOf (octet i)) := by
    decide +kernel
  let i : Fin 256 := ⟨b.val, by scalar_tac⟩
  have eq : octet i = b := by
    apply UScalar.eq_imp
    simp [octet, i]
  simpa only [eq] using checked i

/-- On a nonempty value of visible ASCII with no leading or trailing space
    (a derived component value, RFC 9421 §2.2), the lowercase writer emits
    `SignatureBase.lowercase` of the value read as ASCII and leaves the rest
    of the output as it was. -/
theorem lowercase_write_rfc (value out : Slice U8) (nonempty : value.val ≠ [])
    (visible : ∀ b ∈ value.val, 32 ≤ b.val ∧ b.val ≤ 126)
    (noLeadingSpace : value.val.head? ≠ some 32#u8) (noTrailingSpace : value.val.getLast? ≠ some 32#u8)
    (room : value.val.length ≤ out.val.length) :
    ∃ written encoded, signature.value.write_lowercase value out = .ok (.Ok written, encoded) ∧
      encoded.val.length = out.val.length ∧
      (encoded.val.take written.val).map (fun b => Char.ofNat b.val) =
        (SignatureBase.lowercase (String.ofList (value.val.map fun b => Char.ofNat b.val))).toList ∧
      encoded.val.drop written.val = out.val.drop written.val := by
  obtain ⟨written, encoded, run, count, layout⟩ :=
    write_lowercase_refines value out nonempty ⟨visible, noLeadingSpace, noTrailingSpace⟩ room
  have flat := outputAt_zero out encoded _ layout
  have size : written.val = (value.val.map lowercaseOctet).length := by rw [count, List.length_map]
  refine ⟨written, encoded, run, layout.1, ?_, ?_⟩
  · rw [flat, size, List.take_left]
    simp only [SignatureBase.lowercase, String.toList_ofList, List.map_map]
    apply List.map_congr_left
    intro b _
    exact lowercase_octet_char b
  · rw [flat, size, List.drop_left]

end HttpsigInterface

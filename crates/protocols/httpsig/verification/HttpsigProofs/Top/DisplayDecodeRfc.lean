module

public import HttpsigProofs.Lemmas.DisplayDecode
public import HttpsigProofs.Top.FieldRfc
public import FictionetProtoHttpsig.Groups.sf_payload_decode_display_loop
import all HttpsigProofs.Lemmas.DisplayDecode
import all HttpsigProofs.Lemmas.DisplayString

@[expose] public section

/-! # The Display String payload decoder against RFC 9651 §4.2.10

`sf::payload::decode_payload` on a Display String's content (the octets
between `%"` and the closing quote) returns the octets the RFC's
`StructuredFields.parseDisplay` reads from that content and the closing
quote when they are UTF-8, and refuses with `Syntax` exactly where the RFC
fails: the parser refuses, or the octets are not UTF-8. -/

namespace HttpsigInterface

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

/-- The public payload decoder on the content of a Display String returns
    the octets RFC 9651 §4.2.10 reads from that content and the closing
    quote when they are UTF-8, writing them at the start of the output and
    leaving the rest as it was; it refuses with `Syntax` exactly where the
    RFC fails, the parser refusing or the octets not being UTF-8. The
    output has room for one octet per content octet. -/
theorem display_decode_rfc (input out : Slice U8) (span : sf.Span)
    (ordered : span.start.val ≤ span.end.val) (inside : span.end.val ≤ input.val.length)
    (room : span.end.val - span.start.val ≤ out.val.length) :
    match StructuredFields.parseDisplay ((((input.val.drop span.start.val).take
        (span.end.val - span.start.val)).map fun b => Char.ofNat b.val) ++ ['"']) with
    | some (bytes, []) =>
      match String.fromUTF8? bytes.toByteArray with
      | some _ =>
        ∃ count after, sf.payload.decode_payload input (.Display span) out = .ok (.Ok count, after) ∧
          after.val.length = out.val.length ∧
          (after.val.take count.val).map (fun b => UInt8.ofNat b.val) = bytes ∧
          after.val.drop count.val = out.val.drop count.val
      | none => ∃ after, sf.payload.decode_payload input (.Display span) out = .ok (.Err .Syntax, after)
    | _ => ∃ after, sf.payload.decode_payload input (.Display span) out = .ok (.Err .Syntax, after) := by
  have access := span_bounds span input
  rw [ite_eq_left (And.intro ordered inside)] at access
  obtain ⟨encoded, sliced, content, size⟩ := access
  have decodes : ∀ r, sf.payload.decode_display_loop encoded out ⟨0#usize⟩ 0#usize ⟨0#u8, 128#u8, 191#u8⟩ = r →
      sf.payload.decode_payload input (.Display span) out = r := by
    intro r run
    rw [decode_payload_display input out span encoded sliced, decode_display_eq, run]
  have contentEq : ((input.val.drop span.start.val).take (span.end.val - span.start.val)).map
      (fun b => Char.ofNat b.val) = encoded.val.map charOf := by
    rw [content]
    rfl
  rw [contentEq]
  have zero : (0#usize : Usize).val = 0 := rfl
  have zeroAt : (⟨0#usize⟩ : sf.payload.Writer).at.val = 0 := rfl
  have cases := decode_display_cases encoded encoded.val.length out ⟨0#usize⟩ 0#usize
    ⟨0#u8, 128#u8, 191#u8⟩ (by omega) (by omega) (by rw [zeroAt]; omega)
  rw [zero, List.drop_zero] at cases
  split
  · rename_i bytes parsed
    split
    · rename_i s utf8
      rcases cases with ⟨count, result, value, octets, run, reparsed, _, chars, counted, layout⟩ |
          ⟨result, run, refused⟩
      · rw [parsed] at reparsed
        have valueEq : bytes = value := (Prod.mk.inj (Option.some.inj reparsed)).1
        have flat := outputAt_zero out result _ layout
        refine ⟨count, result, decodes _ run, layout.1, ?_, ?_⟩
        · rw [flat, counted, Nat.zero_add, List.take_left, chars, valueEq]
        · rw [flat, counted, Nat.zero_add, List.drop_left]
      · exfalso
        exact refused bytes parsed ((displayUtf8Valid_iff_fromUTF8 bytes).mpr (by rw [utf8]; rfl))
    · rename_i utf8
      rcases cases with ⟨count, result, value, octets, run, reparsed, valid, _, _, _⟩ | ⟨result, run, _⟩
      · exfalso
        rw [parsed] at reparsed
        have valueEq : bytes = value := (Prod.mk.inj (Option.some.inj reparsed)).1
        subst valueEq
        have some := (displayUtf8Valid_iff_fromUTF8 bytes).mp valid
        rw [utf8] at some
        simp at some
      · exact ⟨result, decodes _ run⟩
  · rename_i refusedParse
    rcases cases with ⟨count, result, value, octets, run, reparsed, _, _, _, _⟩ | ⟨result, run, _⟩
    · exact absurd reparsed (refusedParse value)
    · exact ⟨result, decodes _ run⟩

end HttpsigInterface

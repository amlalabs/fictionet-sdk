import RfcAcceptance
import Asn1Header
import Asn1Encode

/-! # ASN.1 DER: the RFC acceptance test

The top theorems of this package, each checked by `#rfc_acceptance`
against `rfc/asn1` (`Asn1Spec`), and the coverage of the spec's codec
rules. See `core/verification/README.md`, "The RFC acceptance test".
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 fictionet_codec

namespace Asn1Acceptance

/-- The header the mutant `claimsNull` reports after any octet: universal 5. -/
def null5 : asn1.Header := ⟨⟨.Universal, false, 5#u32⟩, .Definite 0#usize⟩

/-- The start state of `Header::parser(Der)`. -/
def start : asn1.GetHeader :=
  Asn1HeaderSteps.ghAt 0#u8 ⟨.Universal, false, 0#u32⟩ (Asn1HeaderSteps.numAt 0#u128 false)
    (Asn1HeaderSteps.lenAt 0#u8 false 0#usize) 0#usize

#rfc_acceptance Asn1Header.header_decode_sound
  (witness := by
    obtain ⟨s, s', h, hrun, hnext, _⟩ := Asn1Header.header_decode_complete [1#u8, 1#u8]
      ⟨.universal, 1⟩ false [1] [] 1 rfl rfl (by decide) (by decide)
    exact ⟨[1#u8, 1#u8], s, s', h, hrun, hnext, trivial⟩)
  (mutant asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte :=
    fun s _ => ok { s with out := some (.Ok (.Last null5)) })
  (refutes := fun claim => by
    have hrun : (asn1.Header.parser .Der >>= fun p => ([1#u8, 1#u8] : List U8).foldlM
          (fun (s : asn1.GetHeader) (_ : U8) => ok { s with out := some (.Ok (.Last null5)) }) p) =
        ok { start with out := some (.Ok (.Last null5)) } := by
      rw [Asn1HeaderSteps.parser_der]
      simp [List.foldlM_cons, start]
    obtain ⟨t, c, r1, n, hid, _, ht, _⟩ := claim [1#u8, 1#u8] _ _ null5 hrun rfl
    have hspec : Asn1Spec.readIdentifier ([1#u8, 1#u8].map fun b => UInt8.ofNat b.val) =
        .ok (⟨.universal, 1⟩, false, [1]) := rfl
    rw [hspec] at hid
    simp only [Except.ok.injEq, Prod.mk.injEq] at hid
    rw [← hid.1] at ht
    simp [null5] at ht)
  (pin := 10426867679389180613)

#rfc_acceptance Asn1Header.header_decode_complete
  (witness := ⟨[1#u8, 1#u8], ⟨.universal, 1⟩, false, [1], [], 1, rfl, rfl, by decide, by decide,
    trivial⟩)
  (mutant asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    obtain ⟨s, s', h, hrun, hnext, _⟩ := claim [1#u8, 1#u8] ⟨.universal, 1⟩ false [1] [] 1
      rfl rfl (by decide) (by decide)
    rw [Asn1HeaderSteps.parser_der] at hrun
    simp [List.foldlM_cons] at hrun
    subst hrun
    rw [Asn1Header.next_eq] at hnext
    simp [Asn1HeaderSteps.ghAt] at hnext)
  (pin := 5941647263292542795)

#rfc_acceptance Asn1Header.header_decode_rejects
  (witness := ⟨[1#u8, 128#u8], .indefiniteLength, by decide, Or.inr ⟨_, _, _, rfl, rfl⟩,
    trivial⟩)
  (mutant asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    obtain ⟨s, s', err, hrun, hnext⟩ := claim [1#u8, 128#u8] .indefiniteLength (by decide)
      (Or.inr ⟨_, _, _, rfl, rfl⟩)
    rw [Asn1HeaderSteps.parser_der] at hrun
    simp [List.foldlM_cons] at hrun
    subst hrun
    rw [Asn1Header.next_eq] at hnext
    simp [Asn1HeaderSteps.ghAt] at hnext)
  (pin := 15570448007506997110)

#rfc_acceptance Asn1Encode.header_encode_rfc
  (witness := ⟨⟨.Universal, false, 1#u32⟩, 1#usize, by simp, by simp, trivial⟩)
  (mutant asn1.Header.emitter := fun _ _ => ok (.Err .Tag))
  (refutes := fun claim => by
    obtain ⟨p, hp, _⟩ := claim ⟨.Universal, false, 1#u32⟩ 1#usize (by simp) (by simp)
    simp at hp)
  (pin := 17957588007935298554)

#rfc_acceptance Asn1Encode.header_round_trip
  (witness := ⟨⟨.Universal, false, 1#u32⟩, 1#usize, by simp, by simp, [], trivial⟩)
  (mutant asn1.Header.emitter := fun _ _ => ok (.Err .Tag))
  (refutes := fun claim => by
    obtain ⟨p, s, s', hp, _⟩ := claim ⟨.Universal, false, 1#u32⟩ 1#usize (by simp) (by simp) []
    simp at hp)
  (pin := 10351971315842653195)

#rfc_coverage (spec := Asn1ProtoSpec)
  Asn1Spec.readIdentifier => Asn1Header.header_decode_sound
  Asn1Spec.readLength => Asn1Header.header_decode_complete
  Asn1Spec.readTagNumber => Asn1Header.header_decode_sound
  Asn1Spec.identifierOctets => Asn1Encode.header_encode_rfc
  Asn1Spec.lengthOctets => Asn1Encode.header_encode_rfc
  Asn1Spec.readTlv => not covered
  Asn1Spec.PrimDecodes => not covered
  Asn1Spec.PrimError => not covered
  Asn1Spec.Decodes => not covered
  Asn1Spec.Encodes => not covered
  Asn1Spec.Fails => not covered
  Asn1Spec.MessageFails => not covered
  Asn1Spec.DecoderCorrect => not covered
  Asn1Spec.EncoderCorrect => not covered

end Asn1Acceptance

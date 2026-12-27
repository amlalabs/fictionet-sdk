import RfcAcceptance
import Asn1Proofs.Lemmas.Header
import Asn1Proofs.Top.Encode
import Asn1Proofs.Lemmas.Prim
import Asn1Proofs.Lemmas.Time
import Asn1Proofs.Top.Utf8
import Asn1Proofs.Top.SetOrder

/-! # ASN.1 DER: the RFC acceptance test

The top theorems of this package, each checked by `#rfc_acceptance`
against `rfc/asn1` (`Asn1Spec`), and the coverage of the spec's codec
rules. See `core/verification/README.md`, "The RFC acceptance test".
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 fictionet_codec

namespace Asn1Acceptance

/-- The header the mutant `claimsNull` reports after any octet: universal 5. -/
def null5 : asn1.Header := ⟨⟨.Universal, false, 5#u32⟩, .Definite 0#usize⟩

/-- A universal SET tag, constructed. -/
def set17 : asn1.Tag := ⟨.Universal, true, 17#u32⟩

/-- A frame holding a SET's components in canonical order, whose previous
child was universal 1 (BOOLEAN). -/
def setFrame : asn1.Open :=
  ⟨set17, 0#usize, none,
    ⟨.Ok (), set17, 0#usize, 0#u8, 0#u8, false, 0#u32, 0#u8, 0#u32, false, 0#u64, 0#usize, 0#u8,
      0#usize, 0#u32, 0#usize⟩,
    true, some ⟨.Universal, false, 1#u32⟩, 0#u8⟩

theorem set17_string : asn1.Tag.string set17 = ok false :=
  Asn1Proofs.Effect.tag_string_false_of_u17 set17 rfl rfl

/-- The start state of `Header::parser(Der)`. -/
def start : asn1.GetHeader :=
  Asn1HeaderSteps.ghAt 0#u8 ⟨.Universal, false, 0#u32⟩ (Asn1HeaderSteps.numAt 0#u128 false)
    (Asn1HeaderSteps.lenAt 0#u8 false 0#usize) 0#usize

#rfc_acceptance Asn1Header.header_decode_sound
  (witness := by
    obtain ⟨s, s', h, hrun, hnext, _⟩ := Asn1Header.header_decode_complete [1#u8, 1#u8]
      ⟨.universal, 1⟩ false [1] [] 1 rfl rfl (by decide) (by scalar_tac)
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
  (pin := 10524628640343396644)

#rfc_acceptance Asn1Header.header_decode_complete
  (witness := ⟨[1#u8, 1#u8], ⟨.universal, 1⟩, false, [1], [], 1, rfl, rfl, by decide,
    by scalar_tac, trivial⟩)
  (mutant asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    obtain ⟨s, s', h, hrun, hnext, _⟩ := claim [1#u8, 1#u8] ⟨.universal, 1⟩ false [1] [] 1
      rfl rfl (by decide) (by scalar_tac)
    rw [Asn1HeaderSteps.parser_der] at hrun
    simp [List.foldlM_cons] at hrun
    subst hrun
    rw [Asn1Header.next_eq] at hnext
    simp [Asn1HeaderSteps.ghAt] at hnext)
  (pin := 6435374899352632264)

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
  (pin := 3733813584189958936)

#rfc_acceptance Asn1Encode.header_encode_rfc
  (witness := ⟨⟨.Universal, false, 1#u32⟩, 1#usize, trivial⟩)
  (mutant asn1.Header.emitter := fun _ _ => ok (.Err .Tag))
  (refutes := fun claim => by
    obtain ⟨p, hp, _⟩ := claim ⟨.Universal, false, 1#u32⟩ 1#usize
    simp at hp)
  (pin := 4986935182305384927)

#rfc_acceptance Asn1Encode.header_encode_length_rfc
  (witness := ⟨⟨.Universal, false, 1#u32⟩, 1#usize, trivial⟩)
  (mutant asn1.Header.emitter := fun _ _ => ok (.Err .Tag))
  (refutes := fun claim => by
    obtain ⟨p, hp, _⟩ := claim ⟨.Universal, false, 1#u32⟩ 1#usize
    simp at hp)
  (pin := 18238389917718666243)

#rfc_acceptance Asn1Encode.header_round_trip
  (witness := ⟨⟨.Universal, false, 1#u32⟩, 1#usize, [], trivial⟩)
  (mutant asn1.Header.emitter := fun _ _ => ok (.Err .Tag))
  (refutes := fun claim => by
    obtain ⟨p, s, s', hp, _⟩ := claim ⟨.Universal, false, 1#u32⟩ 1#usize []
    simp at hp)
  (pin := 14428222496522857253)

#rfc_acceptance Asn1Prim.contents_decode_rfc
  (witness := ⟨.boolean, Or.inl rfl, ⟨.Universal, false, 1#u32⟩, rfl, rfl, [255#u8], trivial⟩)
  (mutant asn1.Check.advance_byte := fun s _ _ => ok (.Ok (), s))
  (refutes := fun claim => by
    obtain ⟨r, hr, hiff, _⟩ := claim .boolean (Or.inl rfl) ⟨.Universal, false, 1#u32⟩ rfl rfl
      [255#u8]
    have hv : ∃ v, Asn1Spec.PrimDecodes .boolean ([255#u8].map fun b => UInt8.ofNat b.val) v :=
      ⟨.boolean true, Or.inr ⟨rfl, rfl⟩⟩
    rw [hiff.2 hv] at hr
    obtain ⟨hc⟩ := Asn1Proofs.Effect.check_new_effect ⟨.Universal, false, 1#u32⟩
    simp [hc.call, hc.resultEq, hc.tagEq, hc.countEq] at hr
    rw [Asn1Proofs.Effect.finish_boolean_effect _ rfl rfl,
      Asn1Proofs.Effect.boolean_finish_effect] at hr
    change ok (core.result.Result.Err asn1.Error.Boolean) = ok (core.result.Result.Ok ()) at hr
    simp at hr)
  (pin := 14767361333536019187)

#rfc_acceptance Asn1Time.time_decode_rfc
  (witness := ⟨.utcTime, Or.inl rfl, ⟨.Universal, false, 23#u32⟩, rfl, rfl,
    [48#u8, 48#u8, 48#u8, 49#u8, 48#u8, 49#u8, 48#u8, 48#u8, 48#u8, 48#u8, 48#u8, 48#u8, 90#u8],
    trivial⟩)
  (mutant asn1.Check.advance_byte := fun s _ _ => ok (.Ok (), s))
  (refutes := fun claim => by
    obtain ⟨r, hr, hiff, _⟩ := claim .utcTime (Or.inl rfl) ⟨.Universal, false, 23#u32⟩ rfl rfl
      [48#u8, 48#u8, 48#u8, 49#u8, 48#u8, 49#u8, 48#u8, 48#u8, 48#u8, 48#u8, 48#u8, 48#u8, 90#u8]
    have hv : ∃ v, Asn1Spec.PrimDecodes .utcTime ([48#u8, 48#u8, 48#u8, 49#u8, 48#u8, 49#u8, 48#u8,
        48#u8, 48#u8, 48#u8, 48#u8, 48#u8, 90#u8].map fun b => UInt8.ofNat b.val) v :=
      ⟨_, ⟨0, 1, 1, 0, 0, 0⟩, ⟨by decide, by decide, by unfold Asn1Spec.ValidDate; decide,
        by decide, by decide, by decide⟩, rfl⟩
    rw [hiff.2 hv] at hr
    obtain ⟨hc⟩ := Asn1Proofs.Effect.check_new_effect ⟨.Universal, false, 23#u32⟩
    simp [hc.call, hc.resultEq, hc.tagEq, hc.timePhaseEq, hc.timeDigitsEq, hc.timeValueEq] at hr
    rw [Asn1Prim.finish_number _ rfl] at hr
    change asn1.Check.time_finish _ .Der = _ at hr
    rw [Asn1Time.time_finish_eq _ true rfl (by dsimp; decide) (by dsimp; decide) (Or.inl rfl)] at hr
    simp [Asn1Time.full] at hr)
  (pin := 13951311676848197688)

#rfc_acceptance Asn1Utf8.utf8_decode_rfc
  (witness := ⟨.string .utf8, rfl, ⟨.Universal, false, 12#u32⟩, rfl, rfl, [65#u8],
    trivial⟩)
  (mutant asn1.Check.advance_byte := fun s _ _ => ok (.Ok (), s))
  (refutes := fun claim => by
    obtain ⟨r, hr, hiff, _⟩ := claim (.string .utf8) rfl ⟨.Universal, false, 12#u32⟩ rfl rfl
      [255#u8]
    have hnot : ¬ ∃ v, Asn1Spec.PrimDecodes (.string .utf8)
        ([255#u8].map fun b => UInt8.ofNat b.val) v := by
      rw [← Asn1Utf8.utf8_spec]
      rintro ⟨_, st, hst, _⟩
      simp [Asn1Utf8.urun, Asn1Utf8.ustep, Asn1Utf8.u0] at hst
    have hr' : r ≠ .Ok () := fun h => hnot (hiff.1 h)
    obtain ⟨hc⟩ := Asn1Proofs.Effect.check_new_effect ⟨.Universal, false, 12#u32⟩
    simp [hc.call, hc.resultEq, hc.tagEq, hc.continuedEq, hc.digitsEq] at hr
    rw [Asn1Prim.finish_number _ rfl] at hr
    change asn1.text_finish _ = _ at hr
    rw [Asn1Utf8.text_finish_eq] at hr
    simp at hr
    exact hr' hr.symm)
  (pin := 2792243594877183164)

#rfc_acceptance Asn1SetOrder.set_order_rfc
  (witness := ⟨setFrame, ⟨.Universal, false, 1#u32⟩, ⟨.Universal, false, 2#u32⟩, set17_string,
    rfl, rfl, trivial⟩)
  (mutant asn1.Open.admit := fun s _ _ => ok (.Ok (), s))
  (refutes := fun claim => by
    obtain ⟨r, o', hr, hiff, _⟩ := claim setFrame ⟨.Universal, false, 1#u32⟩
      ⟨.Universal, false, 1#u32⟩ set17_string rfl rfl
    simp only [ok.injEq, Prod.mk.injEq] at hr
    have hlt := hiff.mp hr.1.symm
    simp [Asn1Spec.Tag.lt] at hlt)
  (pin := 9896801316531178931)

-- `contents_decode_rfc` states `PrimDecodes`, `PrimError`, `StringContent`,
-- `NoEscapeSequence` and `BitStringContent` for the kinds it lists: BOOLEAN,
-- INTEGER, ENUMERATED, BIT STRING without named bits, OCTET STRING, NULL,
-- OBJECT IDENTIFIER, NumericString, PrintableString, IA5String and
-- VisibleString. `time_decode_rfc` states `PrimDecodes` and `PrimError` for
-- UTCTime and GeneralizedTime, `utf8_decode_rfc` for UTF8String. All three
-- hold for contents of any length. None states them for TeletexString,
-- UniversalString, BMPString or a BIT STRING with named bits.
-- `header_decode_complete` states `readIdentifier`, `readLength` and
-- `readTagNumber` for tag numbers up to `u32::MAX` and lengths up to
-- `usize::MAX`: the crate holds a tag number in a `u32` and a length in a
-- `usize`, and refuses larger ones, which X.690 allows.
-- `header_encode_rfc` states `identifierOctets` and `lengthOctets` for every
-- tag number and length the crate holds.
#rfc_coverage (spec := Asn1.Spec.ProtoSpec)
  Asn1Spec.readIdentifier => Asn1Header.header_decode_sound
  Asn1Spec.readLength => Asn1Header.header_decode_complete
  Asn1Spec.readTagNumber => Asn1Header.header_decode_sound
  Asn1Spec.identifierOctets => Asn1Encode.header_encode_rfc
  Asn1Spec.lengthOctets => Asn1Encode.header_encode_rfc
  Asn1Spec.PrimDecodes => Asn1Prim.contents_decode_rfc
  Asn1Spec.PrimError => Asn1Prim.contents_decode_rfc
  Asn1Spec.IntegerContentOk => Asn1Prim.contents_decode_rfc
  Asn1Spec.BitStringContent => Asn1Prim.contents_decode_rfc
  Asn1Spec.OidContent => Asn1Prim.contents_decode_rfc
  Asn1Spec.SubidGroup => Asn1Prim.contents_decode_rfc
  Asn1Spec.StringContent => Asn1Prim.contents_decode_rfc
  Asn1Spec.NoEscapeSequence => Asn1Prim.contents_decode_rfc
  Asn1Spec.readTlv => not covered
  Asn1Spec.LengthEncodable => Asn1Encode.header_encode_length_rfc
  Asn1Spec.UtcTimeContent => Asn1Time.time_decode_rfc
  Asn1Spec.GenTimeContent => Asn1Time.time_decode_rfc
  Asn1Spec.ValidDate => Asn1Time.time_decode_rfc
  Asn1Spec.TeletexContent => not covered
  Asn1Spec.C1Representation => not covered
  Asn1Spec.IsCommandOctet => not covered
  Asn1Spec.ReservedUniversal => not covered
  Asn1Spec.SetOrderAnyType => not covered
  Asn1Spec.PaddedLe => not covered
  Asn1Spec.lexLe => not covered
  Asn1Spec.Tag.lt => Asn1SetOrder.set_order_rfc
  Asn1Spec.Decodes => not covered
  Asn1Spec.DecodesPrefix => not covered
  Asn1Spec.OpenPrefix => not covered
  Asn1Spec.Valid => not covered
  Asn1Spec.Encodes => not covered
  Asn1Spec.Fails => not covered
  Asn1Spec.MessageFails => not covered
  Asn1Spec.DecoderCorrect => not covered
  Asn1Spec.EncoderCorrect => not covered
  Asn1Spec.AbsentFrom => not covered
  Asn1Spec.NotEncodedAt => not covered
  Asn1Spec.TagsDisjoint => not covered
  Asn1Spec.PairwiseTagsDisjoint => not covered
  Asn1Spec.SeqTagsDistinct => not covered
  Asn1Spec.SeqExtensionTagsDistinct => not covered
  Asn1Spec.Schema.IsChoiceOrOpen => not covered
  Asn1Spec.Schema.IsNamedBits => not covered
  Asn1Spec.Schema.PrimTypeOk => not covered
  Asn1Spec.Schema.SizeOk => not covered
  Asn1Spec.Schema.ValueOk => not covered
  Asn1Spec.SizeRange.Contains => not covered
  Asn1Spec.SizeRange.Nonempty => not covered

end Asn1Acceptance

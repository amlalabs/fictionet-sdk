import RfcAcceptance
import Charsets
import CharsetsProofs.Top.Repertoire

/-! # RFC acceptance: character repertoires, preparation, ISO 2022, Punycode and IDNA

The coverage of the rules of the charsets spec (`rfc/charsets`, `Charsets`) by
the code of `crates/protocols/charsets` (`fictionet-proto-charsets`). The repertoire
checks of `repertoire.rs` are proved against `Charsets.Repertoire`
(`CharsetsRepertoire`); each mutant answers wrongly on one character the spec
classes. The other rules have no code in this crate yet and are listed as not
covered, with what does or does not implement them. See
`core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_proto_charsets

#rfc_acceptance CharsetsRepertoire.in_ranges_rfc
  (witness := ⟨Slice.from [] (by simp), 0#u32, fun i h => by simp at h,
    fun i j _ hj => by simp at hj, trivial⟩)
  (mutant repertoire.in_ranges := fun _ _ => ok false)
  (refutes := by
    intro h
    have hc := h (Slice.from [(0#u32, 0#u32)] (by scalar_tac)) 0#u32
      (fun i hi => by simp at hi; subst hi; simp)
      (fun i j hij hj => by simp at hj; omega)
    rw [Result.ok.injEq] at hc
    revert hc
    decide +kernel)
  (pin := 5337527698801921373)

#rfc_acceptance CharsetsRepertoire.is_numeric_spec
  (witness := ⟨0#u32, trivial⟩)
  (mutant repertoire.is_numeric := fun _ => ok false)
  (refutes := fun h => by
    have hc := h 48#u32
    rw [Result.ok.injEq] at hc
    revert hc
    decide +kernel)
  (pin := 9507960773844616978)

#rfc_acceptance CharsetsRepertoire.is_printable_spec
  (witness := ⟨0#u32, trivial⟩)
  (mutant repertoire.is_printable := fun _ => ok false)
  (refutes := fun h => by
    have hc := h 65#u32
    rw [Result.ok.injEq] at hc
    revert hc
    decide +kernel)
  (pin := 2014371846309379103)

#rfc_acceptance CharsetsRepertoire.is_ia5_spec
  (witness := ⟨0#u32, trivial⟩)
  (mutant repertoire.is_ia5 := fun _ => ok true)
  (refutes := fun h => by
    have hc := h 128#u32
    rw [Result.ok.injEq] at hc
    revert hc
    decide +kernel)
  (pin := 13829375249600687638)

#rfc_acceptance CharsetsRepertoire.is_visible_spec
  (witness := ⟨0#u32, trivial⟩)
  (mutant repertoire.is_visible := fun _ => ok true)
  (refutes := fun h => by
    have hc := h 127#u32
    rw [Result.ok.injEq] at hc
    revert hc
    decide +kernel)
  (pin := 5206159136550954534)

#rfc_acceptance CharsetsRepertoire.is_scalar_spec
  (witness := ⟨0#u32, trivial⟩)
  (mutant repertoire.is_scalar := fun _ => ok true)
  (refutes := fun h => by
    have hc := h 0xD800#u32
    rw [Result.ok.injEq] at hc
    revert hc
    decide +kernel)
  (pin := 16749503299147168214)

#rfc_acceptance CharsetsRepertoire.is_noncharacter_spec
  (witness := ⟨0#u32, trivial⟩)
  (mutant repertoire.is_noncharacter := fun _ => ok false)
  (refutes := fun h => by
    have hc := h 0xFFFE#u32
    rw [Result.ok.injEq] at hc
    revert hc
    decide +kernel)
  (pin := 2113432141703215928)

#rfc_acceptance CharsetsRepertoire.is_ucs_spec
  (witness := ⟨0#u32, trivial⟩)
  (mutant repertoire.is_ucs := fun _ => ok true)
  (refutes := fun h => by
    have hc := h 0xD800#u32
    rw [Result.ok.injEq] at hc
    revert hc
    decide +kernel)
  (pin := 8504617628430266759)

#rfc_acceptance CharsetsRepertoire.is_bmp_spec
  (witness := ⟨0#u32, trivial⟩)
  (mutant repertoire.is_bmp := fun _ => ok true)
  (refutes := fun h => by
    have hc := h 0x10000#u32
    rw [Result.ok.injEq] at hc
    revert hc
    decide +kernel)
  (pin := 1235282624839208829)

#rfc_acceptance CharsetsRepertoire.is_private_use_2000_spec
  (witness := ⟨0#u32, trivial⟩)
  (mutant repertoire.is_private_use_2000 := fun _ => ok false)
  (refutes := fun h => by
    have hc := h 0xF0000#u32
    rw [Result.ok.injEq] at hc
    revert hc
    decide +kernel)
  (pin := 10546524540637694252)

#rfc_acceptance CharsetsRepertoire.is_ucs_2000_spec
  (witness := ⟨0#u32, trivial⟩)
  (mutant repertoire.is_ucs_2000 := fun _ => ok true)
  (refutes := fun h => by
    have hc := h 0xD800#u32
    rw [Result.ok.injEq] at hc
    revert hc
    decide +kernel)
  (pin := 15906880166294601358)

#rfc_acceptance CharsetsRepertoire.is_bmp_2000_spec
  (witness := ⟨0#u32, trivial⟩)
  (mutant repertoire.is_bmp_2000 := fun _ => ok true)
  (refutes := fun h => by
    have hc := h 0x221#u32
    rw [Result.ok.injEq] at hc
    revert hc
    decide +kernel)
  (pin := 9992760380893455121)

#rfc_coverage (spec := Charsets.Table, Charsets.Repertoire, Charsets.Data.Ucs,
    Charsets.Data.Normalization, Charsets.Data.NormalizationTest, Charsets.Data.Stringprep,
    Charsets.Normalize, Charsets.NormalizeWork, Charsets.Hangul, Charsets.NormalizeTest,
    Charsets.Prep, Charsets.PrepFacts, Charsets.PrepAscii, Charsets.Iso2022,
    Charsets.Iso2022Work, Charsets.Iso2022ReadWork, Charsets.Iso2022Properties,
    Charsets.Punycode, Charsets.PunycodeRoundtrip, Charsets.Idna, Charsets.IdnaProperties)
  -- Repertoires of the ASN.1 string types (X.680 41; ISO/IEC 10646), in
  -- repertoire.rs. crates/protocols/asn1 checks string contents with these functions.
  Charsets.IsNumeric => CharsetsRepertoire.is_numeric_spec
  Charsets.IsPrintable => CharsetsRepertoire.is_printable_spec
  Charsets.IsIa5 => CharsetsRepertoire.is_ia5_spec
  Charsets.IsVisible => CharsetsRepertoire.is_visible_spec
  Charsets.IsUcs => CharsetsRepertoire.is_ucs_spec
  Charsets.IsBmp => CharsetsRepertoire.is_bmp_spec
  -- Range tables, scalar values, noncharacters and the repertoire of the 2000
  -- edition of ISO/IEC 10646-1, in repertoire.rs.
  Charsets.Ranges.Mem => CharsetsRepertoire.in_ranges_rfc
  Charsets.IsScalar => CharsetsRepertoire.is_scalar_spec
  Charsets.IsNoncharacter => CharsetsRepertoire.is_noncharacter_spec
  Charsets.IsUcs2000 => CharsetsRepertoire.is_ucs_2000_spec
  Charsets.IsBmp2000 => CharsetsRepertoire.is_bmp_2000_spec
  Charsets.IsPrivateUse2000 => CharsetsRepertoire.is_private_use_2000_spec
  -- RFC 4518 string preparation and Normalization Form KC (UAX #15). This crate
  -- has no code for them.
  Charsets.map => not covered
  Charsets.MapFixed => not covered
  Charsets.nfkc => not covered
  Charsets.IsJamo => not covered
  Charsets.IsPrimaryComposite => not covered
  Charsets.OrderingBuckets.FrontBound => not covered
  Charsets.OrderingBuckets.State.Valid => not covered
  Charsets.NormalizationWork.Transition => not covered
  Charsets.IsProhibited => not covered
  Charsets.insignificant => not covered
  Charsets.prepare => not covered
  Charsets.prepareSubstring => not covered
  Charsets.evaluate => not covered
  Charsets.Match => not covered
  -- ISO/IEC 2022 reading of TeletexString, VideotexString, GraphicString and
  -- GeneralString contents (X.690 8.23.5, 11.4). This crate has no code for it.
  Charsets.Iso2022.read => not covered
  Charsets.Iso2022.Ber => not covered
  Charsets.Iso2022.IsBer => not covered
  Charsets.Iso2022.derCoding => not covered
  Charsets.Iso2022.Der => not covered
  Charsets.Iso2022.IsDer => not covered
  Charsets.Iso2022.SameString => not covered
  Charsets.Iso2022.Elem.Same => not covered
  Charsets.Iso2022.Register.Extends => not covered
  Charsets.Iso2022.State.Within => not covered
  Charsets.Iso2022.ReadWork.Transition => not covered
  -- Punycode (RFC 3492). This crate has no Punycode decoder or encoder.
  Charsets.Punycode.IsBasic => not covered
  Charsets.Punycode.adapt => not covered
  Charsets.Punycode.decode => not covered
  Charsets.Punycode.encode => not covered
  Charsets.Punycode.Roundtrip.Agrees => not covered
  Charsets.Punycode.Roundtrip.Big => not covered
  -- IDNA2008 labels (RFC 5890 to 5893). This crate has no code for them.
  Charsets.Idna.IsLdhCodePoint => not covered
  Charsets.Idna.IsLdhLabel => not covered
  Charsets.Idna.IsLetterDigit => not covered
  Charsets.Idna.IsNrLdhLabel => not covered
  Charsets.Idna.IsRldhLabel => not covered
  Charsets.Idna.IsXnLabel => not covered
  Charsets.Idna.ace => not covered
  Charsets.Idna.Ucd.ALabel => not covered
  Charsets.Idna.Ucd.ALabelOf => not covered
  Charsets.Idna.Ucd.BidiDomainOk => not covered
  Charsets.Idna.Ucd.BidiRule => not covered
  Charsets.Idna.Ucd.ContextOk => not covered
  Charsets.Idna.Ucd.ContextRule => not covered
  Charsets.Idna.Ucd.EndsWith => not covered
  Charsets.Idna.Ucd.HasContextRule => not covered
  Charsets.Idna.Ucd.HyphenOk => not covered
  Charsets.Idna.Ucd.IgnorableBlocks => not covered
  Charsets.Idna.Ucd.IgnorableProperties => not covered
  Charsets.Idna.Ucd.IsBidiDomainName => not covered
  Charsets.Idna.Ucd.IsRtlLabel => not covered
  Charsets.Idna.Ucd.JoinControl => not covered
  Charsets.Idna.Ucd.LeadingCombiningMark => not covered
  Charsets.Idna.Ucd.LetterDigits => not covered
  Charsets.Idna.Ucd.OldHangulJamo => not covered
  Charsets.Idna.Ucd.ULabel => not covered
  Charsets.Idna.Ucd.Unassigned => not covered
  Charsets.Idna.Ucd.Unstable => not covered

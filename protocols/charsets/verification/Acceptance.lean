import RfcAcceptance
import Charsets

/-! # RFC acceptance: character repertoires, preparation, ISO 2022, Punycode and IDNA

The coverage of the rules of the charsets spec (`rfc/charsets`, `Charsets`) by
the code of `protocols/charsets` (`fictionet-proto-charsets`). The crate
compiles no code today: `src/lib.rs` declares no item, so its translation
`FictionetProtoCharsets` is empty and no theorem can state that it meets a
rule. Every rule is listed below as not covered, with what does or does not
implement it. See `core/verification/README.md`, "The RFC acceptance test". -/

#rfc_coverage (spec := Charsets.Table, Charsets.Repertoire, Charsets.Data.Ucs,
    Charsets.Data.Normalization, Charsets.Data.NormalizationTest, Charsets.Data.Stringprep,
    Charsets.Normalize, Charsets.NormalizeWork, Charsets.Hangul, Charsets.NormalizeTest,
    Charsets.Prep, Charsets.PrepFacts, Charsets.PrepAscii, Charsets.Iso2022,
    Charsets.Iso2022Work, Charsets.Iso2022ReadWork, Charsets.Iso2022Properties,
    Charsets.Punycode, Charsets.PunycodeRoundtrip, Charsets.Idna, Charsets.IdnaProperties)
  -- Repertoires of the ASN.1 string types (X.680 41; ISO/IEC 10646). This crate
  -- has no code for them. The code that checks string contents against these
  -- six is in protocols/asn1 (fictionet-proto-asn1), whose Acceptance.lean
  -- covers `Asn1Spec.StringContent`, which names them.
  Charsets.IsNumeric => not covered
  Charsets.IsPrintable => not covered
  Charsets.IsIa5 => not covered
  Charsets.IsVisible => not covered
  Charsets.IsUcs => not covered
  Charsets.IsBmp => not covered
  -- Range tables, scalar values, noncharacters and the repertoire of the 2000
  -- edition of ISO/IEC 10646-1. This crate has no code for them.
  Charsets.Ranges.Mem => not covered
  Charsets.IsScalar => not covered
  Charsets.IsNoncharacter => not covered
  Charsets.IsUcs2000 => not covered
  Charsets.IsBmp2000 => not covered
  Charsets.IsPrivateUse2000 => not covered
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

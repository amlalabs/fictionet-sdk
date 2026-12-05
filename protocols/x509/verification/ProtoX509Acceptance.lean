import RfcAcceptance
import X509Proofs.Lemmas.Codec
import X509Proofs.Lemmas.Tags
import X509Proofs.Lemmas.Pem
import X509Proofs.Top.Fields
import X509Proofs.Lemmas.Names
import X509Proofs.Top.PemParse
import X509.Facts.PathExamples

/-! # X.509: the RFC acceptance test

The top theorems of this package, each checked by `#rfc_acceptance`
against `rfc/x509` (`X509Spec`) and `rfc/asn1` (`Asn1Spec`), and the
coverage of the spec's codec rules. See `core/verification/README.md`,
"The RFC acceptance test". The witness values are the RFC 8032 test
certificate of `X509PathExamples`; the mutant check accepts every
identifier, and each refutation shows it accepting the private-class
identifier 0, which no SEQUENCE encoding starts with.
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 fictionet_proto_x509

namespace X509Acceptance

/-- The private-class, primitive identifier 0. -/
def private0 : asn1.Tag := ⟨.Private, false, 0#u32⟩

/-- Every SEQUENCE encoding starts with the universal constructed identifier
16, never with `private0`. -/
theorem sequence_not_private0 (cs : List Asn1Spec.Node) :
    (Asn1Spec.readIdentifier (X509Spec.seqDer cs).encode).map (fun r => (r.1, r.2.1)) ≠
      .ok (⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant private0.class).val.toNat,
        private0.number.val⟩, private0.constructed) := by
  simp only [X509Spec.seqDer, Asn1Spec.Node.encode, List.append_assoc,
    Asn1Spec.readIdentifier_build, Except.map, ne_eq, Except.ok.injEq, Prod.mk.injEq]
  simp [private0]

#rfc_acceptance X509Codec.certificate_tag_rfc
  (witness := ⟨X509Spec.Path.Examples.leaf.cert, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => sequence_not_private0 _
    ((claim X509Spec.Path.Examples.leaf.cert private0).mp rfl))
  (pin := 17975958537332933056)

#rfc_acceptance X509Codec.tbs_certificate_tag_rfc
  (witness := ⟨X509Spec.Path.Examples.leaf.cert.tbsCertificate, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => sequence_not_private0 _
    ((claim X509Spec.Path.Examples.leaf.cert.tbsCertificate private0).mp rfl))
  (pin := 7870723561977347269)

#rfc_acceptance X509Codec.algorithm_identifier_tag_rfc
  (witness := ⟨X509Spec.Path.Examples.leaf.cert.signatureAlgorithm, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => sequence_not_private0 _
    ((claim X509Spec.Path.Examples.leaf.cert.signatureAlgorithm private0).mp rfl))
  (pin := 9195892776568089538)

#rfc_acceptance X509Codec.name_tag_rfc
  (witness := ⟨X509Spec.Path.Examples.leaf.cert.tbsCertificate.issuer, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => sequence_not_private0 _
    ((claim X509Spec.Path.Examples.leaf.cert.tbsCertificate.issuer private0).mp rfl))
  (pin := 16813173131474287192)

#rfc_acceptance X509Codec.validity_tag_rfc
  (witness := ⟨X509Spec.Path.Examples.leaf.cert.tbsCertificate.validity, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => sequence_not_private0 _
    ((claim X509Spec.Path.Examples.leaf.cert.tbsCertificate.validity private0).mp rfl))
  (pin := 13836612573004808332)

#rfc_acceptance X509Codec.public_key_info_tag_rfc
  (witness := ⟨X509Spec.Path.Examples.leaf.cert.tbsCertificate.subjectPublicKeyInfo, private0,
    trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => sequence_not_private0 _
    ((claim X509Spec.Path.Examples.leaf.cert.tbsCertificate.subjectPublicKeyInfo private0).mp
      rfl))
  (pin := 2677851685765202175)

#rfc_acceptance X509Codec.extension_tag_rfc
  (witness := ⟨⟨X509Spec.oidCertificatePolicies, false, []⟩, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => sequence_not_private0 _
    ((claim ⟨X509Spec.oidCertificatePolicies, false, []⟩ private0).mp rfl))
  (pin := 9667386642043884187)

/-! ## Identifier checks of further kinds (`X509CodecTags`) -/

open X509CodecTags in
#rfc_acceptance X509CodecTags.time_tag_rfc
  (witness := ⟨private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => time_not_private0 ((claim private0).mp rfl))
  (pin := 8304766889559941759)

open X509CodecTags in
#rfc_acceptance X509CodecTags.general_name_tag_rfc
  (witness := ⟨private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => general_name_not_private0 ((claim private0).mp rfl))
  (pin := 17502886367413865833)

open X509CodecTags in
#rfc_acceptance X509CodecTags.rdn_tag_rfc
  (witness := ⟨[], private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => not_private0 _ (by decide) ((claim [] private0).mp rfl))
  (pin := 11145446409605584457)

/-- The attribute of the RFC 5280 Appendix C.1 CA name: commonName. -/
def commonName : X509Spec.ATV :=
  ⟨X509Spec.oidAtCommonName, X509Spec.Str.der ⟨.printable, "Example CA".toUTF8.toList⟩⟩

open X509CodecTags in
#rfc_acceptance X509CodecTags.attribute_tag_rfc
  (witness := ⟨commonName, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => not_private0 _ (by decide) ((claim commonName private0).mp rfl))
  (pin := 15373265082163299397)

open X509CodecTags in
#rfc_acceptance X509CodecTags.oid_tag_rfc
  (witness := ⟨X509Spec.oidAtCommonName, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => not_private0 _ (by decide)
    ((claim X509Spec.oidAtCommonName private0).mp rfl))
  (pin := 3223701264882872973)

open X509CodecTags in
#rfc_acceptance X509CodecTags.integer_tag_rfc
  (witness := ⟨17, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => not_private0 _ (by decide) ((claim 17 private0).mp rfl))
  (pin := 121362361185710290)

open X509CodecTags in
#rfc_acceptance X509CodecTags.boolean_tag_rfc
  (witness := ⟨true, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => not_private0 _ (by decide) ((claim true private0).mp rfl))
  (pin := 8037299077196604024)

open X509CodecTags in
#rfc_acceptance X509CodecTags.octets_tag_rfc
  (witness := ⟨[], private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => not_private0 _ (by decide) ((claim [] private0).mp rfl))
  (pin := 16566169459934766406)

open X509CodecTags in
#rfc_acceptance X509CodecTags.bits_tag_rfc
  (witness := ⟨[], private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => not_private0 _ (by decide) ((claim [] private0).mp rfl))
  (pin := 3625862163432290809)

open X509CodecTags in
#rfc_acceptance X509CodecTags.ext_value_tag_rfc
  (witness := ⟨private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => not_private0 _ (by decide)
    (((claim private0).1 none none none).mp rfl))
  (pin := 18074223063647757619)

open X509CodecTags in
#rfc_acceptance X509CodecTags.distribution_point_tag_rfc
  (witness := ⟨⟨none, none, none⟩, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => not_private0 _ (by decide)
    ((claim ⟨none, none, none⟩ private0).mp rfl))
  (pin := 766988155596102559)

/-- An access description: the CA issuers method at a URI. -/
def caIssuers : X509Spec.AccessDescription :=
  ⟨⟨[1, 3, 6, 1, 5, 5, 7, 48, 2]⟩, .uniformResourceIdentifier "http://example.com".toUTF8.toList⟩

open X509CodecTags in
#rfc_acceptance X509CodecTags.access_description_tag_rfc
  (witness := ⟨caIssuers, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => not_private0 _ (by decide) ((claim caIssuers private0).mp rfl))
  (pin := 6236183628286246957)

/-- A CRL entry: serial 17 revoked at the test certificate's notBefore. -/
def revoked : X509Spec.Crl.RevokedCertificate :=
  ⟨17, X509Spec.Path.Examples.leaf.cert.tbsCertificate.validity.notBefore, none⟩

/-- A CRL body by the test certificate's issuer with that entry. -/
def tbsCertList : X509Spec.Crl.TBSCertList :=
  ⟨some 1, X509Spec.Path.Examples.leaf.cert.signatureAlgorithm,
    X509Spec.Path.Examples.leaf.cert.tbsCertificate.issuer,
    X509Spec.Path.Examples.leaf.cert.tbsCertificate.validity.notBefore, none, some [revoked],
    none⟩

/-- A CRL with that body. -/
def certificateList : X509Spec.Crl.CertificateList :=
  ⟨tbsCertList, X509Spec.Path.Examples.leaf.cert.signatureAlgorithm, []⟩

open X509CodecTags in
#rfc_acceptance X509CodecTags.crl_tag_rfc
  (witness := ⟨certificateList, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => not_private0 _ (by decide) ((claim certificateList private0).mp rfl))
  (pin := 3476641978706202981)

open X509CodecTags in
#rfc_acceptance X509CodecTags.tbs_cert_list_tag_rfc
  (witness := ⟨tbsCertList, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => not_private0 _ (by decide) ((claim tbsCertList private0).mp rfl))
  (pin := 3619613218355027009)

open X509CodecTags in
#rfc_acceptance X509CodecTags.revoked_certificate_tag_rfc
  (witness := ⟨revoked, private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => not_private0 _ (by decide) ((claim revoked private0).mp rfl))
  (pin := 13190624108857797932)

open X509CodecTags in
#rfc_acceptance X509CodecTags.crl_ext_value_tag_rfc
  (witness := ⟨private0, trivial⟩)
  (mutant x509.accepts := fun _ _ _ => ok true)
  (refutes := fun claim => not_private0 _ (by decide) (((claim private0).1 1).mp rfl))
  (pin := 7139237613189981629)

/-! ## The PEM label check (`X509CodecPem`) -/

#rfc_acceptance X509CodecPem.pem_label_rfc
  (witness := ⟨X509CodecPem.dash, trivial⟩)
  (mutant x509.valid_label := fun _ => ok true)
  (refutes := fun claim => X509CodecPem.dash_not_label ((claim X509CodecPem.dash).mp rfl))
  (pin := 16427927363822705878)

/-! ## Field selection in tagged SEQUENCEs (`X509CodecFields`) -/

open X509CodecFields in
#rfc_acceptance X509CodecFields.distribution_point_fields_rfc
  (witness := ⟨startFrame .DistributionPoint, context0, rfl, rfl, trivial⟩)
  (mutant x509.Frame.select_ordered_context := fun _ _ => ok (.Err .Shape))
  (refutes := fun claim => by
    obtain ⟨r, hr⟩ := (claim (startFrame .DistributionPoint) context0 rfl rfl).mpr
      dp_accepts_context0
    simp at hr)
  (pin := 11068349181367278709)

open X509CodecFields in
#rfc_acceptance X509CodecFields.authority_key_identifier_fields_rfc
  (witness := ⟨startFrame .AuthorityKeyIdentifier, context0prim, rfl, rfl, trivial⟩)
  (mutant x509.Frame.select_ordered_context := fun _ _ => ok (.Err .Shape))
  (refutes := fun claim => by
    obtain ⟨r, hr⟩ := (claim (startFrame .AuthorityKeyIdentifier) context0prim rfl rfl).mpr
      aki_accepts_context0
    simp at hr)
  (pin := 15550140965539385587)

/-! ## Per-byte checks of names and PEM text (`X509CodecNames`) -/

#rfc_acceptance X509CodecNames.ia5_rfc
  (witness := ⟨[], trivial⟩)
  (mutant x509.ia5_byte := fun _ _ => ok true)
  (refutes := fun claim => X509CodecNames.ia5_mutant_refuted claim)
  (pin := 5250424761512942073)

#rfc_acceptance X509CodecNames.uri_scheme_rfc
  (witness := ⟨[], trivial⟩)
  (mutant x509.uri_state := fun _ _ => ok 3#u8)
  (refutes := fun claim => X509CodecNames.uri_mutant_refuted claim)
  (pin := 16716229170388459269)

#rfc_acceptance X509CodecNames.pem_blank_rfc
  (witness := ⟨32#u8, trivial⟩)
  (mutant x509.pem_blank := fun _ => ok true)
  (refutes := fun claim => X509CodecNames.blank_mutant_refuted claim)
  (pin := 14711652962940975878)

#rfc_acceptance X509CodecNames.is_letter_rfc
  (witness := ⟨65#u8, trivial⟩)
  (mutant x509.is_letter := fun _ => ok true)
  (refutes := fun claim => X509CodecNames.letter_mutant_refuted claim)
  (pin := 6030638715242353357)

#rfc_acceptance X509CodecNames.is_digit_rfc
  (witness := ⟨48#u8, trivial⟩)
  (mutant x509.is_digit := fun _ => ok true)
  (refutes := fun claim => X509CodecNames.digit_mutant_refuted claim)
  (pin := 1321511147983541267)

/-! ## The PEM parser's label and base64 checks (`X509CodecPemParse`) -/

#rfc_acceptance X509CodecPemParse.base64_digit_rfc
  (witness := ⟨X509CodecPemParse.begun, 65#u8, rfl, by decide, trivial⟩)
  (mutant x509.PemBlocks.base64_digit := fun s _ => ok (.Ok 0#u8, s))
  (refutes := fun claim => X509CodecPemParse.base64_mutant_refuted claim
    X509CodecPemParse.begun rfl)
  (pin := 1416232015211361435)

#rfc_acceptance X509CodecPemParse.pem_label_both_rfc
  (witness := ⟨X509CodecPem.dash, X509CodecPemParse.dash_fits, X509CodecPemParse.begun,
    Or.inr ⟨X509CodecPemParse.begun_state, rfl⟩, rfl, rfl, rfl, rfl, 0#usize, trivial⟩)
  (mutant x509.PemBlocks.impl.boundary := fun s _ _ => ok (.Ok true, s))
  (refutes := fun claim => X509CodecPemParse.label_mutant_refuted claim)
  (pin := 11479172107850147420)

#rfc_coverage (spec := X509.Spec.ProtoSpec, X509.Spec.PemPart, X509.Spec.Crl)
  X509Spec.isIA5 => X509CodecNames.ia5_rfc
  X509Spec.Scheme => X509CodecNames.uri_scheme_rfc
  X509Spec.isAlpha => X509CodecNames.is_letter_rfc
  X509Spec.isDigit => X509CodecNames.is_digit_rfc
  X509Spec.Pem.Label => X509CodecPemParse.pem_label_both_rfc
  X509Spec.Pem.LabelChar => X509CodecPemParse.pem_label_both_rfc
  X509Spec.Pem.Base64Char => X509CodecPemParse.base64_digit_rfc
  -- Whole encodings: only the identifier that starts them is proved
  -- (X509Codec, X509CodecTags, X509CodecFields), not their lengths,
  -- contents or fields, and the streaming parser `Get` that decodes them is
  -- not proved.
  X509Spec.Certificate.der => not covered
  X509Spec.TBSCertificate.der => not covered
  X509Spec.AlgorithmIdentifier.der => not covered
  X509Spec.DName.der => not covered
  X509Spec.Validity.der => not covered
  X509Spec.SubjectPublicKeyInfo.der => not covered
  X509Spec.Extension.der => not covered
  X509Spec.Time.der => not covered
  X509Spec.GeneralName.der => not covered
  X509Spec.rdnDer => not covered
  X509Spec.ATV.der => not covered
  X509Spec.oidDer => not covered
  X509Spec.intDer => not covered
  X509Spec.boolDer => not covered
  X509Spec.octetsDer => not covered
  X509Spec.bitsDer => not covered
  X509Spec.DistributionPoint.der => not covered
  X509Spec.AccessDescription.der => not covered
  X509Spec.Crl.CertificateList.der => not covered
  X509Spec.Crl.TBSCertList.der => not covered
  X509Spec.Crl.RevokedCertificate.der => not covered
  -- W: `pem_blank_rfc` proves the whitespace the parser skips within a
  -- line, which is W without CR and LF; how it reads CR and LF is in the
  -- unproved line handling.
  X509Spec.Pem.W => not covered
  X509Spec.ExtValue.der => not covered
  X509Spec.Crl.CrlExtValue.der => not covered
  X509Spec.Crl.EntryExtValue.der => not covered
  X509Spec.Denotes => not covered
  X509Spec.ParserSpec => not covered
  X509Spec.EncoderSpec => not covered
  X509Spec.Certificate.Syntax => not covered
  X509Spec.ExtDecodes => not covered
  -- Every other rule of `X509.Spec.ProtoSpec`, `X509.Spec.PemPart` and `X509.Spec.Crl`.
  X509Spec.AddressLiteral => not covered
  X509Spec.Atom => not covered
  X509Spec.AttributeDescription => not covered
  X509Spec.AttributeSelector => not covered
  X509Spec.AttributeValueOk => not covered
  X509Spec.AtvMatch => not covered
  X509Spec.Authority => not covered
  X509Spec.BuiltInStandardAttributesOk => not covered
  X509Spec.CertificateRetrievalSpec => not covered
  X509Spec.CiEq => not covered
  X509Spec.Conforming => not covered
  X509Spec.ConsistentWithBoth => not covered
  X509Spec.ContentsMatch => not covered
  X509Spec.CountryChoice => not covered
  X509Spec.CoversAllReasons => not covered
  X509Spec.DecOctet => not covered
  X509Spec.DirectoryStringSyntax => not covered
  X509Spec.DistinguishedNameString => not covered
  X509Spec.DnAttributeTypeAndValue => not covered
  X509Spec.DnHexstring => not covered
  X509Spec.DnMatch => not covered
  X509Spec.DnPair => not covered
  X509Spec.DnRdn => not covered
  X509Spec.DnString => not covered
  X509Spec.DnWithin => not covered
  X509Spec.DnsLabel => not covered
  X509Spec.DnsPreferred => not covered
  X509Spec.DnsSubdomain => not covered
  X509Spec.DnsWildcard => not covered
  X509Spec.DnsWithin => not covered
  X509Spec.DomainDefinedAttributeOk => not covered
  X509Spec.DomainDefinedAttributesOk => not covered
  X509Spec.DotString => not covered
  X509Spec.ExplicitPolicyRequired => not covered
  X509Spec.ExtendedNetworkAddressOk => not covered
  X509Spec.ExtensionAttributeOk => not covered
  X509Spec.ExtensionAttributeValueOk => not covered
  X509Spec.ExtensionAttributesOk => not covered
  X509Spec.FilterAny => not covered
  X509Spec.FilterDnAttrs => not covered
  X509Spec.FilterItem => not covered
  X509Spec.FilterMatchingRule => not covered
  X509Spec.GeneralNamesSyntax => not covered
  X509Spec.GeneralSubtreesSyntax => not covered
  X509Spec.H16 => not covered
  X509Spec.HexGroups => not covered
  X509Spec.HierPart => not covered
  X509Spec.HistoryContentsMatch => not covered
  X509Spec.HostWithin => not covered
  X509Spec.HttpOrFtpUri => not covered
  X509Spec.IPLiteral => not covered
  X509Spec.IPv4AddressLiteral => not covered
  X509Spec.IPv4address => not covered
  X509Spec.IPv6Addr2821 => not covered
  X509Spec.IPv6address => not covered
  X509Spec.IPvFuture => not covered
  X509Spec.InhibitAnyPolicyAllows => not covered
  X509Spec.IntIn => not covered
  X509Spec.IpWithin => not covered
  X509Spec.IsDirectoryStringValue => not covered
  X509Spec.Justified => not covered
  X509Spec.KeyUsageAllows => not covered
  X509Spec.KeyUseAllowed => not covered
  X509Spec.Keystring => not covered
  X509Spec.Labels => not covered
  X509Spec.LdapAfterAttributes => not covered
  X509Spec.LdapAttributesField => not covered
  X509Spec.LdapExtension => not covered
  X509Spec.LdapExtensions => not covered
  X509Spec.LdapField => not covered
  X509Spec.LdapFilter => not covered
  X509Spec.LdapNumber => not covered
  X509Spec.LdapOid => not covered
  X509Spec.LdapUrl => not covered
  X509Spec.LdhStr => not covered
  X509Spec.LocalPart => not covered
  X509Spec.MailDomain => not covered
  X509Spec.MailDomainPart => not covered
  X509Spec.MailWithin9598 => not covered
  X509Spec.Mailbox => not covered
  X509Spec.MayVerifyCertSignatures => not covered
  X509Spec.MayVerifyCrlSignatures => not covered
  X509Spec.MustNotBeUsed => not covered
  X509Spec.NameConstraintsAllow => not covered
  X509Spec.NameConstraintsMustReject => not covered
  X509Spec.NumOrPrint => not covered
  X509Spec.NumericOid => not covered
  X509Spec.ORAddressSyntax => not covered
  X509Spec.OidWithinSupport => not covered
  X509Spec.PDSParameterOk => not covered
  X509Spec.PathAbempty => not covered
  X509Spec.PathAbsolute => not covered
  X509Spec.PathLenAllows => not covered
  X509Spec.PathRootless => not covered
  X509Spec.PersonalNameComps => not covered
  X509Spec.PolicyMappingAllowed => not covered
  X509Spec.PrefixMask => not covered
  X509Spec.PresentationAddressComps => not covered
  X509Spec.PurposeMayBeRefused => not covered
  X509Spec.PurposeMustBeRefused => not covered
  X509Spec.QueryOrFragment => not covered
  X509Spec.QuotedString => not covered
  X509Spec.RdnMatch => not covered
  X509Spec.RegName => not covered
  X509Spec.Rfc822Within => not covered
  X509Spec.Segment => not covered
  X509Spec.SegmentNz => not covered
  X509Spec.SeqComps => not covered
  X509Spec.SizeOf => not covered
  X509Spec.Snum => not covered
  X509Spec.StrAt => not covered
  X509Spec.SubDomain => not covered
  X509Spec.SubtreeWithin => not covered
  X509Spec.SubtreesMustReject => not covered
  X509Spec.UStr => not covered
  X509Spec.UnformattedPostalAddressOk => not covered
  X509Spec.Uri3986 => not covered
  X509Spec.Uri5280 => not covered
  X509Spec.UriFqdnHost => not covered
  X509Spec.UriHost => not covered
  X509Spec.UriWith => not covered
  X509Spec.UsesLdapScheme => not covered
  X509Spec.UtcOk => not covered
  X509Spec.V6Tail => not covered
  X509Spec.Within => not covered
  X509Spec.isAtext => not covered
  X509Spec.isDirectoryString => not covered
  X509Spec.isDisplayText => not covered
  X509Spec.isDtext => not covered
  X509Spec.isHexDig => not covered
  X509Spec.isKeychar => not covered
  X509Spec.isLdh => not covered
  X509Spec.isLetDig => not covered
  X509Spec.isLower => not covered
  X509Spec.isLutf1 => not covered
  X509Spec.isPcharPlain => not covered
  X509Spec.isQtext => not covered
  X509Spec.isReserved => not covered
  X509Spec.isSubDelim => not covered
  X509Spec.isSutf1 => not covered
  X509Spec.isTutf1 => not covered
  X509Spec.isUnreserved => not covered
  X509Spec.isUpper => not covered
  X509Spec.isUtf1Subset => not covered
  X509Spec.AccessDescription.Syntax => not covered
  X509Spec.CrlSource.reasons => not covered
  X509Spec.DName.Syntax => not covered
  X509Spec.DateTime.Le => not covered
  X509Spec.DateTime.Valid => not covered
  X509Spec.DistributionPoint.Syntax => not covered
  X509Spec.ExtValue.Syntax => not covered
  X509Spec.GeneralName.Empty => not covered
  X509Spec.GeneralName.Syntax => not covered
  X509Spec.GeneralName.isRfc822 => not covered
  X509Spec.GeneralName.isUri => not covered
  X509Spec.GeneralSubtree.Unbounded => not covered
  X509Spec.IssuanceContext.CertSigner => not covered
  X509Spec.IssuanceContext.CrlSigner => not covered
  X509Spec.IssuanceContext.LegacyAttribute => not covered
  X509Spec.IssuanceContext.SelfSigned => not covered
  X509Spec.IssuanceContext.SubjectLegacyAttribute => not covered
  X509Spec.IssuanceContext.boundIdentities => not covered
  X509Spec.IssuanceContext.certificates => not covered
  X509Spec.IssuanceContext.crlIssuedByCertIssuer => not covered
  X509Spec.IssuanceContext.crlIssuerIsDirectoryEntry => not covered
  X509Spec.IssuanceContext.crls => not covered
  X509Spec.IssuanceContext.directoryCrls => not covered
  X509Spec.IssuanceContext.ldapCertLocation => not covered
  X509Spec.IssuanceContext.ldapCrlLocation => not covered
  X509Spec.IssuanceContext.legacyEncoding => not covered
  X509Spec.IssuanceContext.purposeAllocations => not covered
  X509Spec.IssuanceContext.supportsExtension => not covered
  X509Spec.IssuanceContext.validPaths => not covered
  X509Spec.IssuanceContext.verifiedNames => not covered
  X509Spec.IssuedCrl.covers => not covered
  X509Spec.IssuedCrl.reasons => not covered
  X509Spec.NameMatching.Transcodes => not covered
  X509Spec.NameMatching.boundedWithin => not covered
  X509Spec.NameMatching.otherMatch => not covered
  X509Spec.NameMatching.otherWithin => not covered
  X509Spec.NameMatching.stringMatch => not covered
  X509Spec.NameMatching.valueMatch => not covered
  X509Spec.Parsed.ATVs => not covered
  X509Spec.Parsed.AltName => not covered
  X509Spec.Parsed.ConstrainedName => not covered
  X509Spec.Parsed.CriticalOid => not covered
  X509Spec.Parsed.DistPoints => not covered
  X509Spec.Parsed.DistributionPointMeans => not covered
  X509Spec.Parsed.DistributionPointNames => not covered
  X509Spec.Parsed.Has => not covered
  X509Spec.Parsed.HasConstrainedForm => not covered
  X509Spec.Parsed.HasOid => not covered
  X509Spec.Parsed.HasV => not covered
  X509Spec.Parsed.InValidityPeriod => not covered
  X509Spec.Parsed.Must => not covered
  X509Spec.Parsed.NameAt => not covered
  X509Spec.Parsed.NoWellDefinedExpiration => not covered
  X509Spec.Parsed.Policy => not covered
  X509Spec.Parsed.SelfIssued => not covered
  X509Spec.Parsed.SubjectAltName => not covered
  X509Spec.Parsed.SubjectDirectoryName => not covered
  X509Spec.Parsed.SubjectEmail => not covered
  X509Spec.Parsed.Subtree => not covered
  X509Spec.Parsed.Uses => not covered
  X509Spec.Parsed.Valid => not covered
  X509Spec.Parsed.Violates => not covered
  X509Spec.Parsed.ViolatesCaOnly => not covered
  X509Spec.Parsed.ViolatesIssuance => not covered
  X509Spec.Parsed.extKeyUsagePresent => not covered
  X509Spec.Parsed.isCA => not covered
  X509Spec.Parsed.keyUsageBit => not covered
  X509Spec.Parsed.keyUsagePresent => not covered
  X509Spec.PolicyQualifier.Syntax => not covered
  X509Spec.PurposeConsistency.consistentWithKeyUsage => not covered
  X509Spec.RDN.Syntax => not covered
  X509Spec.Recognition.InSubtree => not covered
  X509Spec.Recognition.ProcessesName => not covered
  X509Spec.Recognition.ProcessesSubtree => not covered
  X509Spec.Recognition.SmtpUtf8Aware => not covered
  X509Spec.RetrievedResource.CertificateFormat => not covered
  X509Spec.RetrievedResource.ContainsCrl => not covered
  X509Spec.Str.SizeIn => not covered
  X509Spec.Time.Syntax => not covered
  X509Spec.Pem.Base64Decodes => not covered
  X509Spec.Pem.Base64Finl => not covered
  X509Spec.Pem.Base64Line => not covered
  X509Spec.Pem.Base64Text => not covered
  X509Spec.Pem.Eol => not covered
  X509Spec.Pem.EolWsp => not covered
  X509Spec.Pem.GeneratorEmits => not covered
  X509Spec.Pem.GeneratorOk => not covered
  X509Spec.Pem.GeneratorRecommended => not covered
  X509Spec.Pem.LaxBase64Text => not covered
  X509Spec.Pem.LaxText => not covered
  X509Spec.Pem.ParserLabelRecommended => not covered
  X509Spec.Pem.Parses => not covered
  X509Spec.Pem.ParsesWithin => not covered
  X509Spec.Pem.StandardText => not covered
  X509Spec.Pem.StrictBase64Text => not covered
  X509Spec.Pem.StrictText => not covered
  X509Spec.Pem.ToleratesNonBase64 => not covered
  X509Spec.Pem.Wsp => not covered
  X509Spec.Pem.historicalLabel => not covered
  X509Spec.Pem.PemType.CarriesDer => not covered
  X509Spec.Crl.BreaksAltNameEncoding => not covered
  X509Spec.Crl.Combinable => not covered
  X509Spec.Crl.CrlConforming => not covered
  X509Spec.Crl.CrlContentsMatch => not covered
  X509Spec.Crl.CrlDenotes => not covered
  X509Spec.Crl.CrlEncoderSpec => not covered
  X509Spec.Crl.CrlExtDecodes => not covered
  X509Spec.Crl.CrlJustified => not covered
  X509Spec.Crl.CrlParserSpec => not covered
  X509Spec.Crl.DirectoryLookupSpec => not covered
  X509Spec.Crl.Earlier => not covered
  X509Spec.Crl.EntriesMatch => not covered
  X509Spec.Crl.EntryContentsMatch => not covered
  X509Spec.Crl.EntryExtDecodes => not covered
  X509Spec.Crl.HttpUri => not covered
  X509Spec.Crl.UnexpiredAt => not covered
  X509Spec.Crl.CertificateList.Syntax => not covered
  X509Spec.Crl.CrlExtValue.Syntax => not covered
  X509Spec.Crl.CrlIssuanceContext.BaseOf => not covered
  X509Spec.Crl.CrlIssuanceContext.CombinedRevoked => not covered
  X509Spec.Crl.CrlIssuanceContext.Departs => not covered
  X509Spec.Crl.CrlIssuanceContext.ListedSince => not covered
  X509Spec.Crl.CrlIssuanceContext.Lists => not covered
  X509Spec.Crl.CrlIssuanceContext.ListsRevoked => not covered
  X509Spec.Crl.CrlIssuanceContext.SameScope => not covered
  X509Spec.Crl.CrlIssuanceContext.Violates => not covered
  X509Spec.Crl.CrlIssuanceContext.certificates => not covered
  X509Spec.Crl.CrlIssuanceContext.crls => not covered
  X509Spec.Crl.CrlIssuanceContext.deltaAt => not covered
  X509Spec.Crl.CrlIssuanceContext.generatedAsDelta => not covered
  X509Spec.Crl.CrlIssuanceContext.issuerIdentities => not covered
  X509Spec.Crl.CrlIssuanceContext.ldapCertLocation => not covered
  X509Spec.Crl.CrlIssuanceContext.reasonAvailable => not covered
  X509Spec.Crl.CrlIssuanceContext.scope => not covered
  X509Spec.Crl.CrlRecognition.ProcessesName => not covered
  X509Spec.Crl.CrlRecognition.Recommended => not covered
  X509Spec.Crl.EntryExtValue.Syntax => not covered
  X509Spec.Crl.IssuedCrlRecord.Covers => not covered
  X509Spec.Crl.IssuingDistributionPoint.Asserts => not covered
  X509Spec.Crl.IssuingDistributionPoint.Syntax => not covered
  X509Spec.Crl.ParsedCrl.CriticalOid => not covered
  X509Spec.Crl.ParsedCrl.CurrentDelta => not covered
  X509Spec.Crl.ParsedCrl.Has => not covered
  X509Spec.Crl.ParsedCrl.HasFreshest => not covered
  X509Spec.Crl.ParsedCrl.HasOid => not covered
  X509Spec.Crl.ParsedCrl.HasV => not covered
  X509Spec.Crl.ParsedCrl.IsDelta => not covered
  X509Spec.Crl.ParsedCrl.NameAt => not covered
  X509Spec.Crl.ParsedCrl.Unusable => not covered
  X509Spec.Crl.ParsedCrl.Usable => not covered
  X509Spec.Crl.ParsedCrl.Uses => not covered
  X509Spec.Crl.ParsedCrl.Valid => not covered
  X509Spec.Crl.ParsedCrl.Violates => not covered
  X509Spec.Crl.ParsedCrl.ViolatesIssuerOnly => not covered

end X509Acceptance

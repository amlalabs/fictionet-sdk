import Charsets.PrepFacts
import Charsets.Iso2022
import Charsets.Repertoire
import Asn1Ber
import Asn1Properties.PrimUnique

/-
X.509 certificate specification, written from RFC 5280 sections 4.1 and 4.2.

## MUST table

Names are in `X509Spec` unless qualified. `Parsed.Violates` states the
certificate-local issuer rules, `Parsed.ViolatesIssuance` the rules needing
issuer facts, and `Parsed.Must` the mandatory receiver rejections. Their
respective constructors identify individual rules. `Conforming` and
`EncoderSpec` require every issuer rule; `ParserSpec` preserves the RFC's
distinction between issuer duties and mandatory receiver rejections.
Section 6.1 path validation lives in `X509PathSpec`, the CRL profile of
section 5 in `X509CrlSpec`, and CRL validation (section 6.3) in
`X509CrlValidation`. The conversions of section 7 (as updated by RFC 9549)
that act on names before they are stored live in `X509Internationalized`.
The SHOULD, SHOULD NOT and RECOMMENDED rules of section 4 are
`X509Recommended`; the MAY rules are the forms this file permits
(`Choice`, and every certificate no rule forbids).

| RFC 5280 section | Mandatory rule | Definition |
| --- | --- | --- |
| 4.1, Appendix A | A certificate is the complete DER Certificate sequence, with the declared explicit tags, optional fields and defaults. | `Certificate.Syntax`, `Certificate.der`, `Denotes`, `Node.IsDer held` |
| 4.1.1.2, 4.1.2.3 | Inner and outer signature algorithm identifiers agree. | `Parsed.Violates`, `CertRule.signatureAlgorithmMismatch` |
| 4.1.1.2, 4.1.1.3, 4.1.2.7; RFC 3279, 4055, 5480, 5758, 8410 | Signature algorithm identifiers and their parameters, public key encodings, and verification of the signature over the DER tbsCertificate by the algorithm's reference (in `X509Algorithms`, required by `X509Spec.Path.signatureValid`). | `Algorithms.SignatureAlgorithm.Of`, `Algorithms.PublicKey.Of`, `Algorithms.KeyFits`, `Algorithms.ReferenceAccepts`, `Algorithms.SignatureVerifies` |
| RFC 7468 | The textual (PEM) encoding of certificates, CRLs and keys (in `X509Pem`). | `Pem.StandardText`, `Pem.LaxText`, `Pem.StrictText`, `Pem.Parses`, `Pem.GeneratorOk`, `Pem.PemType.label` |
| 4.1.2.1 | Extensions require v3; unique identifiers require v2 or v3; receivers recognize v3. | `Parsed.Violates`, `CertRule.extensionsNotV3`, `CertRule.uniqueIdentifierOutsideV2V3`, `Parsed.Uses`, `ParserSpec` |
| 4.1.2.2 | Serial number is positive, at most twenty octets for an issuer, and supported through twenty octets by a user. | `Parsed.Violates`, `CertRule.serialNotPositive`, `CertRule.serialTooLong`, `intContent`, `ParserSpec` |
| 4.1.2.2 | A CA never reuses a serial number for distinct certificates. | `Parsed.ViolatesIssuance`, `IssuanceRule.serialNumberReused` |
| 4.1.2.4 | Issuer is a nonempty distinguished name with the declared attribute syntaxes. | `Parsed.Violates`, `CertRule.issuerEmpty`, `AttributeValueOk`, `DName.Syntax` |
| 4.1.2.4, 4.2.1.6 | Issuer and directoryName DirectoryStrings use PrintableString or UTF8String except for the legacy exceptions of 4.1.2.4. | `Parsed.ViolatesIssuance`, `IssuanceRule.directoryStringEncoding`, `IssuanceContext.LegacyAttribute` |
| 4.1.2.6 (a), (b) | A CA's or CRL issuer's subject is encoded as in the issuer field of what it issues. | `Parsed.ViolatesIssuance`, `IssuanceRule.subjectIssuerNameMismatch` |
| 4.1.2.4, 4.1.2.6 | Receive the mandatory country, organization, organizational unit, DN qualifier, state, common name, serial number and domainComponent attributes; other types and the TeletexString, BMPString and UniversalString encodings are SHOULD or RECOMMENDED. | `mustReceiveAttributeTypes`, `AttributeValueOk`, `directoryStringBound`, `ParserSpec`, `Choice.unlistedAttributeType`, `Choice.legacyDirectoryString` |
| 4.1.2.4, 4.1.2.6, 7.1 | Process subject and issuer DNs for name chaining with the required matching rules. | `DnMatch`, `RdnMatch`, `AtvMatch`, `NameMatching.valueMatch`, `Parsed.SelfIssued` |
| 4.1.2.5 | Issuers use UTCTime through 2049, GeneralizedTime thereafter; users process either form. | `Parsed.ViolatesCaOnly`, `CaOnlyRule.validityNotUtcBefore2050`, `Time.Syntax`, `ParserSpec` |
| 4.1.2.5 | No valid path remains once early certificate status maintenance has ended. | `Parsed.ViolatesIssuance`, `IssuanceRule.statusMaintenanceEndedWithValidPath` |
| 4.1.2.5.1 | UTCTime uses UTC Z and seconds (00 to 59, X.680 47.3); years 50..99 mean 1950..1999 and 00..49 mean 2000..2049. | `UtcOk`, `utcContent`, `DateTime`, `Time.Syntax` |
| 4.1.2.5.2 | GeneralizedTime uses UTC Z and seconds, without fractions. | `DateTime.Valid`, `genContent`, `Parsed.Violates`, `CertRule.fractionalSeconds` |
| 4.1.2.6 | CA and CRL-signing subjects are nonempty; an empty subject requires critical SAN. | `Parsed.Violates`, `CertRule.caSubjectEmpty`, `CertRule.crlIssuerSubjectEmpty`, `CertRule.emptySubjectWithoutCriticalSan` |
| 4.1.2.6 | A subject DN identifies one subject per issuer, and a CA's subject encoding is reused identically in its issued certificates and CRLs. | `Parsed.ViolatesIssuance`, `IssuanceRule.subjectNameReused`, `IssuanceRule.subjectIssuerNameMismatch` |
| 4.1.2.6 | New certificates with email addresses use rfc822Name SAN. | `Parsed.ViolatesIssuance`, `IssuanceRule.emailAddressNotInAltName` |
| 4.1.2.8 | Conforming issuers do not generate unique identifiers. | `Parsed.Violates`, `CertRule.uniqueIdentifierPresent` |
| 4.2 | Reject unrecognized critical extensions and critical information that cannot be processed. | `Parsed.Must`, `MandatoryReject`, `ParserSpec` |
| 4.2 | Process recognized noncritical extensions; extnValue contains one DER value of its assigned type. | `ContentsMatch`, `ExtDecodes`, `Parsed.Valid`, `Parsed.ViolatesIssuance`, `IssuanceRule.extensionValueNotDer` |
| 4.2 | Do not repeat an extension OID. | `Parsed.Violates`, `CertRule.duplicateExtension` |
| 4.2 | CAs support identifiers, basic constraints, key usage and policies, and SAN when issuing empty subjects. | `Parsed.ViolatesIssuance`, `IssuanceRule.caExtensionSupport` |
| 4.2 | Applications recognize key usage, policies, SAN, basic constraints, name constraints, policy constraints, EKU and inhibitAnyPolicy. | `mustRecognizeOids`, `Recognition.required` |
| 4.2.1.1 | Include authority keyIdentifier except for self-signed certificates; mark AKI noncritical. | `Parsed.ViolatesIssuance`, `IssuanceRule.authorityKeyIdentifierMissing`, `Parsed.Violates`, `CertRule.authorityKeyIdentifierCritical` |
| 4.2.1.1, Appendix A.2 | authorityCertIssuer and authorityCertSerialNumber occur together. | `Parsed.Violates`, `CertRule.authorityCertIssuerSerialUnpaired` |
| 4.2.1.2 | Include SKI in CA certificates; use its value as AKI in certificates signed with that key; mark SKI noncritical. | `Parsed.Violates`, `CertRule.caWithoutSubjectKeyIdentifier`, `CertRule.subjectKeyIdentifierCritical`, `Parsed.ViolatesIssuance`, `IssuanceRule.subjectKeyIdentifierMismatch` |
| 4.2.1.3 | Include key usage for certificate/CRL signers, with keyCertSign/cRLSign; do not verify those signatures without the corresponding bit. | `Parsed.ViolatesIssuance`, `IssuanceRule.signerWithoutKeyUsage`, `IssuanceRule.signerKeyUsageBit`, `MayVerifyCertSignatures`, `MayVerifyCrlSignatures`, `KeyUsageAllows` |
| 4.2.1.3 | keyCertSign implies cA; at least one key usage bit is set. | `Parsed.Violates`, `CertRule.keyCertSignWithoutCA`, `CertRule.keyUsageEmpty` |
| 4.2.1.4 | Do not repeat a policy OID. | `Parsed.Violates`, `CertRule.duplicatePolicy` |
| 4.2.1.4 | Interpret critical policy qualifiers or reject, except the CPS Pointer, for which no action is mandated; anyPolicy has only the defined qualifier types. | `Parsed.Must`, `MandatoryReject.uninterpretableCriticalPolicyQualifier`, `Recognition.interpretsUserNotice`, `Recognition.interpretsOtherQualifier`, `Parsed.Violates`, `CertRule.anyPolicyOtherQualifier` |
| 4.2.1.4 as replaced by RFC 6818 3 | Do not issue explicitText as IA5String. | `Parsed.Violates`, `CertRule.explicitTextEncoding` |
| 4.2.1.5 | Do not map policies to or from anyPolicy. | `Parsed.Violates`, `CertRule.policyMappingAnyPolicy` |
| 4.2.1.6 | Mail address, DNS name, IP address and URI identities the CA binds are in subjectAltName in their own forms. | `IssuanceContext.boundIdentities`, `Parsed.ViolatesIssuance`, `IssuanceRule.identityNotInAltName` |
| 4.2.1.6 | The CA verifies every SAN identity; mailbox identities use rfc822Name (SmtpUTF8Mailbox when the Local-part is not ASCII, RFC 9549 2.5, RFC 9598 3) and are not disguised as DNS names. | `Parsed.ViolatesIssuance`, `IssuanceRule.subjectAlternativeNameUnverified`, `IssuanceRule.mailboxIdentityWrongForm`, `IssuanceRule.dnsNameRepresentsMailbox` |
| 4.2.1.6 | Sole SAN identity requires empty subject and critical SAN; SAN is nonempty with no empty GeneralName. | `Parsed.Violates`, `CertRule.emptySubjectWithoutCriticalSan`, `CertRule.altNameEmpty`, `GeneralNamesSyntax` |
| 4.2.1.6 | rfc822Name obeys Mailbox syntax; IP addresses are four or sixteen network-order octets. | `Mailbox`, `Parsed.Violates`, `CertRule.altNameRfc822Syntax`, `CertRule.altNameIPAddressLength`, `GeneralName.der` |
| 4.2.1.6 | dNSName obeys the preferred name syntax, is not a single space, and uses the DNS field for DNS identities. | `DnsPreferred`, `Parsed.Violates`, `CertRule.altNameDnsSyntax`, `Parsed.ViolatesIssuance` |
| 4.2.1.6 | URI SAN is absolute, with scheme, scheme-specific part and an FQDN or IP address as the authority host where present. | `Uri5280`, `Parsed.Violates`, `CertRule.altNameUriSyntax` |
| 4.2.1.6 | directoryName follows issuer syntax and DN uniqueness. | `DName.Syntax`, `AttributeValueOk`, `Parsed.ViolatesIssuance`, `IssuanceRule.subjectNameReused` |
| 4.2.1.7 | Issuer alternative names use the SAN encodings. | `GeneralName.Syntax`, `GeneralName.der`, `Parsed.AltName`, `Parsed.Violates` |
| 4.2.1.8 | Subject directory attributes are noncritical. | `Parsed.Violates`, `CertRule.subjectDirectoryAttributesCritical` |
| 4.2.1.9 | cA is asserted for certificate signing; signers have critical basic constraints. | `MayVerifyCertSignatures`, `Parsed.ViolatesIssuance`, `IssuanceRule.certSignerWithoutBasicConstraints` |
| 4.2.1.9 | pathLenConstraint is nonnegative and present only with cA and keyCertSign. | `ExtValue`, `Parsed.Violates`, `CertRule.pathLenWithoutCertSign`, `PathLenAllows` |
| 4.2.1.10 | Name constraints occur only in CA certificates, are critical and nonempty. | `Parsed.Violates`, `CertRule.nameConstraintsNotCA`, `CertRule.nameConstraintsNotCritical`, `CertRule.nameConstraintsEmpty` |
| 4.2.1.10 | Minimum is zero and maximum absent in issued constraints. | `Parsed.Violates`, `CertRule.subtreeMinimumNonZero`, `CertRule.subtreeMaximumPresent` |
| 4.2.1.10 | Process directoryName constraints; process other critical constrained forms/bounds or reject a subsequent certificate carrying that form. | `Recognition.directoryNameConstraints`, `SubtreesMustReject`, `NameConstraintsMustReject` |
| 4.2.1.10 | Apply permitted/excluded subtrees to all names, with the self-issued nonfinal exception. | `Parsed.ConstrainedName`, `Within`, `NameConstraintsMustReject` |
| 4.2.1.10 | URI constraint is an FQDN; a URI without a comparable FQDN host fails a URI constraint. | `CertRule.subtreeUriForm`, `Parsed.Violates`, `UriFqdnHost`, `SubtreesMustReject` |
| 4.2.1.10 | Apply email constraints to subject emailAddress when no SAN; apply directoryName to subject and directoryName SAN, and X.400 constraints to X.400 names. | `Parsed.ConstrainedName`, `Parsed.SubjectEmail`, `Within`, `SubtreesMustReject` |
| 4.2.1.10 | Compare DN attributes by section 7.1; encode DN constraints identically to constrained subjects. | `DnWithin`, `NameMatching.valueMatch`, `Parsed.ViolatesIssuance`, `IssuanceRule.directoryNameConstraintEncoding` |
| 4.2.1.10 | IP constraints use address plus mask, eight or thirty-two octets. | `Parsed.Violates`, `CertRule.subtreeIPAddressForm`, `PrefixMask`, `IpWithin` |
| 4.2.1.11 | Support requireExplicitPolicy; inhibitPolicyMapping support implies policyMappings support; unsupported critical inhibitPolicyMapping is rejected. | `Recognition.required`, `Recognition.inhibitNeedsMappings`, `Parsed.Must`, `MandatoryReject.unsupportedInhibitPolicyMapping`, `ExplicitPolicyRequired`, `PolicyMappingAllowed` |
| 4.2.1.11 | Policy constraints are nonempty and critical. | `Parsed.Violates`, `CertRule.policyConstraintsEmpty`, `CertRule.policyConstraintsNotCritical` |
| 4.2.1.12 | Key-purpose identifiers are allocated by IANA or X.660 authority. | `Parsed.ViolatesIssuance`, `IssuanceRule.keyPurposeUnallocated` |
| 4.2.1.12 | Use a certificate only for allowed EKU purposes; process KU and EKU independently and reject every use when none is consistent with both. | `ConsistentWithBoth`, `MustNotBeUsed`, `PurposeMustBeRefused`, `KeyUseAllowed` |
| 4.2.1.13 | A distribution point has a name or cRLIssuer; omit cRLIssuer for the certificate issuer, otherwise include its exact DN and any required distributionPoint. | `Parsed.Violates`, `CertRule.distributionPointOnlyReasons`, `CertRule.crlIssuerNotDirectoryName`, `Parsed.ViolatesIssuance`, `IssuanceRule.crlIssuerField`, `IssuanceRule.crlIssuerWithoutDistributionPoint`, `IssuanceRule.distributionCrlMismatch` |
| 4.2.1.13 | Full-name alternatives obtain the same CRL; HTTP/FTP returns one DER CRL; LDAP specifies the CRL entry and one appropriate attribute. | `Parsed.ViolatesIssuance`, `IssuanceRule.distributionCrlResource`, `IssuanceRule.ldapCrlTarget`, `Parsed.Violates`, `CertRule.crlLdapUrl` |
| 4.2.1.13 | Do not use a relative name with multiple CRL issuers. | `Parsed.Violates`, `CertRule.relativeNameWithSeveralCrlIssuers` |
| 4.2.1.13 | Absent reasons means all reasons; at least one referenced CRL covers all reasons. | `Parsed.DistributionPointMeans`, `Parsed.ViolatesIssuance`, `IssuanceRule.distributionCrlForAllReasons`, `IssuanceRule.distributionCrlMismatch` |
| 4.2.1.14 | InhibitAnyPolicy is critical and specifies its skip count. | `Parsed.Violates`, `CertRule.inhibitAnyPolicyNotCritical`, `InhibitAnyPolicyAllows` |
| 4.2.1.15 | Freshest CRL is noncritical and has the distribution-point syntax and semantics. | `Parsed.Violates`, `CertRule.freshestCrlCritical`, `Parsed.DistPoints`, `Parsed.DistributionPointMeans` |
| 4.2.2.1, 4.2.2.2 | AIA and SIA are noncritical. | `Parsed.Violates`, `CertRule.authorityInfoAccessCritical`, `CertRule.subjectInfoAccessCritical` |
| 4.2.2.1, 4.2.2.2 | LDAP CA retrieval names the certificate entry and appropriate attributes. | `LdapUrl`, `Parsed.Violates`, `CertRule.accessLdapUrl`, `Parsed.ViolatesIssuance`, `IssuanceRule.ldapCertTarget` |
| 4.2.2.1, 4.2.2.2 | HTTP/FTP certificate retrieval uses a URI returning DER certificates or a certs-only CMS message; clients accept individual DER certificates. | `Parsed.ViolatesIssuance`, `IssuanceRule.accessLocationForm`, `IssuanceRule.accessCertificateResource`, `CertificateRetrievalSpec` |
| 4.2.2.2 | HTTP/FTP timestamp locations are URIs; email timestamp locations are rfc822Name. | `Parsed.ViolatesIssuance`, `IssuanceRule.accessLocationForm` |
| 7.1, via 4.2.1.10 | Support PrintableString and UTF8String, six-step LDAP string preparation, caseIgnoreMatch, insignificant spaces and DN/RDN comparison. | `NameMatching.Transcodes`, `NameMatching.stringMatch`, `NameMatching.valueMatch`, `DnMatch`, `RdnMatch`, `Charsets.prepare` |
| 7.2, 7.3, 7.5, via 4.2.1.10 | DNS/domainComponent and mailbox domains compare case-insensitively; DNS constraints compare labels. | `CiEq`, `DnsWithin`, `NameMatching.valueMatch`, `Rfc822Within` |
| RFC 9598 sections 3, 5, 6 | An SmtpUTF8Mailbox has a non-ASCII Local-part, no Byte Order Mark and a lowercase ASCII domain; email address name constraints are rfc822Name. | `Parsed.Violates`, `CertRule.smtpUtf8MailboxAsciiLocalPart`, `CertRule.smtpUtf8MailboxByteOrderMark`, `CertRule.smtpUtf8MailboxDomainForm`, `CertRule.smtpUtf8MailboxConstraint` |
| 7.2 (RFC 9549 2.3) | U-labels in a dNSName are converted to A-labels, "xn--" and the Punycode encoding; DNS names are equal by a case-insensitive exact match; display converts A-labels to U-labels (SHOULD). | `DnsNameStored`, `IdnStored`, `StoredLabel`, `DnsNameEqual`, `IdnDisplay`, `Charsets.Idna.Ucd.ALabelOf`, `Charsets.Punycode.encode` (in `X509Internationalized` and `Charsets`) |
| 7.3 (RFC 9549 2.4) | A domainComponent label from an IDN has its U-labels converted to A-labels; display converts ACE labels to Unicode (should). | `DcLabelStored`, `DcLabelDisplay` |
| 7.4 | IRIs map to URIs by RFC 3987 3.1 with NFC (variant b), without converting ireg-name first; URIs compare after steps 1 to 5 (IDN to ACE, lowercase scheme and host, percent-encoding and path segment normalization, scheme-based normalization recognized for ldap, http, https, ftp), case-sensitively. | `IriToUri`, `iriStep2`, `UriComparisonForm`, `HostAce`, `uriStep2`, `uriStep3`, `uriStep4`, `uriStep5`, `recognizedSchemes`, `UriEquivalent` |
| 7.5 (RFC 9549 2.5); RFC 9598 3 | Host-part U-labels converted to A-labels; ASCII local-part in rfc822Name, non-ASCII local-part in SmtpUTF8Mailbox with no BOM and an RFC 6531 local-part; local-parts match exactly and host-parts case-insensitively. | `MailboxGeneralName`, `Utf8LocalPart`, `Utf8NoBom`, `MailboxMatch`, `MailboxDisplay` |
| RFC 9549 2.2; RFC 9598 6 | An application that processes SmtpUTF8Mailbox applies rfc822Name constraints to it and to rfc822Name by domain, local parts stripped. | `oidSmtpUTF8Mailbox`, `Recognition.SmtpUtf8Aware`, `Recognition.MailAddress`, `Recognition.ConstraintForm`, `MailWithin9598`, `Recognition.InSubtree`, `SubtreesMustReject` |
| Appendix A.1 | ORAddress upper bounds are mandatory. | `ORAddressSyntax`, `BuiltInStandardAttributesOk`, `ExtensionAttributesOk` |
| Appendix B | PrintableString excludes @ and underscore; named bits omit trailing zero bits; support OIDs through twenty arcs, values through 2^28-1 and dotted forms through 100 bytes. | `Str.SizeIn`, `Charsets.IsPrintable`, `Asn1Spec.BitStringContent`, `Asn1Spec.Oid.valid`, `Asn1Spec.Oid.content`, `OidWithinSupport` |
| RFC 1034 section 3.5; RFC 1123 section 2.1 | DNS names obey the label grammar, including digit-leading host labels. | `DnsLabel`, `DnsSubdomain` |
| RFC 2821 section 4.1.2 | Mailboxes obey local-part and domain syntax. | `Mailbox`, `LocalPart`, `MailDomain` |
| RFC 3986 sections 2, 3 | URIs obey absolute URI, authority, path, query, fragment and escaping syntax; a host percent-encodes only UTF-8. | `Uri3986`, `Uri5280`, `Authority`, `HierPart` |
| RFC 4516 section 2 | LDAP URLs obey field and percent-escaping syntax. | `LdapUrl`, `LdapField`, `LdapAfterAttributes`, `LdapExtensions` |
| RFC 4514 section 3; RFC 4515 section 3 | LDAP distinguished names and filters obey their string grammars and escaping rules. | `DistinguishedNameString`, `FilterSyntax`, `LdapFilter` |
| RFC 4511 section 4.5.1.8; RFC 4512 sections 1.4, 2.5 | LDAP attribute selectors and descriptions obey their productions. | `LdapAttributesField`, `AttributeDescription`, `LdapOid`, `NumericOid` |

This file states, independently of any implementation:

* which byte strings are certificates: exactly the DER encodings (X.690,
  which RFC 5280 section 4.1 names as the encoding) of values of the
  `Certificate` type of RFC 5280 section 4.1 and Appendix A;
* what each certificate means: the decoded `Parsed` value, every field,
  with each recognized extension decoded into its section 4.2 type;
* which inputs a parser must reject, which it may reject (and with which
  `Rejection`), and which it must accept;
* what an encoder must produce, and the issuer obligations formalized
  below. Signature verification (sections 4.1.1.2, 4.1.1.3, 4.1.2.7 and
  6.1.3 (a)(1)), the IDN and IRI conversions of section 7 and the CRL
  profile of section 5 are stated in their own files. What sections 4,
  6.1 and 6.2 still leave unresolved here is exactly three things: the
  Unicode Normalization Form C (UAX #15, October 2006) that section
  4.2.1.4, as replaced by RFC 6818 section 3, recommends for explicitText,
  which `Charsets` does not hold (its data are Unicode 3.2), so
  `Recommended.ShouldRule.explicitTextNotNfc` takes it as a
  parameter; the "certs-only" CMS message of RFC 2797 that sections
  4.2.2.1 and 4.2.2.2 name, whose syntax no file states, so
  `Recommended.CmsRetrievalRecommended` takes its encoding as a
  parameter; and the contents of VideotexString, GraphicString and
  GeneralString values inside open types (see below).

Where the RFC leaves a choice, the choice is stated as a set of allowed
outcomes (`Choice`; the `Recognition` record of which extensions, name
forms and qualifiers an implementation recognizes and processes; the
`PurposeConsistency` relation an application supplies between key purposes
and key usage bits; and the `IssuanceContext` facts that only the issuer
knows).

Structure of the parser contract (`ParserSpec`):

* MUST reject: input that is not the DER encoding of a `Certificate`
  (this includes trailing bytes, BER-only forms, explicit DEFAULT values,
  unsorted SET OF, non-minimal integers and lengths); a recognized
  extension whose value is not the DER encoding of its section 4.2 type;
  a critical extension that is not recognized; a critical extension whose
  content cannot be processed (section 4.2): a policy qualifier it does
  not interpret; a general name it does not process in any extension that
  carries general names (subjectAltName, issuerAltName, distribution point
  fullName and cRLIssuer in cRLDistributionPoints and freshestCRL,
  authorityCertIssuer, access locations); a nameRelativeToCRLIssuer it
  does not process; an access method it does not process; a subject
  directory attribute type it does not process; an inhibitPolicyMapping it
  does not support. Name constraints are the exception section 4.2.1.10
  makes: a constraint or subtree bounds the application does not process
  must cause rejection only of a subsequent certificate holding a name of
  that form (`NameConstraintsMustReject`); on the CA certificate itself
  they are a MAY-reject (`Choice`).
* MAY reject: a certificate that breaks a MUST of sections 4.1 or 4.2
  that is checkable from the certificate alone and that relying parties
  are not required to process (`CertRule`, judged on the parser's own
  decoding or on the full decoding of every section 4.2 extension), or
  that uses a form the RFC lets applications refuse (`Choice`, which
  includes critical name constraints the application does not process). A MUST
  that binds only the CA while the RFC requires applications to process
  certificates that break it (`CaOnlyRule`: GeneralizedTime validity
  dates through 2049) is never a reason to reject.
* MUST accept, with the exact decoded value: every other certificate.

Structure of the encoder contract (`EncoderSpec`): a certificate issuer's
encoder produces exactly the DER encoding of a certificate that conforms
(`Conforming`): every section 4.2 extension decodes to its type, and the
certificate breaks no `CertRule`, no `CaOnlyRule` and no `IssuanceRule`.
It produces nothing for any other certificate. The CA's obligations are
judged on the full decoding of every section 4.2 extension, never on what
some relying party recognizes.

Meaning beyond the decoded fields: the validity period (`InValidityPeriod`,
section 4.1.2.5); the usage restrictions of sections 4.2.1.3, 4.2.1.9 and
4.2.1.12; which names a name constraints extension permits and excludes,
and when a later certificate must be rejected under it (section 4.2.1.10,
`Within`, `NameConstraintsMustReject`); and the distribution point name,
reasons and CRL issuer each distribution point denotes (sections 4.2.1.13
and 4.2.1.15, `DistributionPointMeans`). `KeyUsageAllows` states operation
restrictions, and `KeyUseAllowed` combines them with EKU restrictions.
`PathLenAllows`, `InhibitAnyPolicyAllows`, `PolicyMappingAllowed` and
`ExplicitPolicyRequired` state the path-relative extension meanings.

Scope. In scope: all of section 4.1 (every TBSCertificate field), all
standard extensions of section 4.2.1 and both private extensions of
section 4.2.2, the naming attributes of section 4.1.2.4 with their
Appendix A syntaxes, the DER rules of X.690 for every type used, and the
name syntaxes that section 4.2.1.6 imports (RFC 1034 section 3.5 with
RFC 1123 section 2.1 for dNSName, RFC 2821 section 4.1.2 for rfc822Name,
RFC 3986 for uniformResourceIdentifier), the internationalized mail
address name constraints of RFC 9549 section 2.2 and RFC 9598 sections 3,
5 and 6 (SmtpUTF8Mailbox, for an application that processes it), and the
LDAP URL syntax that
sections 4.2.1.13, 4.2.2.1 and 4.2.2.2 import (RFC 4516 section 2 with
RFC 4514 section 3 distinguished names, RFC 4515 section 3 filters,
RFC 4511 section 4.5.1.8 attribute selectors and the RFC 4512 sections
1.4 and 2.5 productions they use).

External dependencies and unresolved coverage:

* Signature verification and the algorithm-specific contents of
  AlgorithmIdentifier parameters and subjectPublicKey (sections 4.1.1.2,
  4.1.1.3, 4.1.2.7): the RFC delegates them to RFC 3279, RFC 4055 and
  RFC 4491. They are stated in `X509Algorithms` from RFC 3279, RFC 4055,
  RFC 5480, RFC 5758 and RFC 8410, with verification bound to the
  reference algorithms of RFC 8017, FIPS 186-4 and RFC 8032, and required
  by path validation (`X509Spec.Path.signatureValid`). This file's syntax
  still takes parameters as any single DER value and keys as bit strings;
  MD2, MD5, SHA-224, DSA and ECDSA on other named curves have no reference
  there, and the GOST algorithms of RFC 4491 are not stated.
* The textual encoding of certificates, CRLs and keys (RFC 7468) is in
  `X509Pem`.
* Issuer state is an input, not a scope exclusion. `IssuanceContext`
  describes actual issued certificates, CRLs, verified names, allocations,
  retrieved resources and valid paths. `IssuanceRule` checks serial and DN
  uniqueness, subject/issuer encoding, key identifier linkage, SAN
  verification, the identities bound into subjectAltName, resource
  contents and retirement after status maintenance.
  These relations must describe the actual world, not selected subsets.
* Certification path validation (section 6.1) is in `X509PathSpec`, and
  the contract of a path validator with the further limits section 6.2
  allows is `Path.PathValidatorSpec` (`X509PathUse`). The usage
  restrictions that sections 4.2.1.3, 4.2.1.9 and 4.2.1.12 place on a
  single certificate are kept (`MayVerifyCertSignatures`,
  `MayVerifyCrlSignatures`, `PurposeMustBeRefused`, `MustNotBeUsed`), and so
  is the name constraint verdict for one constraining CA certificate and
  one later certificate (`NameConstraintsMustReject`, with the self-issued
  exception of 4.2.1.10 taken from whether the later one is final).
* Section 7 is used where section 4.2.1.10 refers to it for name
  comparison: label-by-label case-insensitive DNS names (7.2), the DN
  matching structure (7.1), domainComponent (7.3), lowercase URI hosts
  (7.4) and mailbox matching (7.5). Attribute values match under the
  RFC 4518 string preparation with RFC 3454 case folding
  (`NameMatching.valueMatch`); the preparation, its tables and its
  theorems are the `Charsets` package. What 7.1 makes optional stays a
  choice of the implementation: comparing TeletexString, BMPString and
  UniversalString values, the TeletexString transcoding RFC 4518 2.1
  leaves "a local matter", and attribute types with other matching rules.
  The IDN and IRI conversions of 7.2 to 7.5, which act on names before they
  are stored in a certificate, follow RFC 5280 as updated by RFC 9549 and
  are in `X509Internationalized`, over the Unicode Character Database of
  the version the implementation uses (`Charsets.Idna.Ucd`).
* The meaning of name constraints on otherName, ediPartyName and
  registeredID ("not defined by this specification", 4.2.1.10) and on
  x400Address (no rule given), and of minimum and maximum ("not used with
  any name forms" in this profile; X.509 defines them): the application's
  `NameMatching.otherWithin` and `boundedWithin`.
* A fixed table of which key-usage bits are consistent with each id-kp
  purpose: section 4.2.1.12 lists bits beside each purpose only as ASN.1
  comments ("may be consistent") and leaves consistency to the
  application. The rule that a certificate with both extensions is used
  only for a purpose consistent with both is kept, over the
  application's `PurposeConsistency` relation.
* Which LDAP entry holds the CRL or the certificates, and which attribute
  descriptions are "appropriate" (sections 4.2.1.13, 4.2.2.1, 4.2.2.2,
  RFC 4523): facts about the directory, stated as issuer facts
  (`IssuanceContext.ldapCrlLocation`, `ldapCertLocation`). The URL's own
  syntax and its required <dn> and <attributes> fields are `CertRule`s.
* x400Address is decoded as the DER tree of its ORAddress SEQUENCE (no
  per-field record type), but its syntax is checked in full against the
  ORAddress definition of Appendix A.1 with its upper bounds, which "MUST
  be regarded as mandatory" (`ORAddressSyntax`). Which X.400 originator
  or recipient an ORAddress names (X.411 semantics) is outside RFC 5280.
* Mailbox identities disguised as DNS names (4.2.1.6) and purpose OID
  allocation (4.2.1.12) are checked against issuer facts; neither can be
  inferred from a name's bytes or an OID's arc syntax alone.
* The DER rules of every value, inside open types too (ANY: algorithm
  parameters, attribute values of unknown types, otherName values,
  unknown policy qualifiers), are `rfc/asn1`'s (`Node.IsDer held`). For a
  universal SET that means either SET ordering (X.690 10.3) or SET OF
  ordering (X.690 11.6), since the open type does not say which it is;
  REAL, RELATIVE-OID, EXTERNAL, EMBEDDED PDV and CHARACTER STRING have
  their contents and shape rules; reserved and unassigned universal tags
  are refused. The register-defined strings (TeletexString,
  VideotexString, GraphicString, GeneralString, ObjectDescriptor) are
  read with the register `Charsets.Iso2022.held`, so a string that uses
  an entry of the International Register it does not hold is not read.
  No field of RFC 5280 has one of these types but TeletexString.
* Normalization Form C, which section 4.2.1.4 (as replaced by RFC 6818
  section 3) recommends for UTF8String and BMPString explicitText: [NFC]
  is UAX #15 of October 2006, and `Charsets` holds the Unicode 3.2 data
  and Form KC only. `X509Recommended` takes the form as a parameter.
* The "certs-only" CMS message (RFC 2797) that sections 4.2.2.1 and
  4.2.2.2 allow at HTTP and FTP locations and that applications SHOULD
  accept: `RetrievedResource.certsOnlyCms` holds its decoded
  certificates, and `Recommended.CmsRetrievalRecommended` takes its
  BER or DER encoding as a parameter.
* Extensions defined outside RFC 5280: a parser that recognizes one is
  outside this spec; here every extension not in `knownExtensionOids` is
  unrecognized.
-/

namespace X509Spec

open Classical

export Asn1Spec (digits2 digits4 utf8Encode Oid StringKind Node Node.prim Node.cons Node.tag Node.encode Node.encodeAll Node.IsDer Tag Tag.univ
  Tag.ctx TagClass SetOfOrder lexLe)
export Charsets.Iso2022 (held)

noncomputable section

/-! ## Bytes and characters -/

/- No RFC rule: the octet string type the spec works over -/
abbrev Bytes := List UInt8

/- No RFC rule: reads octets as numbers -/
def Bytes.codes (b : Bytes) : List Nat := b.map UInt8.toNat

/- RFC text (verbatim):
RFC 2234 6.1:
        ALPHA          =  %x41-5A / %x61-7A   ; A-Z / a-z
-/
def isUpper (c : Nat) : Prop := 65 ≤ c ∧ c ≤ 90
/- RFC text (verbatim):
RFC 2234 6.1:
        ALPHA          =  %x41-5A / %x61-7A   ; A-Z / a-z
-/
def isLower (c : Nat) : Prop := 97 ≤ c ∧ c ≤ 122
/- RFC text (verbatim):
RFC 2234 6.1:
        ALPHA          =  %x41-5A / %x61-7A   ; A-Z / a-z
-/
def isAlpha (c : Nat) : Prop := isUpper c ∨ isLower c
/- RFC text (verbatim):
RFC 2234 6.1:
        DIGIT          =  %x30-39
                               ; 0-9
-/
def isDigit (c : Nat) : Prop := 48 ≤ c ∧ c ≤ 57
/- RFC text (verbatim):
RFC 2234 6.1:
        DIGIT          =  %x30-39
                               ; 0-9

RFC 2234 6.1:
        HEXDIG         =  DIGIT / "A" / "B" / "C" / "D" / "E" / "F"

RFC 2234 2.3:
   ABNF permits specifying literal text string directly, enclosed in
   quotation-marks.  Hence:

        command     =  "command string"

   Literal text strings are interpreted as a concatenated set of
   printable characters.

        NOTE:     ABNF strings are case-insensitive and
                  the character set for these strings is us-ascii.

   Hence:

        rulename = "abc"

   and:

        rulename = "aBc"

   will match "abc", "Abc", "aBc", "abC", "ABc", "aBC", "AbC" and "ABC".
-/
def isHexDig (c : Nat) : Prop := isDigit c ∨ (65 ≤ c ∧ c ≤ 70) ∨ (97 ≤ c ∧ c ≤ 102)
/- RFC text (verbatim):
RFC 1034 3.5:
<let-dig> ::= <letter> | <digit>

<letter> ::= any one of the 52 alphabetic characters A through Z in
upper case and a through z in lower case

<digit> ::= any one of the ten digits 0 through 9

RFC 2821 4.1.3:
      Let-dig = ALPHA / DIGIT
-/
def isLetDig (c : Nat) : Prop := isAlpha c ∨ isDigit c
/- RFC text (verbatim):
RFC 1034 3.5:
<ldh-str> ::= <let-dig-hyp> | <let-dig-hyp> <ldh-str>

<let-dig-hyp> ::= <let-dig> | "-"

<let-dig> ::= <letter> | <digit>

RFC 2821 4.1.3:
      Ldh-str = *( ALPHA / DIGIT / "-" ) Let-dig
-/
def isLdh (c : Nat) : Prop := isLetDig c ∨ c = 45

/- RFC text (verbatim):
RFC 2234 2.3:
   ABNF permits specifying literal text string directly, enclosed in
   quotation-marks.  Hence:

        command     =  "command string"

   Literal text strings are interpreted as a concatenated set of
   printable characters.

        NOTE:     ABNF strings are case-insensitive and
                  the character set for these strings is us-ascii.

   Hence:

        rulename = "abc"

   and:

        rulename = "aBc"

   will match "abc", "Abc", "aBc", "abC", "ABc", "aBC", "AbC" and "ABC".
-/
/-- ASCII case folding for ABNF literal strings, which are case-insensitive
(RFC 2234 section 2.3). -/
def foldCase (c : Nat) : Nat := if isUpper c then c + 32 else c

/- RFC text (verbatim):
RFC 2234 2.3:
   ABNF permits specifying literal text string directly, enclosed in
   quotation-marks.  Hence:

        command     =  "command string"

   Literal text strings are interpreted as a concatenated set of
   printable characters.

        NOTE:     ABNF strings are case-insensitive and
                  the character set for these strings is us-ascii.

   Hence:

        rulename = "abc"

   and:

        rulename = "aBc"

   will match "abc", "Abc", "aBc", "abC", "ABc", "aBC", "AbC" and "ABC".

RFC 1034 3.1:
By convention, domain names can be stored with arbitrary case, but
domain name comparisons for all present domain functions are done in a
case-insensitive manner, assuming an ASCII character set, and a high
order zero bit.  This means that you are free to create a node with
label "A" or a node with label "a", but not both as brothers; you could
refer to either using "a" or "A".  When you receive a domain name or
label, you should preserve its case.  The rationale for this choice is
that we may someday need to add full binary domain names for new
services; existing services would not be changed.

RFC 5280 7.2:
   When comparing DNS names for equality, conforming implementations
   MUST perform a case-insensitive exact match on the entire DNS name.
   When evaluating name constraints, conforming implementations MUST
   perform a case-insensitive exact match on a label-by-label basis.  As
   noted in Section 4.2.1.10, any DNS name that may be constructed by
   adding labels to the left-hand side of the domain name given as the
   constraint is considered to fall within the indicated subtree.
-/
def CiEq (a b : List Nat) : Prop := a.map foldCase = b.map foldCase

/- No RFC rule: decimal value of a digit string -/
/-- Decimal value of a digit string. -/
def decValue (s : List Nat) : Nat := s.foldl (fun acc c => acc * 10 + (c - 48)) 0

/-! ## Part 1. DER (X.690), the encoding RFC 5280 section 4.1 requires

"For signature calculation, the data that is to be signed is encoded using
the ASN.1 distinguished encoding rules (DER) [X.690]" (section 4.1). A
certificate is exactly the DER encoding of a `Certificate` value. The DER
itself is `rfc/asn1`'s (X.690): the encoding tree `Node`, its tags, the
identifier, length and contents octets (`Node.encode`), object identifiers
(`Oid`, `Oid.valid`, `Oid.content`), the restricted string kinds and their
contents, the time contents, and the DER rules of every universal type
(`Node.IsDer`). This part states only how the values of this spec become
trees. -/

/- No RFC rule: fixed-width big-endian octets of a number -/
/-- Fixed-width big-endian encoding of `v` in `k` octets. -/
def fixedBE (k v : Nat) : List Nat :=
  (List.range k).reverse.map (fun i => v / 256 ^ i % 256)


/-! ### Content octets of the universal types -/

/- RFC text (verbatim):
ITU-T X.690 (02/2021) 8.3:
  8.3          Encoding of an integer value
  8.3.1        The encoding of an integer value shall be primitive. The contents octets shall consist of one or more octets.
  8.3.2      If the contents octets of an integer value encoding consist of more than one octet, then the bits of the first octet and
  bit 8 of the second octet:
               a)    shall not all be ones; and
               b)    shall not all be zero.
                    NOTE – These rules ensure that an integer value is always encoded in the smallest possible number of octets.

  8.3.3      The contents octets shall be a two's complement binary number equal to the integer value, and consisting of bits 8
  to 1 of the first octet, followed by bits 8 to 1 of the second octet, followed by bits 8 to 1 of each octet in turn up to and including
  the last octet of the contents octets.
        NOTE – The value of a two's complement binary number is derived by numbering the bits in the contents octets, starting with bit 1 of
        the last octet as bit zero and ending the numbering with bit 8 of the first octet. Each bit is assigned a numerical value of 2N, where N is
        its position in the above numbering sequence. The value of the two's complement binary number is obtained by summing the numerical
        values assigned to each bit for those bits which are set to one, excluding bit 8 of the first octet, and then reducing this v alue by the
        numerical value assigned to bit 8 of the first octet if that bit is set to one.
-/
/-- Minimal two's complement, big-endian (X.690 8.3.2: the first nine bits
are never all zero or all one). -/
def intBytes (v : Int) : List Nat :=
  if h : -128 ≤ v ∧ v < 128 then [(v % 256).toNat]
  else intBytes (v / 256) ++ [(v % 256).toNat]
termination_by v.natAbs
decreasing_by omega

/- No RFC rule: octets of `intBytes`, where the rule is stated -/
def intContent (v : Int) : Bytes := (intBytes v).map UInt8.ofNat

/- RFC text (verbatim):
ITU-T X.690 (02/2021) 8.2:
  8.2          Encoding of a boolean value
  8.2.1        The encoding of a boolean value shall be primitive. The contents octets shall consist of a single octet.
  8.2.2        If the boolean value is:
               FALSE

  the octet shall be zero.
  If the boolean value is
               TRUE

  the octet shall have any non-zero value, as a sender's option.

ITU-T X.690 (02/2021) 11.1:
  11.1        Boolean values
  If the encoding represents the boolean value TRUE, its single contents octet shall have all eight bits set to one. (Contrast with
  8.2.2.)
-/
/-- BOOLEAN content (X.690 8.2, 11.1: TRUE is 0xFF in DER). -/
def boolContent (b : Bool) : Bytes := if b then [0xFF] else [0x00]

/- No RFC rule: value of a bit list read as a binary number -/
def bitsValue (bs : List Bool) : Nat :=
  bs.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0

/- RFC text (verbatim):
ITU-T X.690 (02/2021) 8.6.2:
  8.6.2        The contents octets for the primitive encoding shall contain an initial octet followed by zero, one or more subsequent
  octets.
  8.6.2.1 The bits in the bitstring value, commencing with the leading bit and proceeding to the trailing bit, shall be placed in
  bits 8 to 1 of the first subsequent octet, followed by bits 8 to 1 of the second subsequent octet, followed by bits 8 to 1 of each
  octet in turn, followed by as many bits as are needed of the final subsequent octet, commencing with bit 8.
        NOTE – The terms "leading bit" and "trailing bit" are defined in Rec. ITU-T X.680 | ISO/IEC 8824-1, 22.2.

  8.6.2.2 The initial octet shall encode, as an unsigned binary integer with bit 1 as the least significant bit, the number of
  unused bits in the final subsequent octet. The number shall be in the range zero to seven.
  8.6.2.3      If the bitstring is empty, there shall be no subsequent octets, and the initial octet shall be zero.

ITU-T X.690 (02/2021) 11.2.1:
  11.2        Unused bits
  11.2.1      Each unused bit in the final octet of the encoding of a bit string value shall be set to zero.
-/
/-- BIT STRING content (X.690 8.6, 11.2.1): one octet giving the number of
unused bits, then the bits, first bit in bit 8 of the first octet, unused
bits zero. The empty bit string is the single octet 0x00. -/
def bitContent (bs : List Bool) : Bytes :=
  let unused := (8 - bs.length % 8) % 8
  let padded := bs ++ List.replicate unused false
  (unused :: fixedBE ((bs.length + 7) / 8) (bitsValue padded)).map UInt8.ofNat


/- RFC text (verbatim):
RFC 5280 Appendix B:
   Object Identifiers (OIDs) are used throughout this specification to
   identify certificate policies, public key and signature algorithms,
   certificate extensions, etc.  There is no maximum size for OIDs.
   This specification mandates support for OIDs that have arc elements
   with values that are less than 2^28, that is, they MUST be between 0
   and 268,435,455, inclusive.  This allows each arc element to be
   represented within a single 32-bit word.  Implementations MUST also
   support OIDs where the length of the dotted decimal (see Section 1.4
   of [RFC4512]) string representation can be up to 100 bytes
   (inclusive).  Implementations MUST be able to handle OIDs with up to
   20 elements (inclusive).  CAs SHOULD NOT issue certificates that
   contain OIDs that exceed these requirements.  Likewise, CRL issuers
   SHOULD NOT issue CRLs that contain OIDs that exceed these
   requirements.

RFC 4512 1.4:
   Object identifiers (OIDs) [X.680] are represented in LDAP using a
   dot-decimal format conforming to the ABNF:

      numericoid = number 1*( DOT number )
-/
/-- RFC 5280 Appendix B: the OIDs every implementation MUST support (at most
20 arcs, each below 2^28, and a dotted-decimal form, RFC 4512 1.4, of at most
100 bytes). "CAs SHOULD NOT issue certificates that contain OIDs that exceed
these requirements." A parser accepts every valid OID (`Asn1Spec.Oid.valid`), so it meets the
MUST; an OID outside this set is a SHOULD NOT for the issuer, never a reason
to reject. -/
def OidWithinSupport (o : Oid) : Prop :=
  o.arcs.length ≤ 20 ∧ (∀ a ∈ o.arcs, a < 2 ^ 28) ∧
    (o.arcs.map (fun a => (Nat.toDigits 10 a).length)).sum + (o.arcs.length - 1) ≤ 100

/-! ### Character string types (X.680 clause 41, RFC 3629) -/

/-! The restricted character string types, their tags and the DER rules of
their contents are `rfc/asn1`'s: `Asn1Spec.StringKind`, its `tagNumber`,
`Asn1Spec.StringContent` and `Asn1Spec.TeletexContent` (X.680 41, X.690
8.23). UTF-8 outside ASN.1 values (LDAP strings, URIs, the TLS reference
identifier) is `Asn1Spec.utf8Encode` over `Charsets.IsScalar` code points
(RFC 3629 3). -/

/- RFC text (verbatim):
ITU-T X.690 (02/2021) 8.23.1:
  8.23       Encoding for values of the restricted character string types
  8.23.1     The data value consists of a string of characters from the character set specified in the ASN.1 type definition.
  8.23.2     Each data value shall be encoded independently of other data values of the same type.

ITU-T X.690 (02/2021) 8.23.3:
  8.23.3      Each character string type shall be encoded as if it had been declared:
  [UNIVERSAL x] IMPLICIT OCTET STRING

  where x is the number of the universal class tag assigned to the character string type in Rec. ITU-T X.680 | ISO/IEC 8824-1.
  The value of the octet string is specified in 8.23.4 and 8.23.5.
-/
/-- A character string value: its type and its content octets. -/
structure Str where
  kind : StringKind
  content : Bytes
  deriving Repr

/- RFC text (verbatim):
ITU-T X.690 (02/2021) 8.23.3:
  8.23.3      Each character string type shall be encoded as if it had been declared:
  [UNIVERSAL x] IMPLICIT OCTET STRING

  where x is the number of the universal class tag assigned to the character string type in Rec. ITU-T X.680 | ISO/IEC 8824-1.
  The value of the octet string is specified in 8.23.4 and 8.23.5.

ITU-T X.690 (02/2021) 10.2:
  10.2        String encoding forms
  For bitstring, octetstring and restricted character string types, the constructed form of encoding shall not be used. (Contrast
  with 8.23.6.)
-/
def Str.der (s : Str) : Node := .prim (Tag.univ s.kind.tagNumber) s.content

/- RFC text (verbatim):
ITU-T X.680 (02/2021) 51.5.3:
  51.5.3 The "Constraint" specifies the permitted integer values for the length of the specified values, and takes the
  form of any constraint which can be applied to the following parent type:
              INTEGER (0 .. MAX)

  The "Constraint" shall use the "SubtypeConstraint" alternative of "ConstraintSpec".
  51.5.4      The unit of measure depends on the parent type, as follows:
              Type                             Unit of measure
              bit string                       bit
              octet string                     octet
              character string                 character
              set-of                           component value
              sequence-of                      component value
       NOTE – The count of the number of characters specified in this subclause for determining the size of a character string value
       shall be clearly distinguished from a count of octets. The count of characters shall be interpreted according to the definition of the
       collection of characters used in the type, in particular, in relation to references to the standards, tables or registration numbers in a
       register which can appear in such a definition.
-/
/-- The string's characters lie in its type's repertoire (`Asn1Spec.PrimDecodes`)
and number between `lo` and `hi` (`hi = none` is MAX), counted as
`rfc/asn1` counts a SIZE constraint (`Asn1Spec.Schema.SizeOk`). -/
def Str.SizeIn (s : Str) (lo : Nat) (hi : Option Nat) : Prop :=
  ∃ v, Asn1Spec.PrimDecodes (.string s.kind) s.content v ∧
    (Asn1Spec.Schema.string s.kind ⟨lo, hi⟩).SizeOk v

/-! ### UTCTime and GeneralizedTime (X.690 11.7, 11.8; RFC 5280 4.1.2.5) -/

/- RFC text (verbatim):
ITU-T X.680 (02/2021) 46.2:
  46.2       The type consists of a calendar date, together with:
             a)    a local time of day, including midnight at the start of a day, but excluding midnight at the end of a day, to
                   an accuracy of:
                   1)   hours, minutes, and seconds (or seconds and fractions of a second to any number of decimal places);
                        or
                   2)   hours and minutes (or minutes and fractions of a minute to any number of decimal places); or
                   3)   hours (or hours and fractions of an hour to any number of decimal places); or
             b)    a UTC time of day, including midnight at the start of a day, but excluding midnight at the end of a day, to
                   any of the accuracies listed in a) above; or
             c)    a local time of day as specified in a) above, together with the difference between local time of day and
                   UTC.
                  NOTE – The time difference component is positive if the local time of day is ahead of UTC.

ITU-T X.680 (02/2021) 47.2:
  47.2       The type consists of values representing:
             a)   calendar date; and
             b)   time to a precision of one minute or one second; and
             c)   (optionally) a local time of day differential from coordinated universal time.
-/
structure DateTime where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  /-- Fractional-second digits (GeneralizedTime only). -/
  frac : List Nat
  deriving DecidableEq, Repr

/- RFC text (verbatim):
ITU-T X.680 (02/2021) 46.2:
  46.2       The type consists of a calendar date, together with:
             a)    a local time of day, including midnight at the start of a day, but excluding midnight at the end of a day, to
                   an accuracy of:
                   1)   hours, minutes, and seconds (or seconds and fractions of a second to any number of decimal places);
                        or
                   2)   hours and minutes (or minutes and fractions of a minute to any number of decimal places); or
                   3)   hours (or hours and fractions of an hour to any number of decimal places); or
             b)    a UTC time of day, including midnight at the start of a day, but excluding midnight at the end of a day, to
                   any of the accuracies listed in a) above; or
             c)    a local time of day as specified in a) above, together with the difference between local time of day and
                   UTC.
                  NOTE – The time difference component is positive if the local time of day is ahead of UTC.

ITU-T X.680 (02/2021) 47.3:
  47.3       The type is defined, using ASN.1, as follows:
             UTCTime ::= [UNIVERSAL 23] IMPLICIT VisibleString

  with the values of the VisibleString restricted to strings of characters which are the juxtaposition of:
             a)   the six digits YYMMDD where YY is the two low-order digits of the Christian year, MM is the month
                  (counting January as 01), and DD is the day of the month (01 to 31); and
             b)   either:
                  1)   the four digits hhmm where hh is hour (00 to 23) and mm is minutes (00 to 59); or
                  2)   the six digits hhmmss where hh and mm are as in 1) above, and ss is seconds (00 to 59); and
             c)   either:
                  1)   the character Z; or
                  2)   one of the characters + or -, followed by hhmm, where hh is hour and mm is minutes.
  The alternatives in b) above allow varying precisions in the specification of the time.

ITU-T X.690 (02/2021) 11.7.3:
  11.7.3 The fractional-seconds elements, if present, shall omit all trailing zeros; if the elements correspond to 0, they shall
  be wholly omitted, and the decimal point element also shall be omitted.
  Example
  A seconds element of "26.000" shall be represented as "26"; a seconds element of "26.5200" shall be represented as "26.52".
-/

/- RFC text (verbatim):
ITU-T X.680 (02/2021) 47.3:
  47.3       The type is defined, using ASN.1, as follows:
             UTCTime ::= [UNIVERSAL 23] IMPLICIT VisibleString

  with the values of the VisibleString restricted to strings of characters which are the juxtaposition of:
             a)   the six digits YYMMDD where YY is the two low-order digits of the Christian year, MM is the month
                  (counting January as 01), and DD is the day of the month (01 to 31); and
             b)   either:
                  1)   the four digits hhmm where hh is hour (00 to 23) and mm is minutes (00 to 59); or
                  2)   the six digits hhmmss where hh and mm are as in 1) above, and ss is seconds (00 to 59); and
             c)   either:
                  1)   the character Z; or
                  2)   one of the characters + or -, followed by hhmm, where hh is hour and mm is minutes.
  The alternatives in b) above allow varying precisions in the specification of the time.
  In alternative c) 1), the time is coordinated universal time. In alternative c) 2), the time (t1) specified by a) and b) above
  is the local time of day; the time differential (t2) specified by c) 2) above enables the coordinated universal time to be
  determined as follows:
             Coordinated universal time is t1 − t2

ITU-T X.690 (02/2021) 11.8:
  11.8      UTCTime
  11.8.1    The encoding shall terminate with "Z", as described in the ITU-T X.680 | ISO/IEC 8824-1 clause on UTCTime.

  11.8.2     The seconds element shall always be present.
  11.8.3     Midnight (GMT) shall be represented in the form:
             "YYMMDD000000Z"
  where "YYMMDD" represents the day following the midnight in question.

  11.8.4     Examples of valid representations
  "920521000000Z"
  "920622123421Z"
  "920722132100Z"

  11.8.5     Examples of invalid representations
             "920520240000Z"                     (midnight represented incorrectly)
             "9207221321Z"                         (seconds of "00" omitted)

RFC 5280 4.1.2.5.1:
4.1.2.5.1.  UTCTime

   The universal time type, UTCTime, is a standard ASN.1 type intended
   for representation of dates and time.  UTCTime specifies the year
   through the two low-order digits and time is specified to the
   precision of one minute or one second.  UTCTime includes either Z
   (for Zulu, or Greenwich Mean Time) or a time differential.

   For the purposes of this profile, UTCTime values MUST be expressed in
   Greenwich Mean Time (Zulu) and MUST include seconds (i.e., times are
   YYMMDDHHMMSSZ), even where the number of seconds is zero.  Conforming
   systems MUST interpret the year field (YY) as follows:

      Where YY is greater than or equal to 50, the year SHALL be
      interpreted as 19YY; and

      Where YY is less than 50, the year SHALL be interpreted as 20YY.
-/
/-- UTCTime in DER: YYMMDDHHMMSSZ (X.690 11.8; RFC 5280 4.1.2.5.1). YY of
50 or more means 19YY, below 50 means 20YY, so the year is 1950..2049. -/
def utcContent (d : DateTime) : Bytes :=
  (digits2 (d.year % 100) ++ digits2 d.month ++ digits2 d.day ++ digits2 d.hour ++
    digits2 d.minute ++ digits2 d.second ++ [90]).map UInt8.ofNat

/- RFC text (verbatim):
RFC 5280 4.1.2.5.1:
   For the purposes of this profile, UTCTime values MUST be expressed in
   Greenwich Mean Time (Zulu) and MUST include seconds (i.e., times are
   YYMMDDHHMMSSZ), even where the number of seconds is zero.  Conforming
   systems MUST interpret the year field (YY) as follows:

      Where YY is greater than or equal to 50, the year SHALL be
      interpreted as 19YY; and

      Where YY is less than 50, the year SHALL be interpreted as 20YY.

ITU-T X.680 (02/2021) 47.3:
  47.3       The type is defined, using ASN.1, as follows:
             UTCTime ::= [UNIVERSAL 23] IMPLICIT VisibleString

  with the values of the VisibleString restricted to strings of characters which are the juxtaposition of:
             a)   the six digits YYMMDD where YY is the two low-order digits of the Christian year, MM is the month
                  (counting January as 01), and DD is the day of the month (01 to 31); and
             b)   either:
                  1)   the four digits hhmm where hh is hour (00 to 23) and mm is minutes (00 to 59); or
                  2)   the six digits hhmmss where hh and mm are as in 1) above, and ss is seconds (00 to 59); and
             c)   either:
                  1)   the character Z; or
                  2)   one of the characters + or -, followed by hhmm, where hh is hour and mm is minutes.
  The alternatives in b) above allow varying precisions in the specification of the time.
-/
/-- UTCTime as RFC 5280 4.1.2.5.1 profiles it: years 1950 to 2049, seconds
present and no fractions, and contents that are UTCTime in DER by
`rfc/asn1` (`Asn1Spec.UtcTimeContent`: seconds 00 to 59, X.680 47.3, so a
leap second cannot be written in UTCTime). -/
def UtcOk (d : DateTime) : Prop :=
  1950 ≤ d.year ∧ d.year ≤ 2049 ∧ d.frac = [] ∧
    Asn1Spec.UtcTimeContent (utcContent d) ⟨d.year % 100, d.month, d.day, d.hour, d.minute, d.second⟩

/- RFC text (verbatim):
ITU-T X.680 (02/2021) 46.3:
  46.3       The type is defined, using ASN.1, as follows:
             GeneralizedTime ::= [UNIVERSAL 24] IMPLICIT VisibleString

  with the values of the VisibleString restricted to strings of characters which are either:
           a)   a specification of a calendar date followed by a local time of day, consisting of:
                1)   a string representing the calendar date, as specified in ISO 8601, 4.1.2.2 – Basic format); followed
                     by:
                        NOTE 1 – This specifies a four-digit representation of the year, a two-digit representation of the month and
                        a two-digit representation of the day, without use of separators.
                2) a string representing the time of day to an accuracy of one hour, one minute, one second, or
                fractions of a second (to any degree of accuracy), using either comma or full stop as the decimal sign (as
                specified in ISO 8601, 4.2.2.2 and 4.2.2.3 – Basic format); optionally followed by:
                3)   a decimal fraction of a minute if seconds are omitted, or a decimal fraction of an hour if minutes and
                     seconds are omitted (as specified in ISO 8601, 4.2.2.4); or
                        NOTE 2 – ISO 8601 specifies the use of either a comma or a full stop as the decimal sign. There are no
                        other separators present. It is recommended that in any given ASN.1 specification, either comma or full stop
                        be consistently used as the decimal sign.
           b)   a specification of a calendar date and a UTC time consisting of the characters in a) above followed by an
                upper-case letter Z; or

ITU-T X.690 (02/2021) 11.7:
  11.7      GeneralizedTime
  11.7.1    The encoding shall terminate with a "Z", as described in the Rec. ITU-T X.680 | ISO/IEC 8824-1 clause on
  GeneralizedTime.

  11.7.2    The seconds element shall always be present.
  11.7.3 The fractional-seconds elements, if present, shall omit all trailing zeros; if the elements correspond to 0, they shall
  be wholly omitted, and the decimal point element also shall be omitted.
  Example
  A seconds element of "26.000" shall be represented as "26"; a seconds element of "26.5200" shall be represented as "26.52".
  11.7.4    The decimal point element, if present, shall be the point option ".".
  11.7.5    Midnight (GMT) shall be represented in the form:
            "YYYYMMDD000000Z"
  where "YYYYMMDD" represents the day following the midnight in question.
  Example
  Examples of valid representations:
  "19920521000000Z"
  "19920622123421Z"
  "19920722132100.3Z"

  Examples of invalid representations:
            "19920520240000Z"                    (midnight represented incorrectly)
            "19920622123421.0Z"                  (spurious trailing zeros)
            "19920722132100.30Z"                 (spurious trailing zeros)

RFC 5280 4.1.2.5.2:
4.1.2.5.2.  GeneralizedTime

   The generalized time type, GeneralizedTime, is a standard ASN.1 type
   for variable precision representation of time.  Optionally, the
   GeneralizedTime field can include a representation of the time
   differential between local and Greenwich Mean Time.

   For the purposes of this profile, GeneralizedTime values MUST be
   expressed in Greenwich Mean Time (Zulu) and MUST include seconds
   (i.e., times are YYYYMMDDHHMMSSZ), even where the number of seconds
   is zero.  GeneralizedTime values MUST NOT include fractional seconds.
-/
/-- GeneralizedTime in DER: YYYYMMDDHHMMSS[.f+]Z with the point option "."
and no trailing zeros (X.690 11.7). -/
def genContent (d : DateTime) : Bytes :=
  (digits4 d.year ++ digits2 d.month ++ digits2 d.day ++ digits2 d.hour ++
    digits2 d.minute ++ digits2 d.second ++
    (if d.frac = [] then [] else 46 :: d.frac.map (· + 48)) ++ [90]).map UInt8.ofNat

/- RFC text (verbatim):
ITU-T X.680 (02/2021) 46.3:
  46.3       The type is defined, using ASN.1, as follows:
             GeneralizedTime ::= [UNIVERSAL 24] IMPLICIT VisibleString

  with the values of the VisibleString restricted to strings of characters which are either:
           a)   a specification of a calendar date followed by a local time of day, consisting of:
                1)   a string representing the calendar date, as specified in ISO 8601, 4.1.2.2 – Basic format); followed
                     by:
                        NOTE 1 – This specifies a four-digit representation of the year, a two-digit representation of the month and
                        a two-digit representation of the day, without use of separators.
                2) a string representing the time of day to an accuracy of one hour, one minute, one second, or
                fractions of a second (to any degree of accuracy), using either comma or full stop as the decimal sign (as
                specified in ISO 8601, 4.2.2.2 and 4.2.2.3 – Basic format); optionally followed by:
-/
/-- The asn1 value of a time, for `rfc/asn1`'s GeneralizedTime rules. -/
def DateTime.genTime (d : DateTime) : Asn1Spec.GenTime :=
  ⟨d.year, d.month, d.day, d.hour, d.minute, d.second, d.frac⟩

/-- A calendar date and time of day: a time GeneralizedTime can carry
(`rfc/asn1`'s `GenTimeContent`: a Gregorian date, `Asn1Spec.ValidDate`;
seconds up to 59, or 60 for a leap second at 23:59 on the last day of a
month; fraction digits without trailing zeros, X.690 11.7.3).
Applications may refuse a leap second (`Choice.leapSecond`). -/
def DateTime.Valid (d : DateTime) : Prop :=
  Asn1Spec.GenTimeContent (genContent d) d.genTime

/-! ### DER values (any type) -/

/- RFC text (verbatim):
RFC 5280 4.1:
   The X.509 v3 certificate basic syntax is as follows.  For signature
   calculation, the data that is to be signed is encoded using the ASN.1
   distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
   tag, length, value encoding system for each element.
-/
/-! The encoding tree, its octets and the DER rules of every universal type
are `rfc/asn1`'s: `Node`, `Node.encode`, and `Node.IsDer held`, which holds
when the tree is a DER encoding (`NodeEncodes .der`) whose universal values,
at any depth, have the DER contents of their types (`Node.intrinsic .der`),
the ISO/IEC 2022 strings read with the register `Charsets.Iso2022.held`.
Every typed value in this spec is also required to be such a tree, so these
rules apply to every TLV of a certificate, including open-type (ANY)
contents. -/

/-! ### Typed helpers -/

/- RFC text (verbatim):
ITU-T X.680 (02/2021) 8.4, Table 1:
       UNIVERSAL 16                       Sequence and Sequence-of types

ITU-T X.690 (02/2021) 8.9.1:
  8.9          Encoding of a sequence value
  8.9.1        The encoding of a sequence value shall be constructed.
-/
def seqDer (cs : List Node) : Node := .cons (Tag.univ 16) cs
/- RFC text (verbatim):
ITU-T X.680 (02/2021) 8.4, Table 1:
       UNIVERSAL 17                       Set and Set-of types

ITU-T X.690 (02/2021) 8.11.1:
  8.11         Encoding of a set value
  8.11.1       The encoding of a set value shall be constructed.
-/
def setDer (cs : List Node) : Node := .cons (Tag.univ 17) cs
/- RFC text (verbatim):
ITU-T X.680 (02/2021) 8.4, Table 1:
       UNIVERSAL 2                        Integer type

ITU-T X.690 (02/2021) 8.3.1:
  8.3.1        The encoding of an integer value shall be primitive. The contents octets shall consist of one or more octets.
-/
def intDer (v : Int) : Node := .prim (Tag.univ 2) (intContent v)
/- RFC text (verbatim):
ITU-T X.680 (02/2021) 8.4, Table 1:
       UNIVERSAL 1                        Boolean type

ITU-T X.690 (02/2021) 8.2.1:
  8.2.1        The encoding of a boolean value shall be primitive. The contents octets shall consist of a single octet.
-/
def boolDer (b : Bool) : Node := .prim (Tag.univ 1) (boolContent b)
/- RFC text (verbatim):
ITU-T X.680 (02/2021) 8.4, Table 1:
       UNIVERSAL 6                        Object identifier type

ITU-T X.690 (02/2021) 8.19.1:
  8.19.1      The encoding of an object identifier value shall be primitive.
-/
def oidDer (o : Oid) : Node := .prim (Tag.univ 6) o.content
/- RFC text (verbatim):
ITU-T X.680 (02/2021) 8.4, Table 1:
       UNIVERSAL 4                        Octetstring type

ITU-T X.690 (02/2021) 8.7.2:
  8.7.2     The primitive encoding contains zero, one or more contents octets equal in value to the octets in the data value, in
  the order they appear in the data value, and with the most significant bit of an octet of the data value aligned with the most
  significant bit of an octet of the contents octets.

ITU-T X.690 (02/2021) 10.2:
  10.2        String encoding forms
  For bitstring, octetstring and restricted character string types, the constructed form of encoding shall not be used. (Contrast
  with 8.23.6.)
-/
def octetsDer (b : Bytes) : Node := .prim (Tag.univ 4) b
/- RFC text (verbatim):
ITU-T X.680 (02/2021) 8.4, Table 1:
       UNIVERSAL 3                        Bitstring type

ITU-T X.690 (02/2021) 10.2:
  10.2        String encoding forms
  For bitstring, octetstring and restricted character string types, the constructed form of encoding shall not be used. (Contrast
  with 8.23.6.)
-/
def bitsDer (bs : List Bool) : Node := .prim (Tag.univ 3) (bitContent bs)

/- No RFC rule: maps an absent OPTIONAL component to no encoding -/
def optDer {α : Type} (x : Option α) (f : α → Node) : List Node :=
  match x with
  | some a => [f a]
  | none => []

/-! ## Part 2. Name syntaxes imported by section 4.2.1.6 -/

/- RFC text (verbatim):
RFC 1034 3.5:
The following syntax will result in fewer problems with many
applications that use domain names (e.g., mail, TELNET).

<domain> ::= <subdomain> | " "

<subdomain> ::= <label> | <subdomain> "." <label>

<label> ::= <letter> [ [ <ldh-str> ] <let-dig> ]

<ldh-str> ::= <let-dig-hyp> | <let-dig-hyp> <ldh-str>

<let-dig-hyp> ::= <let-dig> | "-"

<let-dig> ::= <letter> | <digit>

<letter> ::= any one of the 52 alphabetic characters A through Z in
upper case and a through z in lower case

<digit> ::= any one of the ten digits 0 through 9

Note that while upper and lower case letters are allowed in domain
names, no significance is attached to the case.  That is, two names with
the same spelling but different case are to be treated as if identical.

The labels must follow the rules for ARPANET host names.  They must
start with a letter, end with a letter or digit, and have as interior
characters only letters, digits, and hyphen.  There are also some
restrictions on the length.  Labels must be 63 characters or less.

RFC 1123 2.1:
   2.1  Host Names and Numbers

      The syntax of a legal Internet host name was specified in RFC-952
      [DNS:4].  One aspect of host name syntax is hereby changed: the
      restriction on the first character is relaxed to allow either a
      letter or a digit.  Host software MUST support this more liberal
      syntax.

      Host software MUST handle host names of up to 63 characters and
      SHOULD handle host names of up to 255 characters.
-/
/-- RFC 1034 3.5, as changed by RFC 1123 2.1: a label starts and ends with
a letter or digit, has letters, digits and hyphens inside, and is at most
63 characters. -/
def DnsLabel (l : List Nat) : Prop :=
  1 ≤ l.length ∧ l.length ≤ 63 ∧ (∀ c ∈ l, isLdh c) ∧
  (∀ c, l.head? = some c → isLetDig c) ∧ (∀ c, l.getLast? = some c → isLetDig c)

/- RFC text (verbatim):
RFC 1034 3.5:
<domain> ::= <subdomain> | " "

<subdomain> ::= <label> | <subdomain> "." <label>

RFC 1034 3.1:
To simplify implementations, the total number of octets that represent a
domain name (i.e., the sum of all label octets and label lengths) is
limited to 255.
-/
/-- <subdomain> of RFC 1034 3.5: labels joined by dots; the whole name is
at most 255 octets in wire form (RFC 1034 3.1). -/
def DnsSubdomain (s : List Nat) : Prop :=
  ∃ labels : List (List Nat), labels ≠ [] ∧ (∀ l ∈ labels, DnsLabel l) ∧
    s = [46].intercalate labels ∧ (labels.map (fun l => l.length + 1)).sum + 1 ≤ 255

/- RFC text (verbatim):
RFC 1034 3.5:
<domain> ::= <subdomain> | " "

<subdomain> ::= <label> | <subdomain> "." <label>

RFC 5280 4.2.1.6:
   When the subjectAltName extension contains a domain name system
   label, the domain name MUST be stored in the dNSName (an IA5String).
   The name MUST be in the "preferred name syntax", as specified by
   Section 3.5 of [RFC1034] and as modified by Section 2.1 of
   [RFC1123].  Note that while uppercase and lowercase letters are
   allowed in domain names, no significance is attached to the case.  In
   addition, while the string " " is a legal domain name, subjectAltName
   extensions with a dNSName of " " MUST NOT be used.  Finally, the use
   of the DNS representation for Internet mail addresses
   (subscriber.example.com instead of subscriber@example.com) MUST NOT
   be used; such identities are to be encoded as rfc822Name.  Rules for
   encoding internationalized domain names are specified in Section 7.2.
-/
/-- The "preferred name syntax" of RFC 5280 4.2.1.6, specified by RFC 1034
3.5: <domain> ::= <subdomain> | " ". -/
def DnsPreferred (s : List Nat) : Prop := s = [32] ∨ DnsSubdomain s

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
   Finally, the semantics of subject alternative names that include
   wildcard characters (e.g., as a placeholder for a set of names) are
   not addressed by this specification.  Applications with specific
   requirements MAY use such names, but they must define the semantics.
-/
/-- A star may replace a run of characters in a wildcard name. RFC 5280
4.2.1.6 does not impose TLS's whole-leftmost-label convention. This
relation describes possible expansions, not application name matching. -/
inductive StarExpansion : List Nat → List Nat → Prop
  | nil : StarExpansion [] []
  | literal {c : Nat} {ps ns : List Nat} :
      c ≠ 42 → StarExpansion ps ns → StarExpansion (c :: ps) (c :: ns)
  | star {ps ns run : List Nat} :
      StarExpansion ps ns → StarExpansion (42 :: ps) (run ++ ns)

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
   Finally, the semantics of subject alternative names that include
   wildcard characters (e.g., as a placeholder for a set of names) are
   not addressed by this specification.  Applications with specific
   requirements MAY use such names, but they must define the semantics.

RFC 5280 4.2.1.6:
   When the subjectAltName extension contains a domain name system
   label, the domain name MUST be stored in the dNSName (an IA5String).
   The name MUST be in the "preferred name syntax", as specified by
   Section 3.5 of [RFC1034] and as modified by Section 2.1 of
   [RFC1123].  Note that while uppercase and lowercase letters are
   allowed in domain names, no significance is attached to the case.  In
   addition, while the string " " is a legal domain name, subjectAltName
   extensions with a dNSName of " " MUST NOT be used.  Finally, the use
   of the DNS representation for Internet mail addresses
   (subscriber.example.com instead of subscriber@example.com) MUST NOT
   be used; such identities are to be encoded as rfc822Name.  Rules for
   encoding internationalized domain names are specified in Section 7.2.
-/
/-- RFC 5280 4.2.1.6 permits application-defined wildcard names. A star
pattern must have a possible DNS-name expansion; stars may occur in any
label and need not occupy a whole label. Applications may refuse these
names, and their identity-matching semantics remain application-specific. -/
def DnsWildcard (s : List Nat) : Prop :=
  42 ∈ s ∧ ∃ n, StarExpansion s n ∧ DnsSubdomain n

/-! ### RFC 2821 4.1.2 Mailbox (the rfc822Name syntax, RFC 5280 4.2.1.6)

RFC 2821 also says ASCII control characters (0-31, 127) MUST NOT be used in
mailbox names; with that, qtext loses NO-WS-CTL and quoted-pair is a
backslash and one printable character or space (RFC 2822 3.2.2, obs-qp). -/

/- RFC text (verbatim):
RFC 2822 3.2.4:
atext           =       ALPHA / DIGIT / ; Any character except controls,
                        "!" / "#" /     ;  SP, and specials.
                        "$" / "%" /     ;  Used for atoms
                        "&" / "'" /
                        "*" / "+" /
                        "-" / "/" /
                        "=" / "?" /
                        "^" / "_" /
                        "`" / "{" /
                        "|" / "}" /
                        "~"

RFC 2821 4.1.2:
   Systems MUST NOT define mailboxes in such a way as to require the use
   in SMTP of non-ASCII characters (octets with the high order bit set
   to one) or ASCII "control characters" (decimal value 0-31 and 127).
   These characters MUST NOT be used in MAIL or RCPT commands or other
   commands that require mailbox names.
-/
/-- atext (RFC 2822 3.2.4). -/
def isAtext (c : Nat) : Prop :=
  isAlpha c ∨ isDigit c ∨
  c ∈ [33, 35, 36, 37, 38, 39, 42, 43, 45, 47, 61, 63, 94, 95, 96, 123, 124, 125, 126]

/- RFC text (verbatim):
RFC 2821 4.1.2:
      Domain = (sub-domain 1*("." sub-domain)) / address-literal
      sub-domain = Let-dig [Ldh-str]

      address-literal = "[" IPv4-address-literal /
                            IPv6-address-literal /
                            General-address-literal "]"
            ; See section 4.1.3

      Mailbox = Local-part "@" Domain

      Local-part = Dot-string / Quoted-string
            ; MAY be case-sensitive

      Dot-string = Atom *("." Atom)

      Atom = 1*atext

      Quoted-string = DQUOTE *qcontent DQUOTE
-/
def Atom (a : List Nat) : Prop := a ≠ [] ∧ ∀ c ∈ a, isAtext c

/- RFC text (verbatim):
RFC 2821 4.1.2:
      Domain = (sub-domain 1*("." sub-domain)) / address-literal
      sub-domain = Let-dig [Ldh-str]

      address-literal = "[" IPv4-address-literal /
                            IPv6-address-literal /
                            General-address-literal "]"
            ; See section 4.1.3

      Mailbox = Local-part "@" Domain

      Local-part = Dot-string / Quoted-string
            ; MAY be case-sensitive

      Dot-string = Atom *("." Atom)

      Atom = 1*atext

      Quoted-string = DQUOTE *qcontent DQUOTE
-/
def DotString (s : List Nat) : Prop :=
  ∃ atoms : List (List Nat), atoms ≠ [] ∧ (∀ a ∈ atoms, Atom a) ∧ s = [46].intercalate atoms

/- RFC text (verbatim):
RFC 2822 3.2.5:
qtext           =       NO-WS-CTL /     ; Non white space controls

                        %d33 /          ; The rest of the US-ASCII
                        %d35-91 /       ;  characters not including "\"
                        %d93-126        ;  or the quote character

qcontent        =       qtext / quoted-pair

RFC 2822 3.2.1:
NO-WS-CTL       =       %d1-8 /         ; US-ASCII control characters
                        %d11 /          ;  that do not include the
                        %d12 /          ;  carriage return, line feed,
                        %d14-31 /       ;  and white space characters
                        %d127

RFC 2821 4.1.2:
   Systems MUST NOT define mailboxes in such a way as to require the use
   in SMTP of non-ASCII characters (octets with the high order bit set
   to one) or ASCII "control characters" (decimal value 0-31 and 127).
   These characters MUST NOT be used in MAIL or RCPT commands or other
   commands that require mailbox names.
-/
def isQtext (c : Nat) : Prop := c = 33 ∨ (35 ≤ c ∧ c ≤ 91) ∨ (93 ≤ c ∧ c ≤ 126)

/- RFC text (verbatim):
RFC 2822 3.2.2:
quoted-pair     =       ("\" text) / obs-qp

   Where any quoted-pair appears, it is to be interpreted as the text
   character alone.  That is to say, the "\" character that appears as
   part of a quoted-pair is semantically "invisible".

RFC 2822 3.2.1:
text            =       %d1-9 /         ; Characters excluding CR and LF
                        %d11 /
                        %d12 /
                        %d14-127 /
                        obs-text

RFC 2822 4.1:
obs-qp          =       "\" (%d0-127)

RFC 2821 4.1.2:
   Systems MUST NOT define mailboxes in such a way as to require the use
   in SMTP of non-ASCII characters (octets with the high order bit set
   to one) or ASCII "control characters" (decimal value 0-31 and 127).
   These characters MUST NOT be used in MAIL or RCPT commands or other
   commands that require mailbox names.
-/
/-- A run of characters from `ok` and quoted pairs (backslash, then a
character 32..126). -/
inductive Quoted (ok : Nat → Prop) : List Nat → Prop
  | nil : Quoted ok []
  | char {c : Nat} {r : List Nat} : ok c → Quoted ok r → Quoted ok (c :: r)
  /- RFC text (verbatim):
  RFC 2822 3.2.2:
  quoted-pair     =       ("\" text) / obs-qp

     Where any quoted-pair appears, it is to be interpreted as the text
     character alone.  That is to say, the "\" character that appears as
     part of a quoted-pair is semantically "invisible".

  RFC 2822 3.2.1:
  text            =       %d1-9 /         ; Characters excluding CR and LF
                          %d11 /
                          %d12 /
                          %d14-127 /
                          obs-text

  RFC 2821 4.1.2:
     Systems MUST NOT define mailboxes in such a way as to require the use
     in SMTP of non-ASCII characters (octets with the high order bit set
     to one) or ASCII "control characters" (decimal value 0-31 and 127).
     These characters MUST NOT be used in MAIL or RCPT commands or other
     commands that require mailbox names.
  -/
  | pair {c : Nat} {r : List Nat} : 32 ≤ c → c ≤ 126 → Quoted ok r → Quoted ok (92 :: c :: r)

/- RFC text (verbatim):
RFC 2821 4.1.2:
      Domain = (sub-domain 1*("." sub-domain)) / address-literal
      sub-domain = Let-dig [Ldh-str]

      address-literal = "[" IPv4-address-literal /
                            IPv6-address-literal /
                            General-address-literal "]"
            ; See section 4.1.3

      Mailbox = Local-part "@" Domain

      Local-part = Dot-string / Quoted-string
            ; MAY be case-sensitive

      Dot-string = Atom *("." Atom)

      Atom = 1*atext

      Quoted-string = DQUOTE *qcontent DQUOTE

RFC 2822 3.2.5:
qcontent        =       qtext / quoted-pair
-/
def QuotedString (s : List Nat) : Prop := ∃ inner, s = 34 :: inner ++ [34] ∧ Quoted isQtext inner

/- RFC text (verbatim):
RFC 2821 4.1.2:
      Domain = (sub-domain 1*("." sub-domain)) / address-literal
      sub-domain = Let-dig [Ldh-str]

      address-literal = "[" IPv4-address-literal /
                            IPv6-address-literal /
                            General-address-literal "]"
            ; See section 4.1.3

      Mailbox = Local-part "@" Domain

      Local-part = Dot-string / Quoted-string
            ; MAY be case-sensitive

      Dot-string = Atom *("." Atom)

      Atom = 1*atext

      Quoted-string = DQUOTE *qcontent DQUOTE
-/
def LocalPart (s : List Nat) : Prop := DotString s ∨ QuotedString s

/- RFC text (verbatim):
RFC 2821 4.1.2:
      Domain = (sub-domain 1*("." sub-domain)) / address-literal
      sub-domain = Let-dig [Ldh-str]

      address-literal = "[" IPv4-address-literal /
                            IPv6-address-literal /
                            General-address-literal "]"
            ; See section 4.1.3

      Mailbox = Local-part "@" Domain

      Local-part = Dot-string / Quoted-string
            ; MAY be case-sensitive

      Dot-string = Atom *("." Atom)

      Atom = 1*atext

      Quoted-string = DQUOTE *qcontent DQUOTE

RFC 2821 4.1.3:
      Let-dig = ALPHA / DIGIT
      Ldh-str = *( ALPHA / DIGIT / "-" ) Let-dig

RFC 2821 4.1.2:
   To promote interoperability and consistent with long-standing
   guidance about conservative use of the DNS in naming and applications
   (e.g., see section 2.3.1 of the base DNS document, RFC1035 [22]),
   characters outside the set of alphas, digits, and hyphen MUST NOT
   appear in domain name labels for SMTP clients or servers.  In
   particular, the underscore character is not permitted.  SMTP servers
   that receive a command in which invalid character codes have been
   employed, and for which there are no other reasons for rejection,
   MUST reject that command with a 501 response.
-/
/-- sub-domain = Let-dig [Ldh-str] (RFC 2821 4.1.2, 4.1.3). -/
def SubDomain (s : List Nat) : Prop :=
  s ≠ [] ∧ (∀ c ∈ s, isLdh c) ∧ (∀ c, s.head? = some c → isLetDig c) ∧
  (∀ c, s.getLast? = some c → isLetDig c)

/- RFC text (verbatim):
RFC 2821 4.1.3:
      Snum = 1*3DIGIT  ; representing a decimal integer
            ; value in the range 0 through 255
-/
/-- Snum = 1*3DIGIT, value 0..255 (RFC 2821 4.1.3). -/
def Snum (s : List Nat) : Prop := 1 ≤ s.length ∧ s.length ≤ 3 ∧ (∀ c ∈ s, isDigit c) ∧ decValue s ≤ 255

/- RFC text (verbatim):
RFC 2821 4.1.3:
      IPv4-address-literal = Snum 3("." Snum)

RFC 2821 4.1.3:
      Snum = 1*3DIGIT  ; representing a decimal integer
            ; value in the range 0 through 255
-/
def IPv4AddressLiteral (s : List Nat) : Prop :=
  ∃ a b c d, Snum a ∧ Snum b ∧ Snum c ∧ Snum d ∧ s = a ++ [46] ++ b ++ [46] ++ c ++ [46] ++ d

/- RFC text (verbatim):
RFC 2821 4.1.3:
      IPv6-hex  = 1*4HEXDIG

RFC 3986 3.2.2:
      h16         = 1*4HEXDIG
                  ; 16 bits of address represented in hexadecimal
-/
def H16 (g : List Nat) : Prop := 1 ≤ g.length ∧ g.length ≤ 4 ∧ ∀ c ∈ g, isHexDig c

/- No RFC rule: joins hexadecimal groups with colons, as RFC 2821 4.1.3 and RFC 3986 3.2.2 write them -/
/-- `s` is the groups `gs` joined by colons. -/
def HexGroups (s : List Nat) (gs : List (List Nat)) : Prop :=
  (∀ g ∈ gs, H16 g) ∧ s = [58].intercalate gs

/- RFC text (verbatim):
RFC 2821 4.1.3:
      IPv6-addr = IPv6-full / IPv6-comp / IPv6v4-full / IPv6v4-comp
      IPv6-hex  = 1*4HEXDIG
      IPv6-full = IPv6-hex 7(":" IPv6-hex)
      IPv6-comp = [IPv6-hex *5(":" IPv6-hex)] "::" [IPv6-hex *5(":"
                 IPv6-hex)]
            ; The "::" represents at least 2 16-bit groups of zeros
            ; No more than 6 groups in addition to the "::" may be
            ; present
      IPv6v4-full = IPv6-hex 5(":" IPv6-hex) ":" IPv4-address-literal
      IPv6v4-comp = [IPv6-hex *3(":" IPv6-hex)] "::"
                   [IPv6-hex *3(":" IPv6-hex) ":"] IPv4-address-literal
            ; The "::" represents at least 2 16-bit groups of zeros
            ; No more than 4 groups in addition to the "::" and
            ; IPv4-address-literal may be present
-/
/-- IPv6-addr of RFC 2821 4.1.3. -/
def IPv6Addr2821 (s : List Nat) : Prop :=
  (∃ gs, gs.length = 8 ∧ HexGroups s gs) ∨
  (∃ a b ga gb, s = a ++ [58, 58] ++ b ∧ HexGroups a ga ∧ HexGroups b gb ∧
     ga.length ≤ 6 ∧ gb.length ≤ 6 ∧ ga.length + gb.length ≤ 6) ∨
  (∃ a v4 gs, s = a ++ [58] ++ v4 ∧ gs.length = 6 ∧ HexGroups a gs ∧ IPv4AddressLiteral v4) ∨
  (∃ a b v4 ga gb, s = a ++ [58, 58] ++ b ++ v4 ∧ HexGroups a ga ∧
     ((gb = [] ∧ b = []) ∨ (gb ≠ [] ∧ ∃ b', b = b' ++ [58] ∧ HexGroups b' gb)) ∧
     ga.length ≤ 4 ∧ gb.length ≤ 4 ∧ ga.length + gb.length ≤ 4 ∧ IPv4AddressLiteral v4)

/- RFC text (verbatim):
RFC 2821 4.1.3:
      Ldh-str = *( ALPHA / DIGIT / "-" ) Let-dig
-/
/-- Ldh-str = *( ALPHA / DIGIT / "-" ) Let-dig -/
def LdhStr (s : List Nat) : Prop :=
  s ≠ [] ∧ (∀ c ∈ s, isLdh c) ∧ (∀ c, s.getLast? = some c → isLetDig c)

/- RFC text (verbatim):
RFC 2822 3.4.1:
domain-literal  =       [CFWS] "[" *([FWS] dcontent) [FWS] "]" [CFWS]

dcontent        =       dtext / quoted-pair

dtext           =       NO-WS-CTL /     ; Non white space controls

                        %d33-90 /       ; The rest of the US-ASCII
                        %d94-126        ;  characters not including "[",
                                        ;  "]", or "\"

RFC 2821 4.1.2:
   Systems MUST NOT define mailboxes in such a way as to require the use
   in SMTP of non-ASCII characters (octets with the high order bit set
   to one) or ASCII "control characters" (decimal value 0-31 and 127).
   These characters MUST NOT be used in MAIL or RCPT commands or other
   commands that require mailbox names.
-/
/-- dtext without controls (RFC 2822 3.4.1, with the RFC 2821 rule). -/
def isDtext (c : Nat) : Prop := (33 ≤ c ∧ c ≤ 90) ∨ (94 ≤ c ∧ c ≤ 126)

/- RFC text (verbatim):
RFC 2821 4.1.2:
      address-literal = "[" IPv4-address-literal /
                            IPv6-address-literal /
                            General-address-literal "]"
            ; See section 4.1.3

RFC 2821 4.1.3:
   Specifically:

      IPv4-address-literal = Snum 3("." Snum)
      IPv6-address-literal = "IPv6:" IPv6-addr
      General-address-literal = Standardized-tag ":" 1*dcontent
      Standardized-tag = Ldh-str
            ; MUST be specified in a standards-track RFC
            ; and registered with IANA

      Snum = 1*3DIGIT  ; representing a decimal integer
            ; value in the range 0 through 255
      Let-dig = ALPHA / DIGIT
      Ldh-str = *( ALPHA / DIGIT / "-" ) Let-dig

      IPv6-addr = IPv6-full / IPv6-comp / IPv6v4-full / IPv6v4-comp
      IPv6-hex  = 1*4HEXDIG
      IPv6-full = IPv6-hex 7(":" IPv6-hex)
      IPv6-comp = [IPv6-hex *5(":" IPv6-hex)] "::" [IPv6-hex *5(":"
                 IPv6-hex)]
            ; The "::" represents at least 2 16-bit groups of zeros
            ; No more than 6 groups in addition to the "::" may be
            ; present
      IPv6v4-full = IPv6-hex 5(":" IPv6-hex) ":" IPv4-address-literal
      IPv6v4-comp = [IPv6-hex *3(":" IPv6-hex)] "::"
                   [IPv6-hex *3(":" IPv6-hex) ":"] IPv4-address-literal
            ; The "::" represents at least 2 16-bit groups of zeros
            ; No more than 4 groups in addition to the "::" and
            ; IPv4-address-literal may be present

RFC 2822 3.4.1:
dcontent        =       dtext / quoted-pair

dtext           =       NO-WS-CTL /     ; Non white space controls

                        %d33-90 /       ; The rest of the US-ASCII
                        %d94-126        ;  characters not including "[",
                                        ;  "]", or "\"
-/
def AddressLiteral (s : List Nat) : Prop :=
  IPv4AddressLiteral s ∨
  (∃ tag a, s = tag ++ a ∧ CiEq tag [73, 80, 118, 54, 58] ∧ IPv6Addr2821 a) ∨
  (∃ tag d, s = tag ++ [58] ++ d ∧ LdhStr tag ∧ ¬ CiEq tag [73, 80, 118, 54] ∧
    d ≠ [] ∧ Quoted isDtext d)

/- RFC text (verbatim):
RFC 2821 4.1.2:
      Domain = (sub-domain 1*("." sub-domain)) / address-literal
      sub-domain = Let-dig [Ldh-str]

      address-literal = "[" IPv4-address-literal /
                            IPv6-address-literal /
                            General-address-literal "]"
            ; See section 4.1.3

RFC 2821 4.1.2:
   To promote interoperability and consistent with long-standing
   guidance about conservative use of the DNS in naming and applications
   (e.g., see section 2.3.1 of the base DNS document, RFC1035 [22]),
   characters outside the set of alphas, digits, and hyphen MUST NOT
   appear in domain name labels for SMTP clients or servers.  In
   particular, the underscore character is not permitted.  SMTP servers
   that receive a command in which invalid character codes have been
   employed, and for which there are no other reasons for rejection,
   MUST reject that command with a 501 response.
-/
/-- Domain = (sub-domain 1*("." sub-domain)) / address-literal -/
def MailDomain (s : List Nat) : Prop :=
  (∃ subs : List (List Nat), 2 ≤ subs.length ∧ (∀ x ∈ subs, SubDomain x) ∧ s = [46].intercalate subs) ∨
  (∃ lit, s = 91 :: lit ++ [93] ∧ AddressLiteral lit)

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
   When the subjectAltName extension contains an Internet mail address,
   the address MUST be stored in the rfc822Name.  The format of an
   rfc822Name is a "Mailbox" as defined in Section 4.1.2 of [RFC2821].
   A Mailbox has the form "Local-part@Domain".  Note that a Mailbox has
   no phrase (such as a common name) before it, has no comment (text
   surrounded in parentheses) after it, and is not surrounded by "<" and
   ">".  Rules for encoding Internet mail addresses that include
   internationalized domain names are specified in Section 7.5.

RFC 2821 4.1.2:
      Domain = (sub-domain 1*("." sub-domain)) / address-literal
      sub-domain = Let-dig [Ldh-str]

      address-literal = "[" IPv4-address-literal /
                            IPv6-address-literal /
                            General-address-literal "]"
            ; See section 4.1.3

      Mailbox = Local-part "@" Domain

      Local-part = Dot-string / Quoted-string
            ; MAY be case-sensitive

      Dot-string = Atom *("." Atom)

      Atom = 1*atext

      Quoted-string = DQUOTE *qcontent DQUOTE

RFC 2821 4.1.2:
   Systems MUST NOT define mailboxes in such a way as to require the use
   in SMTP of non-ASCII characters (octets with the high order bit set
   to one) or ASCII "control characters" (decimal value 0-31 and 127).
   These characters MUST NOT be used in MAIL or RCPT commands or other
   commands that require mailbox names.
-/
/-- Mailbox = Local-part "@" Domain -/
def Mailbox (s : List Nat) : Prop := ∃ lp d, s = lp ++ [64] ++ d ∧ LocalPart lp ∧ MailDomain d

/-! ### RFC 3986 URI (the uniformResourceIdentifier syntax, RFC 5280 4.2.1.6) -/

/- RFC text (verbatim):
RFC 3986 2.3:
2.3.  Unreserved Characters

   Characters that are allowed in a URI but do not have a reserved
   purpose are called unreserved.  These include uppercase and lowercase
   letters, decimal digits, hyphen, period, underscore, and tilde.

      unreserved  = ALPHA / DIGIT / "-" / "." / "_" / "~"
-/
def isUnreserved (c : Nat) : Prop := isAlpha c ∨ isDigit c ∨ c ∈ [45, 46, 95, 126]
/- RFC text (verbatim):
RFC 3986 2.2:
2.2.  Reserved Characters

   URIs include components and subcomponents that are delimited by
   characters in the "reserved" set.  These characters are called
   "reserved" because they may (or may not) be defined as delimiters by
   the generic syntax, by each scheme-specific syntax, or by the
   implementation-specific syntax of a URI's dereferencing algorithm.
   If data for a URI component would conflict with a reserved
   character's purpose as a delimiter, then the conflicting data must be
   percent-encoded before the URI is formed.
      reserved    = gen-delims / sub-delims

      gen-delims  = ":" / "/" / "?" / "#" / "[" / "]" / "@"

      sub-delims  = "!" / "$" / "&" / "'" / "(" / ")"
                  / "*" / "+" / "," / ";" / "="
-/
def isSubDelim (c : Nat) : Prop := c ∈ [33, 36, 38, 39, 40, 41, 42, 43, 44, 59, 61]

/- RFC text (verbatim):
RFC 3986 2.2:
2.2.  Reserved Characters

   URIs include components and subcomponents that are delimited by
   characters in the "reserved" set.  These characters are called
   "reserved" because they may (or may not) be defined as delimiters by
   the generic syntax, by each scheme-specific syntax, or by the
   implementation-specific syntax of a URI's dereferencing algorithm.
   If data for a URI component would conflict with a reserved
   character's purpose as a delimiter, then the conflicting data must be
   percent-encoded before the URI is formed.
      reserved    = gen-delims / sub-delims

      gen-delims  = ":" / "/" / "?" / "#" / "[" / "]" / "@"

      sub-delims  = "!" / "$" / "&" / "'" / "(" / ")"
                  / "*" / "+" / "," / ";" / "="
-/
/-- RFC 3986 2.2: reserved = gen-delims / sub-delims -/
def isReserved (c : Nat) : Prop := c ∈ [58, 47, 63, 35, 91, 93, 64] ∨ isSubDelim c

/- No RFC rule: value of a hexadecimal digit -/
def hexVal (c : Nat) : Nat := if isDigit c then c - 48 else if isUpper c then c - 55 else c - 87

/- RFC text (verbatim):
RFC 4516 2.1:
2.1.  Percent-Encoding

   A generated LDAP URL MUST consist only of the restricted set of
   characters included in one of the following three productions defined
   in [RFC3986]:

         <reserved>
         <unreserved>
         <pct-encoded>

   Implementations SHOULD accept other valid UTF-8 strings [RFC3629] as
   input.  An octet MUST be encoded using the percent-encoding mechanism
   described in section 2.1 of [RFC3986] in any of these situations:

      The octet is not in the reserved set defined in section 2.2 of
      [RFC3986] or in the unreserved set defined in section 2.3 of
      [RFC3986].

      It is the single Reserved character '?' and occurs inside a <dn>,
      <filter>, or other element of an LDAP URL.

      It is a comma character ',' that occurs inside an <exvalue>.

   Note that before the percent-encoding mechanism is applied, the
   extensions component of the LDAP URL may contain one or more null
   (zero) bytes.  No other component may.

RFC 3986 2.1:
2.1.  Percent-Encoding

   A percent-encoding mechanism is used to represent a data octet in a
   component when that octet's corresponding character is outside the
   allowed set or is being used as a delimiter of, or within, the
   component.  A percent-encoded octet is encoded as a character
   triplet, consisting of the percent character "%" followed by the two
   hexadecimal digits representing that octet's numeric value.  For
   example, "%20" is the percent-encoding for the binary octet
   "00100000" (ABNF: %x20), which in US-ASCII corresponds to the space
   character (SP).  Section 2.4 describes when percent-encoding and
   decoding is applied.

      pct-encoded = "%" HEXDIG HEXDIG

   The uppercase hexadecimal digits 'A' through 'F' are equivalent to
   the lowercase digits 'a' through 'f', respectively.  If two URIs
   differ only in the case of hexadecimal digits used in percent-encoded
   octets, they are equivalent.  For consistency, URI producers and
   normalizers should use uppercase hexadecimal digits for all percent-
   encodings.
-/
/-- RFC 4516 2.1: "A generated LDAP URL MUST consist only of the restricted
set of characters included in one of the following three productions
defined in [RFC3986]: <reserved> <unreserved> <pct-encoded>". `raw`
percent-decodes to the octets `dec`. -/
inductive PctDecode : List Nat → List Nat → Prop
  | nil : PctDecode [] []
  /- RFC text (verbatim):
  RFC 4516 2.1:
     A generated LDAP URL MUST consist only of the restricted set of
     characters included in one of the following three productions defined
     in [RFC3986]:

           <reserved>
           <unreserved>
           <pct-encoded>

  RFC 3986 2.2:
        reserved    = gen-delims / sub-delims

        gen-delims  = ":" / "/" / "?" / "#" / "[" / "]" / "@"

        sub-delims  = "!" / "$" / "&" / "'" / "(" / ")"
                    / "*" / "+" / "," / ";" / "="

  RFC 3986 2.3:
        unreserved  = ALPHA / DIGIT / "-" / "." / "_" / "~"
  -/
  | char {c : Nat} {r d : List Nat} :
      (isUnreserved c ∨ isReserved c) → PctDecode r d → PctDecode (c :: r) (c :: d)
  /- RFC text (verbatim):
  RFC 3986 2.1:
     A percent-encoding mechanism is used to represent a data octet in a
     component when that octet's corresponding character is outside the
     allowed set or is being used as a delimiter of, or within, the
     component.  A percent-encoded octet is encoded as a character
     triplet, consisting of the percent character "%" followed by the two
     hexadecimal digits representing that octet's numeric value.  For
     example, "%20" is the percent-encoding for the binary octet
     "00100000" (ABNF: %x20), which in US-ASCII corresponds to the space
     character (SP).  Section 2.4 describes when percent-encoding and
     decoding is applied.

        pct-encoded = "%" HEXDIG HEXDIG

     The uppercase hexadecimal digits 'A' through 'F' are equivalent to
     the lowercase digits 'a' through 'f', respectively.  If two URIs
     differ only in the case of hexadecimal digits used in percent-encoded
     octets, they are equivalent.  For consistency, URI producers and
     normalizers should use uppercase hexadecimal digits for all percent-
     encodings.
  -/
  | pct {h1 h2 : Nat} {r d : List Nat} :
      isHexDig h1 → isHexDig h2 → PctDecode r d → PctDecode (37 :: h1 :: h2 :: r) ((hexVal h1 * 16 + hexVal h2) :: d)

/- RFC text (verbatim):
RFC 3986 2.1:
2.1.  Percent-Encoding

   A percent-encoding mechanism is used to represent a data octet in a
   component when that octet's corresponding character is outside the
   allowed set or is being used as a delimiter of, or within, the
   component.  A percent-encoded octet is encoded as a character
   triplet, consisting of the percent character "%" followed by the two
   hexadecimal digits representing that octet's numeric value.  For
   example, "%20" is the percent-encoding for the binary octet
   "00100000" (ABNF: %x20), which in US-ASCII corresponds to the space
   character (SP).  Section 2.4 describes when percent-encoding and
   decoding is applied.

      pct-encoded = "%" HEXDIG HEXDIG

   The uppercase hexadecimal digits 'A' through 'F' are equivalent to
   the lowercase digits 'a' through 'f', respectively.  If two URIs
   differ only in the case of hexadecimal digits used in percent-encoded
   octets, they are equivalent.  For consistency, URI producers and
   normalizers should use uppercase hexadecimal digits for all percent-
   encodings.
-/
/-- *( ok / pct-encoded ) -/
inductive PctRun (ok : Nat → Prop) : List Nat → Prop
  | nil : PctRun ok []
  | char {c : Nat} {r : List Nat} : ok c → PctRun ok r → PctRun ok (c :: r)
  /- RFC text (verbatim):
  RFC 3986 2.1:
        pct-encoded = "%" HEXDIG HEXDIG

     The uppercase hexadecimal digits 'A' through 'F' are equivalent to
     the lowercase digits 'a' through 'f', respectively.  If two URIs
     differ only in the case of hexadecimal digits used in percent-encoded
     octets, they are equivalent.  For consistency, URI producers and
     normalizers should use uppercase hexadecimal digits for all percent-
     encodings.
  -/
  | pct {h1 h2 : Nat} {r : List Nat} : isHexDig h1 → isHexDig h2 → PctRun ok r → PctRun ok (37 :: h1 :: h2 :: r)

/- RFC text (verbatim):
RFC 3986 3.3:
      pchar         = unreserved / pct-encoded / sub-delims / ":" / "@"
-/
def isPcharPlain (c : Nat) : Prop := isUnreserved c ∨ isSubDelim c ∨ c = 58 ∨ c = 64

/- RFC text (verbatim):
RFC 3986 3.3:
      segment       = *pchar
      segment-nz    = 1*pchar
      segment-nz-nc = 1*( unreserved / pct-encoded / sub-delims / "@" )
                    ; non-zero-length segment without any colon ":"

      pchar         = unreserved / pct-encoded / sub-delims / ":" / "@"
-/
def Segment (s : List Nat) : Prop := PctRun isPcharPlain s
/- RFC text (verbatim):
RFC 3986 3.3:
      segment       = *pchar
      segment-nz    = 1*pchar
      segment-nz-nc = 1*( unreserved / pct-encoded / sub-delims / "@" )
                    ; non-zero-length segment without any colon ":"

      pchar         = unreserved / pct-encoded / sub-delims / ":" / "@"
-/
def SegmentNz (s : List Nat) : Prop := s ≠ [] ∧ Segment s

/- No RFC rule: writes each segment after a slash -/
def slashSegments (segs : List (List Nat)) : List Nat := segs.flatMap (fun g => 47 :: g)

/- RFC text (verbatim):
RFC 3986 3.3:
3.3.  Path

   The path component contains data, usually organized in hierarchical
   form, that, along with data in the non-hierarchical query component
   (Section 3.4), serves to identify a resource within the scope of the
   URI's scheme and naming authority (if any).  The path is terminated
   by the first question mark ("?") or number sign ("#") character, or
   by the end of the URI.

   If a URI contains an authority component, then the path component
   must either be empty or begin with a slash ("/") character.  If a URI
   does not contain an authority component, then the path cannot begin
   with two slash characters ("//").  In addition, a URI reference
   (Section 4.1) may be a relative-path reference, in which case the
   first path segment cannot contain a colon (":") character.  The ABNF
   requires five separate rules to disambiguate these cases, only one of
   which will match the path substring within a given URI reference.  We
   use the generic term "path component" to describe the URI substring
   matched by the parser to one of these rules.

      path          = path-abempty    ; begins with "/" or is empty
                    / path-absolute   ; begins with "/" but not "//"
                    / path-noscheme   ; begins with a non-colon segment
                    / path-rootless   ; begins with a segment
                    / path-empty      ; zero characters

      path-abempty  = *( "/" segment )
      path-absolute = "/" [ segment-nz *( "/" segment ) ]
      path-noscheme = segment-nz-nc *( "/" segment )
      path-rootless = segment-nz *( "/" segment )
      path-empty    = 0<pchar>
      segment       = *pchar
      segment-nz    = 1*pchar
      segment-nz-nc = 1*( unreserved / pct-encoded / sub-delims / "@" )
                    ; non-zero-length segment without any colon ":"

      pchar         = unreserved / pct-encoded / sub-delims / ":" / "@"
-/
def PathAbempty (s : List Nat) : Prop := ∃ segs, (∀ g ∈ segs, Segment g) ∧ s = slashSegments segs

/- RFC text (verbatim):
RFC 3986 3.3:
3.3.  Path

   The path component contains data, usually organized in hierarchical
   form, that, along with data in the non-hierarchical query component
   (Section 3.4), serves to identify a resource within the scope of the
   URI's scheme and naming authority (if any).  The path is terminated
   by the first question mark ("?") or number sign ("#") character, or
   by the end of the URI.

   If a URI contains an authority component, then the path component
   must either be empty or begin with a slash ("/") character.  If a URI
   does not contain an authority component, then the path cannot begin
   with two slash characters ("//").  In addition, a URI reference
   (Section 4.1) may be a relative-path reference, in which case the
   first path segment cannot contain a colon (":") character.  The ABNF
   requires five separate rules to disambiguate these cases, only one of
   which will match the path substring within a given URI reference.  We
   use the generic term "path component" to describe the URI substring
   matched by the parser to one of these rules.

      path          = path-abempty    ; begins with "/" or is empty
                    / path-absolute   ; begins with "/" but not "//"
                    / path-noscheme   ; begins with a non-colon segment
                    / path-rootless   ; begins with a segment
                    / path-empty      ; zero characters

      path-abempty  = *( "/" segment )
      path-absolute = "/" [ segment-nz *( "/" segment ) ]
      path-noscheme = segment-nz-nc *( "/" segment )
      path-rootless = segment-nz *( "/" segment )
      path-empty    = 0<pchar>
      segment       = *pchar
      segment-nz    = 1*pchar
      segment-nz-nc = 1*( unreserved / pct-encoded / sub-delims / "@" )
                    ; non-zero-length segment without any colon ":"

      pchar         = unreserved / pct-encoded / sub-delims / ":" / "@"
-/
def PathAbsolute (s : List Nat) : Prop :=
  s = [47] ∨ ∃ first segs, SegmentNz first ∧ (∀ g ∈ segs, Segment g) ∧ s = 47 :: first ++ slashSegments segs

/- RFC text (verbatim):
RFC 3986 3.3:
3.3.  Path

   The path component contains data, usually organized in hierarchical
   form, that, along with data in the non-hierarchical query component
   (Section 3.4), serves to identify a resource within the scope of the
   URI's scheme and naming authority (if any).  The path is terminated
   by the first question mark ("?") or number sign ("#") character, or
   by the end of the URI.

   If a URI contains an authority component, then the path component
   must either be empty or begin with a slash ("/") character.  If a URI
   does not contain an authority component, then the path cannot begin
   with two slash characters ("//").  In addition, a URI reference
   (Section 4.1) may be a relative-path reference, in which case the
   first path segment cannot contain a colon (":") character.  The ABNF
   requires five separate rules to disambiguate these cases, only one of
   which will match the path substring within a given URI reference.  We
   use the generic term "path component" to describe the URI substring
   matched by the parser to one of these rules.

      path          = path-abempty    ; begins with "/" or is empty
                    / path-absolute   ; begins with "/" but not "//"
                    / path-noscheme   ; begins with a non-colon segment
                    / path-rootless   ; begins with a segment
                    / path-empty      ; zero characters

      path-abempty  = *( "/" segment )
      path-absolute = "/" [ segment-nz *( "/" segment ) ]
      path-noscheme = segment-nz-nc *( "/" segment )
      path-rootless = segment-nz *( "/" segment )
      path-empty    = 0<pchar>
      segment       = *pchar
      segment-nz    = 1*pchar
      segment-nz-nc = 1*( unreserved / pct-encoded / sub-delims / "@" )
                    ; non-zero-length segment without any colon ":"

      pchar         = unreserved / pct-encoded / sub-delims / ":" / "@"
-/
def PathRootless (s : List Nat) : Prop :=
  ∃ first segs, SegmentNz first ∧ (∀ g ∈ segs, Segment g) ∧ s = first ++ slashSegments segs

/- RFC text (verbatim):
RFC 3986 3.1:
3.1.  Scheme

   Each URI begins with a scheme name that refers to a specification for
   assigning identifiers within that scheme.  As such, the URI syntax is
   a federated and extensible naming system wherein each scheme's
   specification may further restrict the syntax and semantics of
   identifiers using that scheme.

   Scheme names consist of a sequence of characters beginning with a
   letter and followed by any combination of letters, digits, plus
   ("+"), period ("."), or hyphen ("-").  Although schemes are case-
   insensitive, the canonical form is lowercase and documents that
   specify schemes must do so with lowercase letters.  An implementation
   should accept uppercase letters as equivalent to lowercase in scheme
   names (e.g., allow "HTTP" as well as "http") for the sake of
   robustness but should only produce lowercase scheme names for
   consistency.

      scheme      = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )
-/
def Scheme (s : List Nat) : Prop :=
  ∃ c r, s = c :: r ∧ isAlpha c ∧ ∀ x ∈ r, isAlpha x ∨ isDigit x ∨ x ∈ [43, 45, 46]

/- RFC text (verbatim):
RFC 3986 3.2.2:
   A host identified by an IPv4 literal address is represented in
   dotted-decimal notation (a sequence of four decimal numbers in the
   range 0 to 255, separated by "."), as described in [RFC1123] by
   reference to [RFC0952].  Note that other forms of dotted notation may
   be interpreted on some platforms, as described in Section 7.4, but
   only the dotted-decimal form of four octets is allowed by this
   grammar.

      IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet

      dec-octet   = DIGIT                 ; 0-9
                  / %x31-39 DIGIT         ; 10-99
                  / "1" 2DIGIT            ; 100-199
                  / "2" %x30-34 DIGIT     ; 200-249
                  / "25" %x30-35          ; 250-255
-/
/-- dec-octet: 0..255 without leading zeros. -/
def DecOctet (s : List Nat) : Prop :=
  Snum s ∧ (s.length = 1 ∨ ∀ c, s.head? = some c → c ≠ 48)

/- RFC text (verbatim):
RFC 3986 3.2.2:
   A host identified by an IPv4 literal address is represented in
   dotted-decimal notation (a sequence of four decimal numbers in the
   range 0 to 255, separated by "."), as described in [RFC1123] by
   reference to [RFC0952].  Note that other forms of dotted notation may
   be interpreted on some platforms, as described in Section 7.4, but
   only the dotted-decimal form of four octets is allowed by this
   grammar.

      IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet

      dec-octet   = DIGIT                 ; 0-9
                  / %x31-39 DIGIT         ; 10-99
                  / "1" 2DIGIT            ; 100-199
                  / "2" %x30-34 DIGIT     ; 200-249
                  / "25" %x30-35          ; 250-255
-/
def IPv4address (s : List Nat) : Prop :=
  ∃ a b c d, DecOctet a ∧ DecOctet b ∧ DecOctet c ∧ DecOctet d ∧ s = a ++ [46] ++ b ++ [46] ++ c ++ [46] ++ d

/- RFC text (verbatim):
RFC 3986 3.2.2:
   A host identified by an IPv6 literal address is represented inside
   the square brackets without a preceding version flag.  The ABNF
   provided here is a translation of the text definition of an IPv6
   literal address provided in [RFC3513].  This syntax does not support
   IPv6 scoped addressing zone identifiers.

   A 128-bit IPv6 address is divided into eight 16-bit pieces.  Each
   piece is represented numerically in case-insensitive hexadecimal,
   using one to four hexadecimal digits (leading zeroes are permitted).
   The eight encoded pieces are given most-significant first, separated
   by colon characters.  Optionally, the least-significant two pieces
   may instead be represented in IPv4 address textual format.  A
   sequence of one or more consecutive zero-valued 16-bit pieces within
   the address may be elided, omitting all their digits and leaving
   exactly two consecutive colons in their place to mark the elision.

      IPv6address =                            6( h16 ":" ) ls32
                  /                       "::" 5( h16 ":" ) ls32
                  / [               h16 ] "::" 4( h16 ":" ) ls32
                  / [ *1( h16 ":" ) h16 ] "::" 3( h16 ":" ) ls32
                  / [ *2( h16 ":" ) h16 ] "::" 2( h16 ":" ) ls32
                  / [ *3( h16 ":" ) h16 ] "::"    h16 ":"   ls32
                  / [ *4( h16 ":" ) h16 ] "::"              ls32
                  / [ *5( h16 ":" ) h16 ] "::"              h16
                  / [ *6( h16 ":" ) h16 ] "::"

      ls32        = ( h16 ":" h16 ) / IPv4address
                  ; least-significant 32 bits of address

      h16         = 1*4HEXDIG
                  ; 16 bits of address represented in hexadecimal
-/
/-- The part of an IPv6address after "::" (or the whole address without
one): nothing, h16 groups, or h16 groups ending in an IPv4address, which
counts as two groups. `n` is the group count. -/
def V6Tail (s : List Nat) (n : Nat) : Prop :=
  (s = [] ∧ n = 0) ∨
  (∃ gs, gs ≠ [] ∧ HexGroups s gs ∧ n = gs.length) ∨
  (∃ v4, IPv4address v4 ∧ s = v4 ∧ n = 2) ∨
  (∃ a gs v4, gs ≠ [] ∧ HexGroups a gs ∧ IPv4address v4 ∧ s = a ++ [58] ++ v4 ∧ n = gs.length + 2)

/- RFC text (verbatim):
RFC 3986 3.2.2:
   A host identified by an IPv6 literal address is represented inside
   the square brackets without a preceding version flag.  The ABNF
   provided here is a translation of the text definition of an IPv6
   literal address provided in [RFC3513].  This syntax does not support
   IPv6 scoped addressing zone identifiers.

   A 128-bit IPv6 address is divided into eight 16-bit pieces.  Each
   piece is represented numerically in case-insensitive hexadecimal,
   using one to four hexadecimal digits (leading zeroes are permitted).
   The eight encoded pieces are given most-significant first, separated
   by colon characters.  Optionally, the least-significant two pieces
   may instead be represented in IPv4 address textual format.  A
   sequence of one or more consecutive zero-valued 16-bit pieces within
   the address may be elided, omitting all their digits and leaving
   exactly two consecutive colons in their place to mark the elision.

      IPv6address =                            6( h16 ":" ) ls32
                  /                       "::" 5( h16 ":" ) ls32
                  / [               h16 ] "::" 4( h16 ":" ) ls32
                  / [ *1( h16 ":" ) h16 ] "::" 3( h16 ":" ) ls32
                  / [ *2( h16 ":" ) h16 ] "::" 2( h16 ":" ) ls32
                  / [ *3( h16 ":" ) h16 ] "::"    h16 ":"   ls32
                  / [ *4( h16 ":" ) h16 ] "::"              ls32
                  / [ *5( h16 ":" ) h16 ] "::"              h16
                  / [ *6( h16 ":" ) h16 ] "::"

      ls32        = ( h16 ":" h16 ) / IPv4address
                  ; least-significant 32 bits of address

      h16         = 1*4HEXDIG
                  ; 16 bits of address represented in hexadecimal
-/
/-- IPv6address of RFC 3986 3.2.2: its nine alternatives say exactly that
there are eight groups without "::", or at most seven with one "::", where
a trailing IPv4address counts as two groups and follows the "::" if any. -/
def IPv6address (s : List Nat) : Prop :=
  (s ≠ [] ∧ V6Tail s 8) ∨
  (∃ a ga b n, s = a ++ [58, 58] ++ b ∧ HexGroups a ga ∧ V6Tail b n ∧ ga.length + n ≤ 7)

/- RFC text (verbatim):
RFC 3986 3.2.2:
   A host identified by an Internet Protocol literal address, version 6
   [RFC3513] or later, is distinguished by enclosing the IP literal
   within square brackets ("[" and "]").  This is the only place where
   square bracket characters are allowed in the URI syntax.  In
   anticipation of future, as-yet-undefined IP literal address formats,
   an implementation may use an optional version flag to indicate such a
   format explicitly rather than rely on heuristic determination.

      IP-literal = "[" ( IPv6address / IPvFuture  ) "]"

      IPvFuture  = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )

   The version flag does not indicate the IP version; rather, it
   indicates future versions of the literal format.  As such,
   implementations must not provide the version flag for the existing
   IPv4 and IPv6 literal address forms described below.  If a URI
   containing an IP-literal that starts with "v" (case-insensitive),
   indicating that the version flag is present, is dereferenced by an
   application that does not know the meaning of that version flag, then
   the application should return an appropriate error for "address
   mechanism not supported".

RFC 2234 2.3:
   ABNF permits specifying literal text string directly, enclosed in
   quotation-marks.  Hence:

        command     =  "command string"

   Literal text strings are interpreted as a concatenated set of
   printable characters.

        NOTE:     ABNF strings are case-insensitive and
                  the character set for these strings is us-ascii.

   Hence:

        rulename = "abc"

   and:

        rulename = "aBc"

   will match "abc", "Abc", "aBc", "abC", "ABc", "aBC", "AbC" and "ABC".
-/
/-- IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" ) -/
def IPvFuture (s : List Nat) : Prop :=
  ∃ v h r, s = [v] ++ h ++ [46] ++ r ∧ foldCase v = 118 ∧ h ≠ [] ∧ (∀ c ∈ h, isHexDig c) ∧
    r ≠ [] ∧ ∀ c ∈ r, isUnreserved c ∨ isSubDelim c ∨ c = 58

/- RFC text (verbatim):
RFC 3986 3.2.2:
   A host identified by an Internet Protocol literal address, version 6
   [RFC3513] or later, is distinguished by enclosing the IP literal
   within square brackets ("[" and "]").  This is the only place where
   square bracket characters are allowed in the URI syntax.  In
   anticipation of future, as-yet-undefined IP literal address formats,
   an implementation may use an optional version flag to indicate such a
   format explicitly rather than rely on heuristic determination.

      IP-literal = "[" ( IPv6address / IPvFuture  ) "]"

      IPvFuture  = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )
-/
def IPLiteral (s : List Nat) : Prop := ∃ inner, s = 91 :: inner ++ [93] ∧ (IPv6address inner ∨ IPvFuture inner)

/- RFC text (verbatim):
RFC 3986 3.2.2:
   A host identified by a registered name is a sequence of characters
   usually intended for lookup within a locally defined host or service
   name registry, though the URI's scheme-specific semantics may require
   that a specific registry (or fixed name table) be used instead.  The
   most common name registry mechanism is the Domain Name System (DNS).
   A registered name intended for lookup in the DNS uses the syntax
   defined in Section 3.5 of [RFC1034] and Section 2.1 of [RFC1123].
   Such a name consists of a sequence of domain labels separated by ".",
   each domain label starting and ending with an alphanumeric character
   and possibly also containing "-" characters.  The rightmost domain
   label of a fully qualified domain name in DNS may be followed by a
   single "." and should be if it is necessary to distinguish between
   the complete domain name and some local domain.

      reg-name    = *( unreserved / pct-encoded / sub-delims )

   If the URI scheme defines a default for host, then that default
   applies when the host subcomponent is undefined or when the
   registered name is empty (zero length).  For example, the "file" URI
   scheme is defined so that no authority, an empty host, and
   "localhost" all mean the end-user's machine, whereas the "http"
   scheme considers a missing authority or empty host invalid.

   This specification does not mandate a particular registered name
   lookup technology and therefore does not restrict the syntax of reg-
   name beyond what is necessary for interoperability.  Instead, it
   delegates the issue of registered name syntax conformance to the
   operating system of each application performing URI resolution, and
   that operating system decides what it will allow for the purpose of
   host identification.  A URI resolution implementation might use DNS,
   host tables, yellow pages, NetInfo, WINS, or any other system for
   lookup of registered names.  However, a globally scoped naming
   system, such as DNS fully qualified domain names, is necessary for
   URIs intended to have global scope.  URI producers should use names
   that conform to the DNS syntax, even when use of DNS is not
   immediately apparent, and should limit these names to no more than
   255 characters in length.

   The reg-name syntax allows percent-encoded octets in order to
   represent non-ASCII registered names in a uniform way that is
   independent of the underlying name resolution technology.  Non-ASCII
   characters must first be encoded according to UTF-8 [STD63], and then
   each octet of the corresponding UTF-8 sequence must be percent-
   encoded to be represented as URI characters.  URI producing
   applications must not use percent-encoding in host unless it is used
   to represent a UTF-8 character sequence.  When a non-ASCII registered
   name represents an internationalized domain name intended for
   resolution via the DNS, the name must be transformed to the IDNA
   encoding [RFC3490] prior to name lookup.  URI producers should
   provide these registered names in the IDNA encoding, rather than a
   percent-encoding, if they wish to maximize interoperability with
   legacy URI resolvers.
-/
/-- reg-name = *( unreserved / pct-encoded / sub-delims ) (RFC 3986 3.2.2),
where percent-encoding stands only for UTF-8: "URI producing applications
must not use percent-encoding in host unless it is used to represent a
UTF-8 character sequence." -/
def RegName (s : List Nat) : Prop :=
  PctRun (fun c => isUnreserved c ∨ isSubDelim c) s ∧ ∃ d, PctDecode s d ∧ (∃ cps : List Nat, (∀ c ∈ cps, Charsets.IsScalar c) ∧ d = cps.flatMap utf8Encode)

/- RFC text (verbatim):
RFC 3986 3.2.2:
3.2.2.  Host

   The host subcomponent of authority is identified by an IP literal
   encapsulated within square brackets, an IPv4 address in dotted-
   decimal form, or a registered name.  The host subcomponent is case-
   insensitive.  The presence of a host subcomponent within a URI does
   not imply that the scheme requires access to the given host on the
   Internet.  In many cases, the host syntax is used only for the sake
   of reusing the existing registration process created and deployed for
   DNS, thus obtaining a globally unique name without the cost of
   deploying another registry.  However, such use comes with its own
   costs: domain name ownership may change over time for reasons not
   anticipated by the URI producer.  In other cases, the data within the
   host component identifies a registered name that has nothing to do
   with an Internet host.  We use the name "host" for the ABNF rule
   because that is its most common purpose, not its only purpose.

      host        = IP-literal / IPv4address / reg-name

   The syntax rule for host is ambiguous because it does not completely
   distinguish between an IPv4address and a reg-name.  In order to
   disambiguate the syntax, we apply the "first-match-wins" algorithm:
   If host matches the rule for IPv4address, then it should be
   considered an IPv4 address literal and not a reg-name.  Although host
   is case-insensitive, producers and normalizers should use lowercase
   for registered names and hexadecimal addresses for the sake of
   uniformity, while only using uppercase letters for percent-encodings.
-/
def UriHost (s : List Nat) : Prop := IPLiteral s ∨ IPv4address s ∨ RegName s

/- RFC text (verbatim):
RFC 3986 3.2:
3.2.  Authority

   Many URI schemes include a hierarchical element for a naming
   authority so that governance of the name space defined by the
   remainder of the URI is delegated to that authority (which may, in
   turn, delegate it further).  The generic syntax provides a common
   means for distinguishing an authority based on a registered name or
   server address, along with optional port and user information.

   The authority component is preceded by a double slash ("//") and is
   terminated by the next slash ("/"), question mark ("?"), or number
   sign ("#") character, or by the end of the URI.
      authority   = [ userinfo "@" ] host [ ":" port ]

   URI producers and normalizers should omit the ":" delimiter that
   separates host from port if the port component is empty.  Some
   schemes do not allow the userinfo and/or port subcomponents.

   If a URI contains an authority component, then the path component
   must either be empty or begin with a slash ("/") character.  Non-
   validating parsers (those that merely separate a URI reference into
   its major components) will often ignore the subcomponent structure of
   authority, treating it as an opaque string from the double-slash to
   the first terminating delimiter, until such time as the URI is
   dereferenced.

RFC 3986 3.2.1:
3.2.1.  User Information

   The userinfo subcomponent may consist of a user name and, optionally,
   scheme-specific information about how to gain authorization to access
   the resource.  The user information, if present, is followed by a
   commercial at-sign ("@") that delimits it from the host.

      userinfo    = *( unreserved / pct-encoded / sub-delims / ":" )

RFC 3986 3.2.3:
3.2.3.  Port

   The port subcomponent of authority is designated by an optional port
   number in decimal following the host and delimited from it by a
   single colon (":") character.

      port        = *DIGIT
-/
/-- authority = [ userinfo "@" ] host [ ":" port ], with the host further
restricted by `hostOk`. -/
def Authority (hostOk : List Nat → Prop) (s : List Nat) : Prop :=
  ∃ ui h pt, s = ui ++ h ++ pt ∧
    (ui = [] ∨ ∃ u, ui = u ++ [64] ∧ PctRun (fun c => isUnreserved c ∨ isSubDelim c ∨ c = 58) u) ∧
    UriHost h ∧ hostOk h ∧
    (pt = [] ∨ ∃ p, pt = 58 :: p ∧ ∀ c ∈ p, isDigit c)

/- RFC text (verbatim):
RFC 3986 3:
3.  Syntax Components

   The generic URI syntax consists of a hierarchical sequence of
   components referred to as the scheme, authority, path, query, and
   fragment.

      URI         = scheme ":" hier-part [ "?" query ] [ "#" fragment ]

      hier-part   = "//" authority path-abempty
                  / path-absolute
                  / path-rootless
                  / path-empty

   The scheme and path components are required, though the path may be
   empty (no characters).  When authority is present, the path must
   either be empty or begin with a slash ("/") character.  When
   authority is not present, the path cannot begin with two slash
   characters ("//").  These restrictions result in five different ABNF
   rules for a path (Section 3.3), only one of which will match any
   given URI reference.

RFC 3986 3.3:
3.3.  Path

   The path component contains data, usually organized in hierarchical
   form, that, along with data in the non-hierarchical query component
   (Section 3.4), serves to identify a resource within the scope of the
   URI's scheme and naming authority (if any).  The path is terminated
   by the first question mark ("?") or number sign ("#") character, or
   by the end of the URI.

   If a URI contains an authority component, then the path component
   must either be empty or begin with a slash ("/") character.  If a URI
   does not contain an authority component, then the path cannot begin
   with two slash characters ("//").  In addition, a URI reference
   (Section 4.1) may be a relative-path reference, in which case the
   first path segment cannot contain a colon (":") character.  The ABNF
   requires five separate rules to disambiguate these cases, only one of
   which will match the path substring within a given URI reference.  We
   use the generic term "path component" to describe the URI substring
   matched by the parser to one of these rules.

      path          = path-abempty    ; begins with "/" or is empty
                    / path-absolute   ; begins with "/" but not "//"
                    / path-noscheme   ; begins with a non-colon segment
                    / path-rootless   ; begins with a segment
                    / path-empty      ; zero characters

      path-abempty  = *( "/" segment )
      path-absolute = "/" [ segment-nz *( "/" segment ) ]
      path-noscheme = segment-nz-nc *( "/" segment )
      path-rootless = segment-nz *( "/" segment )
      path-empty    = 0<pchar>
      segment       = *pchar
      segment-nz    = 1*pchar
      segment-nz-nc = 1*( unreserved / pct-encoded / sub-delims / "@" )
                    ; non-zero-length segment without any colon ":"

      pchar         = unreserved / pct-encoded / sub-delims / ":" / "@"
-/
def HierPart (hostOk : List Nat → Prop) (s : List Nat) : Prop :=
  (∃ a p, s = [47, 47] ++ a ++ p ∧ Authority hostOk a ∧ PathAbempty p) ∨
  PathAbsolute s ∨ PathRootless s ∨ s = []

/- RFC text (verbatim):
RFC 3986 3.4:
3.4.  Query

   The query component contains non-hierarchical data that, along with
   data in the path component (Section 3.3), serves to identify a
   resource within the scope of the URI's scheme and naming authority
   (if any).  The query component is indicated by the first question
   mark ("?") character and terminated by a number sign ("#") character
   or by the end of the URI.
      query       = *( pchar / "/" / "?" )

RFC 3986 3.5:
3.5.  Fragment

   The fragment identifier component of a URI allows indirect
   identification of a secondary resource by reference to a primary
   resource and additional identifying information.  The identified
   secondary resource may be some portion or subset of the primary
   resource, some view on representations of the primary resource, or
   some other resource defined or described by those representations.  A
   fragment identifier component is indicated by the presence of a
   number sign ("#") character and terminated by the end of the URI.

      fragment    = *( pchar / "/" / "?" )
-/
def QueryOrFragment (s : List Nat) : Prop := PctRun (fun c => isPcharPlain c ∨ c = 47 ∨ c = 63) s

/- RFC text (verbatim):
RFC 3986 3:
3.  Syntax Components

   The generic URI syntax consists of a hierarchical sequence of
   components referred to as the scheme, authority, path, query, and
   fragment.

      URI         = scheme ":" hier-part [ "?" query ] [ "#" fragment ]

      hier-part   = "//" authority path-abempty
                  / path-absolute
                  / path-rootless
                  / path-empty

   The scheme and path components are required, though the path may be
   empty (no characters).  When authority is present, the path must
   either be empty or begin with a slash ("/") character.  When
   authority is not present, the path cannot begin with two slash
   characters ("//").  These restrictions result in five different ABNF
   rules for a path (Section 3.3), only one of which will match any
   given URI reference.

RFC 3986 4.3:
4.3.  Absolute URI

   Some protocol elements allow only the absolute form of a URI without
   a fragment identifier.  For example, defining a base URI for later
   use by relative references calls for an absolute-URI syntax rule that
   does not allow a fragment.

      absolute-URI  = scheme ":" hier-part [ "?" query ]
-/
/-- URI = scheme ":" hier-part [ "?" query ] [ "#" fragment ] (RFC 3986 3).
`ssp` is the scheme-specific part: hier-part with its query. -/
def UriWith (hostOk : List Nat → Prop) (s : List Nat) (ssp : List Nat) : Prop :=
  ∃ sch h q f, s = sch ++ [58] ++ h ++ q ++ f ∧ ssp = h ++ q ∧ Scheme sch ∧ HierPart hostOk h ∧
    (q = [] ∨ ∃ q', q = 63 :: q' ∧ QueryOrFragment q') ∧
    (f = [] ∨ ∃ f', f = 35 :: f' ∧ QueryOrFragment f')

/- RFC text (verbatim):
RFC 3986 3:
3.  Syntax Components

   The generic URI syntax consists of a hierarchical sequence of
   components referred to as the scheme, authority, path, query, and
   fragment.

      URI         = scheme ":" hier-part [ "?" query ] [ "#" fragment ]

      hier-part   = "//" authority path-abempty
                  / path-absolute
                  / path-rootless
                  / path-empty

   The scheme and path components are required, though the path may be
   empty (no characters).  When authority is present, the path must
   either be empty or begin with a slash ("/") character.  When
   authority is not present, the path cannot begin with two slash
   characters ("//").  These restrictions result in five different ABNF
   rules for a path (Section 3.3), only one of which will match any
   given URI reference.
-/
def Uri3986 (s : List Nat) : Prop := ∃ ssp, UriWith (fun _ => True) s ssp

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
   When the subjectAltName extension contains a URI, the name MUST be
   stored in the uniformResourceIdentifier (an IA5String).  The name
   MUST NOT be a relative URI, and it MUST follow the URI syntax and
   encoding rules specified in [RFC3986].  The name MUST include both a
   scheme (e.g., "http" or "ftp") and a scheme-specific-part.  URIs that
   include an authority ([RFC3986], Section 3.2) MUST include a fully
   qualified domain name or IP address as the host.  Rules for encoding
   Internationalized Resource Identifiers (IRIs) are specified in
   Section 7.4.

   As specified in [RFC3986], the scheme name is not case-sensitive
   (e.g., "http" is equivalent to "HTTP").  The host part, if present,
   is also not case-sensitive, but other components of the scheme-
   specific-part may be case-sensitive.  Rules for comparing URIs are
   specified in Section 7.4.

RFC 3986 4.3:
4.3.  Absolute URI

   Some protocol elements allow only the absolute form of a URI without
   a fragment identifier.  For example, defining a base URI for later
   use by relative references calls for an absolute-URI syntax rule that
   does not allow a fragment.

      absolute-URI  = scheme ":" hier-part [ "?" query ]
-/
/-- RFC 5280 4.2.1.6: an RFC 3986 URI, not relative, with a scheme and a
non-empty scheme-specific part; when it has an authority, its host is a
fully qualified domain name or an IP address. -/
def Uri5280 (s : List Nat) : Prop :=
  ∃ ssp, ssp ≠ [] ∧
    UriWith (fun h => DnsSubdomain h ∨ IPv4address h ∨ ∃ i, h = 91 :: i ++ [93] ∧ IPv6address i) s ssp

/-! ### LDAP URLs (RFC 4516), imported by sections 4.2.1.13, 4.2.2.1, 4.2.2.2

"When the LDAP URI scheme [RFC4516] is used, the URI MUST include a <dn>
field ... MUST include a single <attrdesc>" (4.2.1.13); "The LDAP URI
[RFC4516] MUST include a <dn> field ... MUST include an <attributes> field"
(4.2.2.1, 4.2.2.2). -/

/- RFC text (verbatim):
RFC 4512 1.4:
1.4.  Common ABNF Productions

   A number of syntaxes in this document are described using Augmented
   Backus-Naur Form (ABNF) [RFC4234].  These syntaxes (as well as a
   number of syntaxes defined in other documents) rely on the following
   common productions:

      keystring = leadkeychar *keychar
      leadkeychar = ALPHA
      keychar = ALPHA / DIGIT / HYPHEN
      number  = DIGIT / ( LDIGIT 1*DIGIT )

      ALPHA   = %x41-5A / %x61-7A   ; "A"-"Z" / "a"-"z"
      DIGIT   = %x30 / LDIGIT       ; "0"-"9"
      LDIGIT  = %x31-39             ; "1"-"9"
      HEX     = DIGIT / %x41-46 / %x61-66 ; "0"-"9" / "A"-"F" / "a"-"f"
-/
/-- RFC 4512 1.4: keychar = ALPHA / DIGIT / HYPHEN -/
def isKeychar (c : Nat) : Prop := isAlpha c ∨ isDigit c ∨ c = 45

/- RFC text (verbatim):
RFC 4512 1.4:
1.4.  Common ABNF Productions

   A number of syntaxes in this document are described using Augmented
   Backus-Naur Form (ABNF) [RFC4234].  These syntaxes (as well as a
   number of syntaxes defined in other documents) rely on the following
   common productions:

      keystring = leadkeychar *keychar
      leadkeychar = ALPHA
      keychar = ALPHA / DIGIT / HYPHEN
      number  = DIGIT / ( LDIGIT 1*DIGIT )

      ALPHA   = %x41-5A / %x61-7A   ; "A"-"Z" / "a"-"z"
      DIGIT   = %x30 / LDIGIT       ; "0"-"9"
      LDIGIT  = %x31-39             ; "1"-"9"
      HEX     = DIGIT / %x41-46 / %x61-66 ; "0"-"9" / "A"-"F" / "a"-"f"

RFC 4512 1.4:
   Short names, also known as descriptors, are used as more readable
   aliases for object identifiers.  Short names are case insensitive and
   conform to the ABNF:

      descr = keystring
-/
/-- RFC 4512 1.4: keystring = leadkeychar *keychar; descr = keystring -/
def Keystring (s : List Nat) : Prop := ∃ c r, s = c :: r ∧ isAlpha c ∧ ∀ x ∈ r, isKeychar x

/- RFC text (verbatim):
RFC 4512 1.4:
1.4.  Common ABNF Productions

   A number of syntaxes in this document are described using Augmented
   Backus-Naur Form (ABNF) [RFC4234].  These syntaxes (as well as a
   number of syntaxes defined in other documents) rely on the following
   common productions:

      keystring = leadkeychar *keychar
      leadkeychar = ALPHA
      keychar = ALPHA / DIGIT / HYPHEN
      number  = DIGIT / ( LDIGIT 1*DIGIT )

      ALPHA   = %x41-5A / %x61-7A   ; "A"-"Z" / "a"-"z"
      DIGIT   = %x30 / LDIGIT       ; "0"-"9"
      LDIGIT  = %x31-39             ; "1"-"9"
      HEX     = DIGIT / %x41-46 / %x61-66 ; "0"-"9" / "A"-"F" / "a"-"f"
-/
/-- RFC 4512 1.4: number = DIGIT / ( LDIGIT 1*DIGIT ) -/
def LdapNumber (s : List Nat) : Prop :=
  (∃ d, s = [d] ∧ isDigit d) ∨ (∃ d r, s = d :: r ∧ 49 ≤ d ∧ d ≤ 57 ∧ r ≠ [] ∧ ∀ x ∈ r, isDigit x)

/- RFC text (verbatim):
RFC 4512 1.4:
   Object identifiers (OIDs) [X.680] are represented in LDAP using a
   dot-decimal format conforming to the ABNF:

      numericoid = number 1*( DOT number )

RFC 4512 1.4:
1.4.  Common ABNF Productions

   A number of syntaxes in this document are described using Augmented
   Backus-Naur Form (ABNF) [RFC4234].  These syntaxes (as well as a
   number of syntaxes defined in other documents) rely on the following
   common productions:

      keystring = leadkeychar *keychar
      leadkeychar = ALPHA
      keychar = ALPHA / DIGIT / HYPHEN
      number  = DIGIT / ( LDIGIT 1*DIGIT )

      ALPHA   = %x41-5A / %x61-7A   ; "A"-"Z" / "a"-"z"
      DIGIT   = %x30 / LDIGIT       ; "0"-"9"
      LDIGIT  = %x31-39             ; "1"-"9"
      HEX     = DIGIT / %x41-46 / %x61-66 ; "0"-"9" / "A"-"F" / "a"-"f"
-/
/-- RFC 4512 1.4: numericoid = number 1*( DOT number ) -/
def NumericOid (s : List Nat) : Prop :=
  ∃ ns : List (List Nat), 2 ≤ ns.length ∧ (∀ n ∈ ns, LdapNumber n) ∧ s = [46].intercalate ns

/- RFC text (verbatim):
RFC 4512 1.4:
   Object identifiers (OIDs) [X.680] are represented in LDAP using a
   dot-decimal format conforming to the ABNF:

      numericoid = number 1*( DOT number )

   Short names, also known as descriptors, are used as more readable
   aliases for object identifiers.  Short names are case insensitive and
   conform to the ABNF:

      descr = keystring
   Where either an object identifier or a short name may be specified,
   the following production is used:

      oid = descr / numericoid
-/
/-- RFC 4512 1.4: oid = descr / numericoid -/
def LdapOid (s : List Nat) : Prop := Keystring s ∨ NumericOid s

/- RFC text (verbatim):
RFC 4512 2.5:
2.5.  Attribute Descriptions

   An attribute description is composed of an attribute type (see
   Section 2.5.1) and a set of zero or more attribute options (see
   Section 2.5.2).

   An attribute description is represented by the ABNF:

      attributedescription = attributetype options
      attributetype = oid
      options = *( SEMI option )
      option = 1*keychar

   where <attributetype> identifies the attribute type and each <option>
   identifies an attribute option.  Both <attributetype> and <option>
   productions are case insensitive.  The order in which <option>s
   appear is irrelevant.  That is, any two <attributedescription>s that
   consist of the same <attributetype> and same set of <option>s are
   equivalent.
-/
/-- RFC 4512 2.5: attributedescription = attributetype options;
attributetype = oid; options = *( SEMI option ); option = 1*keychar -/
def AttributeDescription (s : List Nat) : Prop :=
  ∃ (t : List Nat) (opts : List (List Nat)), s = t ++ opts.flatMap (fun o => 59 :: o) ∧ LdapOid t ∧
    ∀ o ∈ opts, o ≠ [] ∧ ∀ c ∈ o, isKeychar c

/- RFC text (verbatim):
RFC 4511 4.5.1.8:
4.5.1.8.  SearchRequest.attributes

   A selection list of the attributes to be returned from each entry
   that matches the search filter.  Attributes that are subtypes of
   listed attributes are implicitly included.  LDAPString values of this
   field are constrained to the following Augmented Backus-Naur Form
   (ABNF) [RFC4234]:

      attributeSelector = attributedescription / selectorspecial

      selectorspecial = noattrs / alluserattrs

      noattrs = %x31.2E.31 ; "1.1"

      alluserattrs = %x2A ; asterisk ("*")

      The <attributedescription> production is defined in Section 2.5 of
      [RFC4512].
-/
/-- RFC 4511 4.5.1.8: attributeSelector = attributedescription / selectorspecial;
noattrs = "1.1"; alluserattrs = "*" -/
def AttributeSelector (s : List Nat) : Prop := AttributeDescription s ∨ s = [49, 46, 49] ∨ s = [42]

/- RFC text (verbatim):
RFC 4514 3:
3.  Parsing a String Back to a Distinguished Name

   The string representation of Distinguished Names is restricted to
   UTF-8 [RFC3629] encoded Unicode [Unicode] characters.  The structure
   of this string representation is specified using the following
   Augmented BNF [RFC4234] grammar:

      distinguishedName = [ relativeDistinguishedName
          *( COMMA relativeDistinguishedName ) ]
      relativeDistinguishedName = attributeTypeAndValue
          *( PLUS attributeTypeAndValue )
      attributeTypeAndValue = attributeType EQUALS attributeValue
      attributeType = descr / numericoid
      attributeValue = string / hexstring

      ; The following characters are to be escaped when they appear
      ; in the value to be encoded: ESC, one of <escaped>, leading
      ; SHARP or SPACE, trailing SPACE, and NULL.
      string =   [ ( leadchar / pair ) [ *( stringchar / pair )
         ( trailchar / pair ) ] ]

      leadchar = LUTF1 / UTFMB
      LUTF1 = %x01-1F / %x21 / %x24-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      trailchar  = TUTF1 / UTFMB
      TUTF1 = %x01-1F / %x21 / %x23-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      stringchar = SUTF1 / UTFMB
      SUTF1 = %x01-21 / %x23-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      pair = ESC ( ESC / special / hexpair )
      special = escaped / SPACE / SHARP / EQUALS
      escaped = DQUOTE / PLUS / COMMA / SEMI / LANGLE / RANGLE
      hexstring = SHARP 1*hexpair
      hexpair = HEX HEX

   where the productions <descr>, <numericoid>, <COMMA>, <DQUOTE>,
   <EQUALS>, <ESC>, <HEX>, <LANGLE>, <NULL>, <PLUS>, <RANGLE>, <SEMI>,
   <SPACE>, <SHARP>, and <UTFMB> are defined in [RFC4512].
-/
/-- RFC 4514 3: LUTF1 = %x01-1F / %x21 / %x24-2A / %x2D-3A / %x3D / %x3F-5B / %x5D-7F -/
def isLutf1 (c : Nat) : Prop :=
  (1 ≤ c ∧ c ≤ 0x1F) ∨ c = 0x21 ∨ (0x24 ≤ c ∧ c ≤ 0x2A) ∨ (0x2D ≤ c ∧ c ≤ 0x3A) ∨ c = 0x3D ∨
  (0x3F ≤ c ∧ c ≤ 0x5B) ∨ (0x5D ≤ c ∧ c ≤ 0x7F)

/- RFC text (verbatim):
RFC 4514 3:
3.  Parsing a String Back to a Distinguished Name

   The string representation of Distinguished Names is restricted to
   UTF-8 [RFC3629] encoded Unicode [Unicode] characters.  The structure
   of this string representation is specified using the following
   Augmented BNF [RFC4234] grammar:

      distinguishedName = [ relativeDistinguishedName
          *( COMMA relativeDistinguishedName ) ]
      relativeDistinguishedName = attributeTypeAndValue
          *( PLUS attributeTypeAndValue )
      attributeTypeAndValue = attributeType EQUALS attributeValue
      attributeType = descr / numericoid
      attributeValue = string / hexstring

      ; The following characters are to be escaped when they appear
      ; in the value to be encoded: ESC, one of <escaped>, leading
      ; SHARP or SPACE, trailing SPACE, and NULL.
      string =   [ ( leadchar / pair ) [ *( stringchar / pair )
         ( trailchar / pair ) ] ]

      leadchar = LUTF1 / UTFMB
      LUTF1 = %x01-1F / %x21 / %x24-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      trailchar  = TUTF1 / UTFMB
      TUTF1 = %x01-1F / %x21 / %x23-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      stringchar = SUTF1 / UTFMB
      SUTF1 = %x01-21 / %x23-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      pair = ESC ( ESC / special / hexpair )
      special = escaped / SPACE / SHARP / EQUALS
      escaped = DQUOTE / PLUS / COMMA / SEMI / LANGLE / RANGLE
      hexstring = SHARP 1*hexpair
      hexpair = HEX HEX

   where the productions <descr>, <numericoid>, <COMMA>, <DQUOTE>,
   <EQUALS>, <ESC>, <HEX>, <LANGLE>, <NULL>, <PLUS>, <RANGLE>, <SEMI>,
   <SPACE>, <SHARP>, and <UTFMB> are defined in [RFC4512].
-/
/-- RFC 4514 3: TUTF1 = %x01-1F / %x21 / %x23-2A / %x2D-3A / %x3D / %x3F-5B / %x5D-7F -/
def isTutf1 (c : Nat) : Prop :=
  (1 ≤ c ∧ c ≤ 0x1F) ∨ c = 0x21 ∨ (0x23 ≤ c ∧ c ≤ 0x2A) ∨ (0x2D ≤ c ∧ c ≤ 0x3A) ∨ c = 0x3D ∨
  (0x3F ≤ c ∧ c ≤ 0x5B) ∨ (0x5D ≤ c ∧ c ≤ 0x7F)

/- RFC text (verbatim):
RFC 4514 3:
3.  Parsing a String Back to a Distinguished Name

   The string representation of Distinguished Names is restricted to
   UTF-8 [RFC3629] encoded Unicode [Unicode] characters.  The structure
   of this string representation is specified using the following
   Augmented BNF [RFC4234] grammar:

      distinguishedName = [ relativeDistinguishedName
          *( COMMA relativeDistinguishedName ) ]
      relativeDistinguishedName = attributeTypeAndValue
          *( PLUS attributeTypeAndValue )
      attributeTypeAndValue = attributeType EQUALS attributeValue
      attributeType = descr / numericoid
      attributeValue = string / hexstring

      ; The following characters are to be escaped when they appear
      ; in the value to be encoded: ESC, one of <escaped>, leading
      ; SHARP or SPACE, trailing SPACE, and NULL.
      string =   [ ( leadchar / pair ) [ *( stringchar / pair )
         ( trailchar / pair ) ] ]

      leadchar = LUTF1 / UTFMB
      LUTF1 = %x01-1F / %x21 / %x24-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      trailchar  = TUTF1 / UTFMB
      TUTF1 = %x01-1F / %x21 / %x23-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      stringchar = SUTF1 / UTFMB
      SUTF1 = %x01-21 / %x23-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      pair = ESC ( ESC / special / hexpair )
      special = escaped / SPACE / SHARP / EQUALS
      escaped = DQUOTE / PLUS / COMMA / SEMI / LANGLE / RANGLE
      hexstring = SHARP 1*hexpair
      hexpair = HEX HEX

   where the productions <descr>, <numericoid>, <COMMA>, <DQUOTE>,
   <EQUALS>, <ESC>, <HEX>, <LANGLE>, <NULL>, <PLUS>, <RANGLE>, <SEMI>,
   <SPACE>, <SHARP>, and <UTFMB> are defined in [RFC4512].
-/
/-- RFC 4514 3: SUTF1 = %x01-21 / %x23-2A / %x2D-3A / %x3D / %x3F-5B / %x5D-7F -/
def isSutf1 (c : Nat) : Prop :=
  (1 ≤ c ∧ c ≤ 0x21) ∨ (0x23 ≤ c ∧ c ≤ 0x2A) ∨ (0x2D ≤ c ∧ c ≤ 0x3A) ∨ c = 0x3D ∨
  (0x3F ≤ c ∧ c ≤ 0x5B) ∨ (0x5D ≤ c ∧ c ≤ 0x7F)

/- RFC text (verbatim):
RFC 4514 3:
3.  Parsing a String Back to a Distinguished Name

   The string representation of Distinguished Names is restricted to
   UTF-8 [RFC3629] encoded Unicode [Unicode] characters.  The structure
   of this string representation is specified using the following
   Augmented BNF [RFC4234] grammar:

      distinguishedName = [ relativeDistinguishedName
          *( COMMA relativeDistinguishedName ) ]
      relativeDistinguishedName = attributeTypeAndValue
          *( PLUS attributeTypeAndValue )
      attributeTypeAndValue = attributeType EQUALS attributeValue
      attributeType = descr / numericoid
      attributeValue = string / hexstring

      ; The following characters are to be escaped when they appear
      ; in the value to be encoded: ESC, one of <escaped>, leading
      ; SHARP or SPACE, trailing SPACE, and NULL.
      string =   [ ( leadchar / pair ) [ *( stringchar / pair )
         ( trailchar / pair ) ] ]

      leadchar = LUTF1 / UTFMB
      LUTF1 = %x01-1F / %x21 / %x24-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      trailchar  = TUTF1 / UTFMB
      TUTF1 = %x01-1F / %x21 / %x23-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      stringchar = SUTF1 / UTFMB
      SUTF1 = %x01-21 / %x23-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      pair = ESC ( ESC / special / hexpair )
      special = escaped / SPACE / SHARP / EQUALS
      escaped = DQUOTE / PLUS / COMMA / SEMI / LANGLE / RANGLE
      hexstring = SHARP 1*hexpair
      hexpair = HEX HEX

   where the productions <descr>, <numericoid>, <COMMA>, <DQUOTE>,
   <EQUALS>, <ESC>, <HEX>, <LANGLE>, <NULL>, <PLUS>, <RANGLE>, <SEMI>,
   <SPACE>, <SHARP>, and <UTFMB> are defined in [RFC4512].

RFC 4512 1.4:
      NULL    = %x00 ; null (0)
      SPACE   = %x20 ; space (" ")
      DQUOTE  = %x22 ; quote (""")
      SHARP   = %x23 ; octothorpe (or sharp sign) ("#")
      DOLLAR  = %x24 ; dollar sign ("$")
      SQUOTE  = %x27 ; single quote ("'")
      LPAREN  = %x28 ; left paren ("(")
      RPAREN  = %x29 ; right paren (")")
      PLUS    = %x2B ; plus sign ("+")
      COMMA   = %x2C ; comma (",")
      HYPHEN  = %x2D ; hyphen ("-")
      DOT     = %x2E ; period (".")
      SEMI    = %x3B ; semicolon (";")
      LANGLE  = %x3C ; left angle bracket ("<")
      EQUALS  = %x3D ; equals sign ("=")
      RANGLE  = %x3E ; right angle bracket (">")
      ESC     = %x5C ; backslash ("\")
      USCORE  = %x5F ; underscore ("_")
      LCURLY  = %x7B ; left curly brace "{"
      RCURLY  = %x7D ; right curly brace "}"
-/
/-- RFC 4514 3: pair = ESC ( ESC / special / hexpair );
special = escaped / SPACE / SHARP / EQUALS;
escaped = DQUOTE / PLUS / COMMA / SEMI / LANGLE / RANGLE -/
def DnPair (p : List Nat) : Prop :=
  (∃ c, p = [92, c] ∧ c ∈ [92, 34, 43, 44, 59, 60, 62, 32, 35, 61]) ∨
  (∃ h1 h2, p = [92, h1, h2] ∧ isHexDig h1 ∧ isHexDig h2)

/- RFC text (verbatim):
RFC 4514 3:
3.  Parsing a String Back to a Distinguished Name

   The string representation of Distinguished Names is restricted to
   UTF-8 [RFC3629] encoded Unicode [Unicode] characters.  The structure
   of this string representation is specified using the following
   Augmented BNF [RFC4234] grammar:

      distinguishedName = [ relativeDistinguishedName
          *( COMMA relativeDistinguishedName ) ]
      relativeDistinguishedName = attributeTypeAndValue
          *( PLUS attributeTypeAndValue )
      attributeTypeAndValue = attributeType EQUALS attributeValue
      attributeType = descr / numericoid
      attributeValue = string / hexstring

      ; The following characters are to be escaped when they appear
      ; in the value to be encoded: ESC, one of <escaped>, leading
      ; SHARP or SPACE, trailing SPACE, and NULL.
      string =   [ ( leadchar / pair ) [ *( stringchar / pair )
         ( trailchar / pair ) ] ]

      leadchar = LUTF1 / UTFMB
      LUTF1 = %x01-1F / %x21 / %x24-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      trailchar  = TUTF1 / UTFMB
      TUTF1 = %x01-1F / %x21 / %x23-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      stringchar = SUTF1 / UTFMB
      SUTF1 = %x01-21 / %x23-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      pair = ESC ( ESC / special / hexpair )
      special = escaped / SPACE / SHARP / EQUALS
      escaped = DQUOTE / PLUS / COMMA / SEMI / LANGLE / RANGLE
      hexstring = SHARP 1*hexpair
      hexpair = HEX HEX

   where the productions <descr>, <numericoid>, <COMMA>, <DQUOTE>,
   <EQUALS>, <ESC>, <HEX>, <LANGLE>, <NULL>, <PLUS>, <RANGLE>, <SEMI>,
   <SPACE>, <SHARP>, and <UTFMB> are defined in [RFC4512].

RFC 4512 1.4:
      ; Any UTF-8 [RFC3629] encoded Unicode [Unicode] character
      UTF8    = UTF1 / UTFMB
      UTFMB   = UTF2 / UTF3 / UTF4
      UTF0    = %x80-BF
      UTF1    = %x00-7F
      UTF2    = %xC2-DF UTF0
      UTF3    = %xE0 %xA0-BF UTF0 / %xE1-EC 2(UTF0) /
                %xED %x80-9F UTF0 / %xEE-EF 2(UTF0)
      UTF4    = %xF0 %x90-BF 2(UTF0) / %xF1-F3 3(UTF0) /
                %xF4 %x80-8F 2(UTF0)
-/
/-- RFC 4514 3: string = [ ( leadchar / pair ) [ *( stringchar / pair )
( trailchar / pair ) ] ], with leadchar = LUTF1 / UTFMB, trailchar =
TUTF1 / UTFMB, stringchar = SUTF1 / UTFMB. The string is UTF-8 (RFC 4514
3), so once the whole string is well-formed UTF-8 every octet of a UTFMB
character (0x80 and above) may stand in any position. Each token is one
octet or one pair. -/
def DnString (s : List Nat) : Prop :=
  (∃ cps : List Nat, (∀ c ∈ cps, Charsets.IsScalar c) ∧ s = cps.flatMap utf8Encode) ∧
  ∃ toks : List (List Nat), s = toks.flatten ∧ ∀ (i : Nat) (tok : List Nat), toks[i]? = some tok →
    DnPair tok ∨ ∃ c, tok = [c] ∧
      (128 ≤ c ∨
        ((i = 0 → isLutf1 c) ∧ (0 < i → i + 1 = toks.length → isTutf1 c) ∧
         (0 < i → i + 1 < toks.length → isSutf1 c)))

/- RFC text (verbatim):
RFC 4514 3:
3.  Parsing a String Back to a Distinguished Name

   The string representation of Distinguished Names is restricted to
   UTF-8 [RFC3629] encoded Unicode [Unicode] characters.  The structure
   of this string representation is specified using the following
   Augmented BNF [RFC4234] grammar:

      distinguishedName = [ relativeDistinguishedName
          *( COMMA relativeDistinguishedName ) ]
      relativeDistinguishedName = attributeTypeAndValue
          *( PLUS attributeTypeAndValue )
      attributeTypeAndValue = attributeType EQUALS attributeValue
      attributeType = descr / numericoid
      attributeValue = string / hexstring

      ; The following characters are to be escaped when they appear
      ; in the value to be encoded: ESC, one of <escaped>, leading
      ; SHARP or SPACE, trailing SPACE, and NULL.
      string =   [ ( leadchar / pair ) [ *( stringchar / pair )
         ( trailchar / pair ) ] ]

      leadchar = LUTF1 / UTFMB
      LUTF1 = %x01-1F / %x21 / %x24-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      trailchar  = TUTF1 / UTFMB
      TUTF1 = %x01-1F / %x21 / %x23-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      stringchar = SUTF1 / UTFMB
      SUTF1 = %x01-21 / %x23-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      pair = ESC ( ESC / special / hexpair )
      special = escaped / SPACE / SHARP / EQUALS
      escaped = DQUOTE / PLUS / COMMA / SEMI / LANGLE / RANGLE
      hexstring = SHARP 1*hexpair
      hexpair = HEX HEX

   where the productions <descr>, <numericoid>, <COMMA>, <DQUOTE>,
   <EQUALS>, <ESC>, <HEX>, <LANGLE>, <NULL>, <PLUS>, <RANGLE>, <SEMI>,
   <SPACE>, <SHARP>, and <UTFMB> are defined in [RFC4512].
-/
/-- RFC 4514 3: hexstring = SHARP 1*hexpair -/
def DnHexstring (s : List Nat) : Prop :=
  ∃ hs, s = 35 :: hs ∧ hs ≠ [] ∧ hs.length % 2 = 0 ∧ ∀ c ∈ hs, isHexDig c

/- RFC text (verbatim):
RFC 4514 3:
3.  Parsing a String Back to a Distinguished Name

   The string representation of Distinguished Names is restricted to
   UTF-8 [RFC3629] encoded Unicode [Unicode] characters.  The structure
   of this string representation is specified using the following
   Augmented BNF [RFC4234] grammar:

      distinguishedName = [ relativeDistinguishedName
          *( COMMA relativeDistinguishedName ) ]
      relativeDistinguishedName = attributeTypeAndValue
          *( PLUS attributeTypeAndValue )
      attributeTypeAndValue = attributeType EQUALS attributeValue
      attributeType = descr / numericoid
      attributeValue = string / hexstring

      ; The following characters are to be escaped when they appear
      ; in the value to be encoded: ESC, one of <escaped>, leading
      ; SHARP or SPACE, trailing SPACE, and NULL.
      string =   [ ( leadchar / pair ) [ *( stringchar / pair )
         ( trailchar / pair ) ] ]

      leadchar = LUTF1 / UTFMB
      LUTF1 = %x01-1F / %x21 / %x24-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      trailchar  = TUTF1 / UTFMB
      TUTF1 = %x01-1F / %x21 / %x23-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      stringchar = SUTF1 / UTFMB
      SUTF1 = %x01-21 / %x23-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      pair = ESC ( ESC / special / hexpair )
      special = escaped / SPACE / SHARP / EQUALS
      escaped = DQUOTE / PLUS / COMMA / SEMI / LANGLE / RANGLE
      hexstring = SHARP 1*hexpair
      hexpair = HEX HEX

   where the productions <descr>, <numericoid>, <COMMA>, <DQUOTE>,
   <EQUALS>, <ESC>, <HEX>, <LANGLE>, <NULL>, <PLUS>, <RANGLE>, <SEMI>,
   <SPACE>, <SHARP>, and <UTFMB> are defined in [RFC4512].

RFC 4514 3:
   Each <attributeType>, either a <descr> or a <numericoid>, refers to
   an attribute type of an attribute value assertion (AVA).  The
   <attributeType> is followed by an <EQUALS> and an <attributeValue>.
   The <attributeValue> is either in <string> or <hexstring> form.
-/
/-- RFC 4514 3: attributeTypeAndValue = attributeType EQUALS attributeValue;
attributeType = descr / numericoid; attributeValue = string / hexstring -/
def DnAttributeTypeAndValue (s : List Nat) : Prop :=
  ∃ t v, s = t ++ [61] ++ v ∧ LdapOid t ∧ (DnString v ∨ DnHexstring v)

/- RFC text (verbatim):
RFC 4514 3:
3.  Parsing a String Back to a Distinguished Name

   The string representation of Distinguished Names is restricted to
   UTF-8 [RFC3629] encoded Unicode [Unicode] characters.  The structure
   of this string representation is specified using the following
   Augmented BNF [RFC4234] grammar:

      distinguishedName = [ relativeDistinguishedName
          *( COMMA relativeDistinguishedName ) ]
      relativeDistinguishedName = attributeTypeAndValue
          *( PLUS attributeTypeAndValue )
      attributeTypeAndValue = attributeType EQUALS attributeValue
      attributeType = descr / numericoid
      attributeValue = string / hexstring

      ; The following characters are to be escaped when they appear
      ; in the value to be encoded: ESC, one of <escaped>, leading
      ; SHARP or SPACE, trailing SPACE, and NULL.
      string =   [ ( leadchar / pair ) [ *( stringchar / pair )
         ( trailchar / pair ) ] ]

      leadchar = LUTF1 / UTFMB
      LUTF1 = %x01-1F / %x21 / %x24-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      trailchar  = TUTF1 / UTFMB
      TUTF1 = %x01-1F / %x21 / %x23-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      stringchar = SUTF1 / UTFMB
      SUTF1 = %x01-21 / %x23-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      pair = ESC ( ESC / special / hexpair )
      special = escaped / SPACE / SHARP / EQUALS
      escaped = DQUOTE / PLUS / COMMA / SEMI / LANGLE / RANGLE
      hexstring = SHARP 1*hexpair
      hexpair = HEX HEX

   where the productions <descr>, <numericoid>, <COMMA>, <DQUOTE>,
   <EQUALS>, <ESC>, <HEX>, <LANGLE>, <NULL>, <PLUS>, <RANGLE>, <SEMI>,
   <SPACE>, <SHARP>, and <UTFMB> are defined in [RFC4512].

RFC 4514 3:
   There is one or more attribute value assertions, separated by <PLUS>,
   for a relative distinguished name.
-/
/-- RFC 4514 3: relativeDistinguishedName = attributeTypeAndValue
*( PLUS attributeTypeAndValue ) -/
def DnRdn (s : List Nat) : Prop :=
  ∃ atvs : List (List Nat), atvs ≠ [] ∧ (∀ a ∈ atvs, DnAttributeTypeAndValue a) ∧ s = [43].intercalate atvs

/- RFC text (verbatim):
RFC 4514 3:
3.  Parsing a String Back to a Distinguished Name

   The string representation of Distinguished Names is restricted to
   UTF-8 [RFC3629] encoded Unicode [Unicode] characters.  The structure
   of this string representation is specified using the following
   Augmented BNF [RFC4234] grammar:

      distinguishedName = [ relativeDistinguishedName
          *( COMMA relativeDistinguishedName ) ]
      relativeDistinguishedName = attributeTypeAndValue
          *( PLUS attributeTypeAndValue )
      attributeTypeAndValue = attributeType EQUALS attributeValue
      attributeType = descr / numericoid
      attributeValue = string / hexstring

      ; The following characters are to be escaped when they appear
      ; in the value to be encoded: ESC, one of <escaped>, leading
      ; SHARP or SPACE, trailing SPACE, and NULL.
      string =   [ ( leadchar / pair ) [ *( stringchar / pair )
         ( trailchar / pair ) ] ]

      leadchar = LUTF1 / UTFMB
      LUTF1 = %x01-1F / %x21 / %x24-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      trailchar  = TUTF1 / UTFMB
      TUTF1 = %x01-1F / %x21 / %x23-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      stringchar = SUTF1 / UTFMB
      SUTF1 = %x01-21 / %x23-2A / %x2D-3A /
         %x3D / %x3F-5B / %x5D-7F

      pair = ESC ( ESC / special / hexpair )
      special = escaped / SPACE / SHARP / EQUALS
      escaped = DQUOTE / PLUS / COMMA / SEMI / LANGLE / RANGLE
      hexstring = SHARP 1*hexpair
      hexpair = HEX HEX

   where the productions <descr>, <numericoid>, <COMMA>, <DQUOTE>,
   <EQUALS>, <ESC>, <HEX>, <LANGLE>, <NULL>, <PLUS>, <RANGLE>, <SEMI>,
   <SPACE>, <SHARP>, and <UTFMB> are defined in [RFC4512].

RFC 4514 3:
   There is zero or more relative distinguished names, separated by
   <COMMA>, for a distinguished name.
-/
/-- RFC 4514 3: distinguishedName = [ relativeDistinguishedName
*( COMMA relativeDistinguishedName ) ] -/
def DistinguishedNameString (s : List Nat) : Prop :=
  s = [] ∨ ∃ rdns : List (List Nat), rdns ≠ [] ∧ (∀ r ∈ rdns, DnRdn r) ∧ s = [44].intercalate rdns

/- RFC text (verbatim):
RFC 4515 3:
3.  String Search Filter Definition

   The string representation of an LDAP search filter is a string of
   UTF-8 [RFC3629] encoded Unicode characters [Unicode] that is defined
   by the following grammar, following the ABNF notation defined in
   [RFC4234].  The productions used that are not defined here are
   defined in Section 1.4 (Common ABNF Productions) of [RFC4512] unless
   otherwise noted.  The filter format uses a prefix notation.

      filter         = LPAREN filtercomp RPAREN
      filtercomp     = and / or / not / item
      and            = AMPERSAND filterlist
      or             = VERTBAR filterlist
      not            = EXCLAMATION filter
      filterlist     = 1*filter
      item           = simple / present / substring / extensible
      simple         = attr filtertype assertionvalue
      filtertype     = equal / approx / greaterorequal / lessorequal
      equal          = EQUALS
      approx         = TILDE EQUALS
      greaterorequal = RANGLE EQUALS
      lessorequal    = LANGLE EQUALS
      extensible     = ( attr [dnattrs]
                           [matchingrule] COLON EQUALS assertionvalue )
                       / ( [dnattrs]
                            matchingrule COLON EQUALS assertionvalue )
      present        = attr EQUALS ASTERISK
      substring      = attr EQUALS [initial] any [final]
      initial        = assertionvalue
      any            = ASTERISK *(assertionvalue ASTERISK)
      final          = assertionvalue
      attr           = attributedescription
                         ; The attributedescription rule is defined in
                         ; Section 2.5 of [RFC4512].
      dnattrs        = COLON "dn"
      matchingrule   = COLON oid
      assertionvalue = valueencoding
      ; The <valueencoding> rule is used to encode an <AssertionValue>
      ; from Section 4.1.6 of [RFC4511].
      valueencoding  = 0*(normal / escaped)
      normal         = UTF1SUBSET / UTFMB
      escaped        = ESC HEX HEX
      UTF1SUBSET     = %x01-27 / %x2B-5B / %x5D-7F
                          ; UTF1SUBSET excludes 0x00 (NUL), LPAREN,
                          ; RPAREN, ASTERISK, and ESC.
      EXCLAMATION    = %x21 ; exclamation mark ("!")
      AMPERSAND      = %x26 ; ampersand (or AND symbol) ("&")
      ASTERISK       = %x2A ; asterisk ("*")
      COLON          = %x3A ; colon (":")
      VERTBAR        = %x7C ; vertical bar (or pipe) ("|")
      TILDE          = %x7E ; tilde ("~")
-/
/-- RFC 4515 3: UTF1SUBSET = %x01-27 / %x2B-5B / %x5D-7F -/
def isUtf1Subset (c : Nat) : Prop := (1 ≤ c ∧ c ≤ 0x27) ∨ (0x2B ≤ c ∧ c ≤ 0x5B) ∨ (0x5D ≤ c ∧ c ≤ 0x7F)

/- RFC text (verbatim):
RFC 4515 3:
3.  String Search Filter Definition

   The string representation of an LDAP search filter is a string of
   UTF-8 [RFC3629] encoded Unicode characters [Unicode] that is defined
   by the following grammar, following the ABNF notation defined in
   [RFC4234].  The productions used that are not defined here are
   defined in Section 1.4 (Common ABNF Productions) of [RFC4512] unless
   otherwise noted.  The filter format uses a prefix notation.

      filter         = LPAREN filtercomp RPAREN
      filtercomp     = and / or / not / item
      and            = AMPERSAND filterlist
      or             = VERTBAR filterlist
      not            = EXCLAMATION filter
      filterlist     = 1*filter
      item           = simple / present / substring / extensible
      simple         = attr filtertype assertionvalue
      filtertype     = equal / approx / greaterorequal / lessorequal
      equal          = EQUALS
      approx         = TILDE EQUALS
      greaterorequal = RANGLE EQUALS
      lessorequal    = LANGLE EQUALS
      extensible     = ( attr [dnattrs]
                           [matchingrule] COLON EQUALS assertionvalue )
                       / ( [dnattrs]
                            matchingrule COLON EQUALS assertionvalue )
      present        = attr EQUALS ASTERISK
      substring      = attr EQUALS [initial] any [final]
      initial        = assertionvalue
      any            = ASTERISK *(assertionvalue ASTERISK)
      final          = assertionvalue
      attr           = attributedescription
                         ; The attributedescription rule is defined in
                         ; Section 2.5 of [RFC4512].
      dnattrs        = COLON "dn"
      matchingrule   = COLON oid
      assertionvalue = valueencoding
      ; The <valueencoding> rule is used to encode an <AssertionValue>
      ; from Section 4.1.6 of [RFC4511].
      valueencoding  = 0*(normal / escaped)
      normal         = UTF1SUBSET / UTFMB
      escaped        = ESC HEX HEX
      UTF1SUBSET     = %x01-27 / %x2B-5B / %x5D-7F
                          ; UTF1SUBSET excludes 0x00 (NUL), LPAREN,
                          ; RPAREN, ASTERISK, and ESC.
      EXCLAMATION    = %x21 ; exclamation mark ("!")
      AMPERSAND      = %x26 ; ampersand (or AND symbol) ("&")
      ASTERISK       = %x2A ; asterisk ("*")
      COLON          = %x3A ; colon (":")
      VERTBAR        = %x7C ; vertical bar (or pipe) ("|")
      TILDE          = %x7E ; tilde ("~")

RFC 4515 3:
   The <valueencoding> rule ensures that the entire filter string is a
   valid UTF-8 string and provides that the octets that represent the
   ASCII characters "*" (ASCII 0x2a), "(" (ASCII 0x28), ")" (ASCII
   0x29), "\" (ASCII 0x5c), and NUL (ASCII 0x00) are represented as a
   backslash "\" (ASCII 0x5c) followed by the two hexadecimal digits
   representing the value of the encoded octet.
-/
/-- RFC 4515 3: valueencoding = 0*(normal / escaped); normal = UTF1SUBSET /
UTFMB; escaped = ESC HEX HEX. UTFMB octets are checked by the UTF-8 rule
on the whole filter (`LdapFilter`). -/
inductive ValueEncoding : List Nat → Prop
  | nil : ValueEncoding []
  /- RFC text (verbatim):
  RFC 4515 3:
        assertionvalue = valueencoding
        ; The <valueencoding> rule is used to encode an <AssertionValue>
        ; from Section 4.1.6 of [RFC4511].
        valueencoding  = 0*(normal / escaped)
        normal         = UTF1SUBSET / UTFMB
        escaped        = ESC HEX HEX
        UTF1SUBSET     = %x01-27 / %x2B-5B / %x5D-7F
                            ; UTF1SUBSET excludes 0x00 (NUL), LPAREN,
                            ; RPAREN, ASTERISK, and ESC.
  -/
  | normal {c : Nat} {r : List Nat} : (isUtf1Subset c ∨ 128 ≤ c) → ValueEncoding r → ValueEncoding (c :: r)
  /- RFC text (verbatim):
  RFC 4515 3:
        assertionvalue = valueencoding
        ; The <valueencoding> rule is used to encode an <AssertionValue>
        ; from Section 4.1.6 of [RFC4511].
        valueencoding  = 0*(normal / escaped)
        normal         = UTF1SUBSET / UTFMB
        escaped        = ESC HEX HEX
        UTF1SUBSET     = %x01-27 / %x2B-5B / %x5D-7F
                            ; UTF1SUBSET excludes 0x00 (NUL), LPAREN,
                            ; RPAREN, ASTERISK, and ESC.

  RFC 4515 3:
     The <valueencoding> rule ensures that the entire filter string is a
     valid UTF-8 string and provides that the octets that represent the
     ASCII characters "*" (ASCII 0x2a), "(" (ASCII 0x28), ")" (ASCII
     0x29), "\" (ASCII 0x5c), and NUL (ASCII 0x00) are represented as a
     backslash "\" (ASCII 0x5c) followed by the two hexadecimal digits
     representing the value of the encoded octet.
  -/
  | escaped {h1 h2 : Nat} {r : List Nat} :
      isHexDig h1 → isHexDig h2 → ValueEncoding r → ValueEncoding (92 :: h1 :: h2 :: r)

/- RFC text (verbatim):
RFC 4515 3:
      substring      = attr EQUALS [initial] any [final]
      initial        = assertionvalue
      any            = ASTERISK *(assertionvalue ASTERISK)
      final          = assertionvalue
-/
/-- RFC 4515 3: any = ASTERISK *(assertionvalue ASTERISK) -/
def FilterAny (s : List Nat) : Prop :=
  ∃ vs : List (List Nat), s = 42 :: vs.flatMap (fun v => v ++ [42]) ∧ ∀ v ∈ vs, ValueEncoding v

/- RFC text (verbatim):
RFC 4515 3:
      dnattrs        = COLON "dn"

RFC 2234 2.3:
   ABNF permits specifying literal text string directly, enclosed in
   quotation-marks.  Hence:

        command     =  "command string"

   Literal text strings are interpreted as a concatenated set of
   printable characters.

        NOTE:     ABNF strings are case-insensitive and
                  the character set for these strings is us-ascii.

   Hence:

        rulename = "abc"

   and:

        rulename = "aBc"

   will match "abc", "Abc", "aBc", "abC", "ABc", "aBC", "AbC" and "ABC".
-/
/-- RFC 4515 3: dnattrs = COLON "dn" (case-insensitive literal) -/
def FilterDnAttrs (s : List Nat) : Prop := ∃ d, s = 58 :: d ∧ CiEq d [100, 110]

/- RFC text (verbatim):
RFC 4515 3:
      matchingrule   = COLON oid
-/
/-- RFC 4515 3: matchingrule = COLON oid -/
def FilterMatchingRule (s : List Nat) : Prop := ∃ o, s = 58 :: o ∧ LdapOid o

/- RFC text (verbatim):
RFC 4515 3:
3.  String Search Filter Definition

   The string representation of an LDAP search filter is a string of
   UTF-8 [RFC3629] encoded Unicode characters [Unicode] that is defined
   by the following grammar, following the ABNF notation defined in
   [RFC4234].  The productions used that are not defined here are
   defined in Section 1.4 (Common ABNF Productions) of [RFC4512] unless
   otherwise noted.  The filter format uses a prefix notation.

      filter         = LPAREN filtercomp RPAREN
      filtercomp     = and / or / not / item
      and            = AMPERSAND filterlist
      or             = VERTBAR filterlist
      not            = EXCLAMATION filter
      filterlist     = 1*filter
      item           = simple / present / substring / extensible
      simple         = attr filtertype assertionvalue
      filtertype     = equal / approx / greaterorequal / lessorequal
      equal          = EQUALS
      approx         = TILDE EQUALS
      greaterorequal = RANGLE EQUALS
      lessorequal    = LANGLE EQUALS
      extensible     = ( attr [dnattrs]
                           [matchingrule] COLON EQUALS assertionvalue )
                       / ( [dnattrs]
                            matchingrule COLON EQUALS assertionvalue )
      present        = attr EQUALS ASTERISK
      substring      = attr EQUALS [initial] any [final]
      initial        = assertionvalue
      any            = ASTERISK *(assertionvalue ASTERISK)
      final          = assertionvalue
      attr           = attributedescription
                         ; The attributedescription rule is defined in
                         ; Section 2.5 of [RFC4512].
      dnattrs        = COLON "dn"
      matchingrule   = COLON oid
      assertionvalue = valueencoding
      ; The <valueencoding> rule is used to encode an <AssertionValue>
      ; from Section 4.1.6 of [RFC4511].
      valueencoding  = 0*(normal / escaped)
      normal         = UTF1SUBSET / UTFMB
      escaped        = ESC HEX HEX
      UTF1SUBSET     = %x01-27 / %x2B-5B / %x5D-7F
                          ; UTF1SUBSET excludes 0x00 (NUL), LPAREN,
                          ; RPAREN, ASTERISK, and ESC.
      EXCLAMATION    = %x21 ; exclamation mark ("!")
      AMPERSAND      = %x26 ; ampersand (or AND symbol) ("&")
      ASTERISK       = %x2A ; asterisk ("*")
      COLON          = %x3A ; colon (":")
      VERTBAR        = %x7C ; vertical bar (or pipe) ("|")
      TILDE          = %x7E ; tilde ("~")
-/
/-- RFC 4515 3: item = simple / present / substring / extensible -/
def FilterItem (s : List Nat) : Prop :=
  -- simple = attr filtertype assertionvalue
  (∃ a ft v, s = a ++ ft ++ v ∧ AttributeDescription a ∧
     ft ∈ [[61], [126, 61], [62, 61], [60, 61]] ∧ ValueEncoding v) ∨
  -- present = attr EQUALS ASTERISK
  (∃ a, s = a ++ [61, 42] ∧ AttributeDescription a) ∨
  -- substring = attr EQUALS [initial] any [final]
  (∃ a i an f, s = a ++ [61] ++ i ++ an ++ f ∧ AttributeDescription a ∧ ValueEncoding i ∧
     FilterAny an ∧ ValueEncoding f) ∨
  -- extensible = ( attr [dnattrs] [matchingrule] COLON EQUALS assertionvalue )
  (∃ a da mr v, s = a ++ da ++ mr ++ [58, 61] ++ v ∧ AttributeDescription a ∧
     (da = [] ∨ FilterDnAttrs da) ∧ (mr = [] ∨ FilterMatchingRule mr) ∧ ValueEncoding v) ∨
  --   / ( [dnattrs] matchingrule COLON EQUALS assertionvalue )
  (∃ da mr v, s = da ++ mr ++ [58, 61] ++ v ∧ (da = [] ∨ FilterDnAttrs da) ∧
     FilterMatchingRule mr ∧ ValueEncoding v)

/- RFC text (verbatim):
RFC 4515 3:
3.  String Search Filter Definition

   The string representation of an LDAP search filter is a string of
   UTF-8 [RFC3629] encoded Unicode characters [Unicode] that is defined
   by the following grammar, following the ABNF notation defined in
   [RFC4234].  The productions used that are not defined here are
   defined in Section 1.4 (Common ABNF Productions) of [RFC4512] unless
   otherwise noted.  The filter format uses a prefix notation.

      filter         = LPAREN filtercomp RPAREN
      filtercomp     = and / or / not / item
      and            = AMPERSAND filterlist
      or             = VERTBAR filterlist
      not            = EXCLAMATION filter
      filterlist     = 1*filter
      item           = simple / present / substring / extensible
      simple         = attr filtertype assertionvalue
      filtertype     = equal / approx / greaterorequal / lessorequal
      equal          = EQUALS
      approx         = TILDE EQUALS
      greaterorequal = RANGLE EQUALS
      lessorequal    = LANGLE EQUALS
      extensible     = ( attr [dnattrs]
                           [matchingrule] COLON EQUALS assertionvalue )
                       / ( [dnattrs]
                            matchingrule COLON EQUALS assertionvalue )
      present        = attr EQUALS ASTERISK
      substring      = attr EQUALS [initial] any [final]
      initial        = assertionvalue
      any            = ASTERISK *(assertionvalue ASTERISK)
      final          = assertionvalue
      attr           = attributedescription
                         ; The attributedescription rule is defined in
                         ; Section 2.5 of [RFC4512].
      dnattrs        = COLON "dn"
      matchingrule   = COLON oid
      assertionvalue = valueencoding
      ; The <valueencoding> rule is used to encode an <AssertionValue>
      ; from Section 4.1.6 of [RFC4511].
      valueencoding  = 0*(normal / escaped)
      normal         = UTF1SUBSET / UTFMB
      escaped        = ESC HEX HEX
      UTF1SUBSET     = %x01-27 / %x2B-5B / %x5D-7F
                          ; UTF1SUBSET excludes 0x00 (NUL), LPAREN,
                          ; RPAREN, ASTERISK, and ESC.
      EXCLAMATION    = %x21 ; exclamation mark ("!")
      AMPERSAND      = %x26 ; ampersand (or AND symbol) ("&")
      ASTERISK       = %x2A ; asterisk ("*")
      COLON          = %x3A ; colon (":")
      VERTBAR        = %x7C ; vertical bar (or pipe) ("|")
      TILDE          = %x7E ; tilde ("~")
-/
/-- RFC 4515 3: filter = LPAREN filtercomp RPAREN; filtercomp = and / or /
not / item; and = AMPERSAND filterlist; or = VERTBAR filterlist; not =
EXCLAMATION filter; filterlist = 1*filter -/
inductive FilterSyntax : List Nat → Prop
  /- RFC text (verbatim):
  RFC 4515 3:
        filter         = LPAREN filtercomp RPAREN
        filtercomp     = and / or / not / item
        and            = AMPERSAND filterlist
        or             = VERTBAR filterlist
        not            = EXCLAMATION filter
        filterlist     = 1*filter
        item           = simple / present / substring / extensible
  -/
  | item {s : List Nat} : FilterItem s → FilterSyntax (40 :: s ++ [41])
  /- RFC text (verbatim):
  RFC 4515 3:
        filter         = LPAREN filtercomp RPAREN
        filtercomp     = and / or / not / item
        and            = AMPERSAND filterlist
        or             = VERTBAR filterlist
        not            = EXCLAMATION filter
        filterlist     = 1*filter
  -/
  | and {fs : List (List Nat)} :
      fs ≠ [] → (∀ f ∈ fs, FilterSyntax f) → FilterSyntax (40 :: 38 :: fs.flatten ++ [41])
  /- RFC text (verbatim):
  RFC 4515 3:
        filter         = LPAREN filtercomp RPAREN
        filtercomp     = and / or / not / item
        and            = AMPERSAND filterlist
        or             = VERTBAR filterlist
        not            = EXCLAMATION filter
        filterlist     = 1*filter
  -/
  | or {fs : List (List Nat)} :
      fs ≠ [] → (∀ f ∈ fs, FilterSyntax f) → FilterSyntax (40 :: 124 :: fs.flatten ++ [41])
  /- RFC text (verbatim):
  RFC 4515 3:
        filter         = LPAREN filtercomp RPAREN
        filtercomp     = and / or / not / item
        and            = AMPERSAND filterlist
        or             = VERTBAR filterlist
        not            = EXCLAMATION filter
  -/
  | not {f : List Nat} : FilterSyntax f → FilterSyntax (40 :: 33 :: f ++ [41])

/- RFC text (verbatim):
RFC 4515 3:
3.  String Search Filter Definition

   The string representation of an LDAP search filter is a string of
   UTF-8 [RFC3629] encoded Unicode characters [Unicode] that is defined
   by the following grammar, following the ABNF notation defined in
   [RFC4234].  The productions used that are not defined here are
   defined in Section 1.4 (Common ABNF Productions) of [RFC4512] unless
   otherwise noted.  The filter format uses a prefix notation.

RFC 4515 3:
   The <valueencoding> rule ensures that the entire filter string is a
   valid UTF-8 string and provides that the octets that represent the
   ASCII characters "*" (ASCII 0x2a), "(" (ASCII 0x28), ")" (ASCII
   0x29), "\" (ASCII 0x5c), and NUL (ASCII 0x00) are represented as a
   backslash "\" (ASCII 0x5c) followed by the two hexadecimal digits
   representing the value of the encoded octet.

RFC 4515 3:
   As indicated by the <valueencoding> rule, implementations MUST escape
   all octets greater than 0x7F that are not part of a valid UTF-8
   encoding sequence when they generate a string representation of a
   search filter.  Implementations SHOULD accept as input strings that
   are not valid UTF-8 strings.  This is necessary because RFC 2254 did
   not clearly define the term "string representation" (and in
   particular did not mention that the string representation of an LDAP
   search filter is a string of UTF-8-encoded Unicode characters).
-/
/-- RFC 4515 3: the filter is a UTF-8 string with the grammar above. -/
def LdapFilter (s : List Nat) : Prop := (∃ cps : List Nat, (∀ c ∈ cps, Charsets.IsScalar c) ∧ s = cps.flatMap utf8Encode) ∧ FilterSyntax s

/- RFC text (verbatim):
RFC 4516 2.1:
2.1.  Percent-Encoding

   A generated LDAP URL MUST consist only of the restricted set of
   characters included in one of the following three productions defined
   in [RFC3986]:

         <reserved>
         <unreserved>
         <pct-encoded>

   Implementations SHOULD accept other valid UTF-8 strings [RFC3629] as
   input.  An octet MUST be encoded using the percent-encoding mechanism
   described in section 2.1 of [RFC3986] in any of these situations:

      The octet is not in the reserved set defined in section 2.2 of
      [RFC3986] or in the unreserved set defined in section 2.3 of
      [RFC3986].

      It is the single Reserved character '?' and occurs inside a <dn>,
      <filter>, or other element of an LDAP URL.

      It is a comma character ',' that occurs inside an <exvalue>.

   Note that before the percent-encoding mechanism is applied, the
   extensions component of the LDAP URL may contain one or more null
   (zero) bytes.  No other component may.
-/
/-- One field of an LDAP URL: no literal '?' ("It is the single Reserved
character '?' and occurs inside a <dn>, <filter>, or other element of an
LDAP URL", RFC 4516 2.1) and its decoded octets satisfy `ok`. -/
def LdapField (raw : List Nat) (ok : List Nat → Prop) : Prop :=
  63 ∉ raw ∧ ∃ d, PctDecode raw d ∧ ok d

/- RFC text (verbatim):
RFC 4516 2:
      extensions  = extension *(COMMA extension)
      extension   = [EXCLAMATION] extype [EQUALS exvalue]
      extype      = oid               ; From section 1.4 of [RFC4512].

      exvalue     = LDAPString        ; From section 4.1.2 of
                                      ; [RFC4511], subject to the
                                      ; provisions of the
                                      ; "Percent-Encoding" section
                                      ; below.

RFC 4516 2:
   The <extensions> construct provides the LDAP URL with an
   extensibility mechanism, allowing the capabilities of the URL to be
   extended in the future.  Extensions are a simple comma-separated list
   of type=value pairs, where the =value portion MAY be omitted for
   options not requiring it.  Each type=value pair is a separate
   extension.  These LDAP URL extensions are not necessarily related to
   any of the LDAP extension mechanisms.  Extensions may be supported or
   unsupported by the client resolving the URL.  An extension prefixed
   with a '!' character (ASCII 0x21) is critical.  An extension not
   prefixed with a '!' character is non-critical.

RFC 4511 4.1.2:
4.1.2.  String Types

   The LDAPString is a notational convenience to indicate that, although
   strings of LDAPString type encode as ASN.1 OCTET STRING types, the
   [ISO10646] character set (a superset of [Unicode]) is used, encoded
   following the UTF-8 [RFC3629] algorithm.  Note that Unicode
   characters U+0000 through U+007F are the same as ASCII 0 through 127,
   respectively, and have the same single octet UTF-8 encoding.  Other
   Unicode characters have a multiple octet UTF-8 encoding.

        LDAPString ::= OCTET STRING -- UTF-8 encoded,
                                    -- [ISO10646] characters

RFC 4516 2.1:
   Note that before the percent-encoding mechanism is applied, the
   extensions component of the LDAP URL may contain one or more null
   (zero) bytes.  No other component may.
-/
/-- RFC 4516 2: extension = [EXCLAMATION] extype [EQUALS exvalue];
extype = oid; exvalue = LDAPString (UTF-8, RFC 4511 4.1.2; RFC 4516 2.1
allows NUL octets here only). -/
def LdapExtension (d : List Nat) : Prop :=
  ∃ bang t v, d = bang ++ t ++ v ∧ (bang = [] ∨ bang = [33]) ∧ LdapOid t ∧
    (v = [] ∨ ∃ x, v = 61 :: x ∧ (∃ cps : List Nat, (∀ c ∈ cps, Charsets.IsScalar c) ∧ x = cps.flatMap utf8Encode))

/- RFC text (verbatim):
RFC 4516 2:
      extensions  = extension *(COMMA extension)
      extension   = [EXCLAMATION] extype [EQUALS exvalue]
      extype      = oid               ; From section 1.4 of [RFC4512].

      exvalue     = LDAPString        ; From section 4.1.2 of
                                      ; [RFC4511], subject to the
                                      ; provisions of the
                                      ; "Percent-Encoding" section
                                      ; below.

RFC 4516 2.1:
2.1.  Percent-Encoding

   A generated LDAP URL MUST consist only of the restricted set of
   characters included in one of the following three productions defined
   in [RFC3986]:

         <reserved>
         <unreserved>
         <pct-encoded>

   Implementations SHOULD accept other valid UTF-8 strings [RFC3629] as
   input.  An octet MUST be encoded using the percent-encoding mechanism
   described in section 2.1 of [RFC3986] in any of these situations:

      The octet is not in the reserved set defined in section 2.2 of
      [RFC3986] or in the unreserved set defined in section 2.3 of
      [RFC3986].

      It is the single Reserved character '?' and occurs inside a <dn>,
      <filter>, or other element of an LDAP URL.

      It is a comma character ',' that occurs inside an <exvalue>.

   Note that before the percent-encoding mechanism is applied, the
   extensions component of the LDAP URL may contain one or more null
   (zero) bytes.  No other component may.
-/
/-- RFC 4516 2: extensions = extension *(COMMA extension). A comma inside
an exvalue is percent-encoded (2.1), so the literal commas separate. -/
def LdapExtensions (raw : List Nat) : Prop :=
  63 ∉ raw ∧ ∃ parts : List (List Nat), parts ≠ [] ∧ raw = [44].intercalate parts ∧
    ∀ part ∈ parts, 44 ∉ part ∧ ∃ d, PctDecode part d ∧ LdapExtension d

/- RFC text (verbatim):
RFC 4516 2:
2.  URL Definition

   An LDAP URL begins with the protocol prefix "ldap" and is defined by
   the following grammar, following the ABNF notation defined in
   [RFC4234].

      ldapurl     = scheme COLON SLASH SLASH [host [COLON port]]
                       [SLASH dn [QUESTION [attributes]
                       [QUESTION [scope] [QUESTION [filter]
                       [QUESTION extensions]]]]]
                                      ; <host> and <port> are defined
                                      ;   in Sections 3.2.2 and 3.2.3
                                      ;   of [RFC3986].
                                      ; <filter> is from Section 3 of
                                      ;   [RFC4515], subject to the
                                      ;   provisions of the
                                      ;   "Percent-Encoding" section
                                      ;   below.

      scheme      = "ldap"
      dn          = distinguishedName ; From Section 3 of [RFC4514],
                                      ; subject to the provisions of
                                      ; the "Percent-Encoding"
                                      ; section below.

      attributes  = attrdesc *(COMMA attrdesc)
      attrdesc    = selector *(COMMA selector)
      selector    = attributeSelector ; From Section 4.5.1 of
                                      ; [RFC4511], subject to the
                                      ; provisions of the
                                      ; "Percent-Encoding" section
                                      ; below.

      scope       = "base" / "one" / "sub"
      extensions  = extension *(COMMA extension)
      extension   = [EXCLAMATION] extype [EQUALS exvalue]
      extype      = oid               ; From section 1.4 of [RFC4512].

      exvalue     = LDAPString        ; From section 4.1.2 of
                                      ; [RFC4511], subject to the
                                      ; provisions of the
                                      ; "Percent-Encoding" section
                                      ; below.

      EXCLAMATION = %x21              ; exclamation mark ("!")
      SLASH       = %x2F              ; forward slash ("/")
      COLON       = %x3A              ; colon (":")
      QUESTION    = %x3F              ; question mark ("?")

RFC 4516 2:
   The <scope> construct is used to specify the scope of the search to
   perform in the given LDAP server.  The allowable scopes are "base"
   for a base object search, "one" for a one-level search, or "sub" for
   a subtree search.
-/
/-- RFC 4516 2: the fields after <attributes>:
[QUESTION [scope] [QUESTION [filter] [QUESTION extensions]]];
scope = "base" / "one" / "sub". -/
def LdapAfterAttributes (q : List Nat) : Prop :=
  q = [] ∨ ∃ scRaw q3, q = 63 :: scRaw ++ q3 ∧
    LdapField scRaw (fun d => d = [] ∨ CiEq d [98, 97, 115, 101] ∨ CiEq d [111, 110, 101] ∨ CiEq d [115, 117, 98]) ∧
    (q3 = [] ∨ ∃ fRaw q4, q3 = 63 :: fRaw ++ q4 ∧ LdapField fRaw (fun d => d = [] ∨ LdapFilter d) ∧
      (q4 = [] ∨ ∃ eRaw, q4 = 63 :: eRaw ∧ LdapExtensions eRaw))

/- RFC text (verbatim):
RFC 4516 2:
      attributes  = attrdesc *(COMMA attrdesc)
      attrdesc    = selector *(COMMA selector)
      selector    = attributeSelector ; From Section 4.5.1 of
                                      ; [RFC4511], subject to the
                                      ; provisions of the
                                      ; "Percent-Encoding" section
                                      ; below.

RFC 4511 4.5.1.8:
4.5.1.8.  SearchRequest.attributes

   A selection list of the attributes to be returned from each entry
   that matches the search filter.  Attributes that are subtypes of
   listed attributes are implicitly included.  LDAPString values of this
   field are constrained to the following Augmented Backus-Naur Form
   (ABNF) [RFC4234]:

      attributeSelector = attributedescription / selectorspecial

      selectorspecial = noattrs / alluserattrs

      noattrs = %x31.2E.31 ; "1.1"

      alluserattrs = %x2A ; asterisk ("*")

      The <attributedescription> production is defined in Section 2.5 of
      [RFC4512].
-/
/-- RFC 4516 2: attributes = attrdesc *(COMMA attrdesc); attrdesc =
selector *(COMMA selector): one or more selectors separated by commas.
`sels` is the decoded list, `none` when the field is empty. -/
def LdapAttributesField (raw : List Nat) (sels : Option (List (List Nat))) : Prop :=
  63 ∉ raw ∧
  ((raw = [] ∧ sels = none) ∨
   ∃ (d : List Nat) (xs : List (List Nat)), raw ≠ [] ∧ PctDecode raw d ∧ xs ≠ [] ∧ (∀ x ∈ xs, AttributeSelector x) ∧
     d = [44].intercalate xs ∧ sels = some xs)

/- RFC text (verbatim):
RFC 4516 2:
2.  URL Definition

   An LDAP URL begins with the protocol prefix "ldap" and is defined by
   the following grammar, following the ABNF notation defined in
   [RFC4234].

      ldapurl     = scheme COLON SLASH SLASH [host [COLON port]]
                       [SLASH dn [QUESTION [attributes]
                       [QUESTION [scope] [QUESTION [filter]
                       [QUESTION extensions]]]]]
                                      ; <host> and <port> are defined
                                      ;   in Sections 3.2.2 and 3.2.3
                                      ;   of [RFC3986].
                                      ; <filter> is from Section 3 of
                                      ;   [RFC4515], subject to the
                                      ;   provisions of the
                                      ;   "Percent-Encoding" section
                                      ;   below.

      scheme      = "ldap"
      dn          = distinguishedName ; From Section 3 of [RFC4514],
                                      ; subject to the provisions of
                                      ; the "Percent-Encoding"
                                      ; section below.

      attributes  = attrdesc *(COMMA attrdesc)
      attrdesc    = selector *(COMMA selector)
      selector    = attributeSelector ; From Section 4.5.1 of
                                      ; [RFC4511], subject to the
                                      ; provisions of the
                                      ; "Percent-Encoding" section
                                      ; below.

      scope       = "base" / "one" / "sub"
      extensions  = extension *(COMMA extension)
      extension   = [EXCLAMATION] extype [EQUALS exvalue]
      extype      = oid               ; From section 1.4 of [RFC4512].

      exvalue     = LDAPString        ; From section 4.1.2 of
                                      ; [RFC4511], subject to the
                                      ; provisions of the
                                      ; "Percent-Encoding" section
                                      ; below.

      EXCLAMATION = %x21              ; exclamation mark ("!")
      SLASH       = %x2F              ; forward slash ("/")
      COLON       = %x3A              ; colon (":")
      QUESTION    = %x3F              ; question mark ("?")

RFC 4516 2:
   The "ldap" prefix indicates an entry or entries accessible from the
   LDAP server running on the given hostname at the given portnumber.
   Note that the <host> may contain literal IPv6 addresses as specified
   in Section 3.2.2 of [RFC3986].

   The <dn> is an LDAP Distinguished Name using the string format
   described in [RFC4514].  It identifies the base object of the LDAP
   search or the target of a non-search operation.

RFC 4516 2.1:
2.1.  Percent-Encoding

   A generated LDAP URL MUST consist only of the restricted set of
   characters included in one of the following three productions defined
   in [RFC3986]:

         <reserved>
         <unreserved>
         <pct-encoded>

   Implementations SHOULD accept other valid UTF-8 strings [RFC3629] as
   input.  An octet MUST be encoded using the percent-encoding mechanism
   described in section 2.1 of [RFC3986] in any of these situations:

      The octet is not in the reserved set defined in section 2.2 of
      [RFC3986] or in the unreserved set defined in section 2.3 of
      [RFC3986].

      It is the single Reserved character '?' and occurs inside a <dn>,
      <filter>, or other element of an LDAP URL.

      It is a comma character ',' that occurs inside an <exvalue>.

   Note that before the percent-encoding mechanism is applied, the
   extensions component of the LDAP URL may contain one or more null
   (zero) bytes.  No other component may.

RFC 5280 4.2.1.13:
   If the DistributionPointName contains a general name of type URI, the
   following semantics MUST be assumed: the URI is a pointer to the
   current CRL for the associated reasons and will be issued by the
   associated cRLIssuer.  When the HTTP or FTP URI scheme is used, the
   URI MUST point to a single DER encoded CRL as specified in
   [RFC2585].  HTTP server implementations accessed via the URI SHOULD
   specify the media type application/pkix-crl in the content-type
   header field of the response.  When the LDAP URI scheme [RFC4516] is
   used, the URI MUST include a <dn> field containing the distinguished
   name of the entry holding the CRL, MUST include a single <attrdesc>
   that contains an appropriate attribute description for the attribute
   that holds the CRL [RFC4523], and SHOULD include a <host>
   (e.g., <ldap://ldap.example.com/cn=example%20CA,dc=example,dc=com?
   certificateRevocationList;binary>).  Omitting the <host> (e.g.,
   <ldap:///cn=CA,dc=example,dc=com?authorityRevocationList;binary>) has
   the effect of relying on whatever a priori knowledge the client might
   have to contact an appropriate server.  When present,
   DistributionPointName SHOULD include at least one LDAP or HTTP URI.

RFC 5280 4.2.2.1:
   Where the information is available via LDAP, the accessLocation
   SHOULD be a uniformResourceIdentifier.  The LDAP URI [RFC4516] MUST
   include a <dn> field containing the distinguished name of the entry
   holding the certificates, MUST include an <attributes> field that
   lists appropriate attribute descriptions for the attributes that hold
   the DER encoded certificates or cross-certificate pairs [RFC4523],
   and SHOULD include a <host> (e.g., <ldap://ldap.example.com/cn=CA,
   dc=example,dc=com?cACertificate;binary,crossCertificatePair;binary>).
   Omitting the <host> (e.g., <ldap:///cn=exampleCA,dc=example,dc=com?
   cACertificate;binary>) has the effect of relying on whatever a priori
   knowledge the client might have to contact an appropriate server.
-/
/-- RFC 4516 2:
ldapurl = scheme COLON SLASH SLASH [host [COLON port]]
          [SLASH dn [QUESTION [attributes] [QUESTION [scope]
          [QUESTION [filter] [QUESTION extensions]]]]]
with scheme = "ldap" and host and port from RFC 3986 3.2.2, 3.2.3. `dn`
is the decoded <dn> field (`none` when the URL has no SLASH dn part),
`sels` the decoded <attributes> field. -/
def LdapUrl (s : List Nat) (dn : Option (List Nat)) (sels : Option (List (List Nat))) : Prop :=
  ∃ sch hp rest, s = sch ++ [58, 47, 47] ++ hp ++ rest ∧ CiEq sch [108, 100, 97, 112] ∧
    (hp = [] ∨ ∃ h pt, hp = h ++ pt ∧ UriHost h ∧ (pt = [] ∨ ∃ p, pt = 58 :: p ∧ ∀ c ∈ p, isDigit c)) ∧
    ((rest = [] ∧ dn = none ∧ sels = none) ∨
     ∃ dnRaw d q, rest = 47 :: dnRaw ++ q ∧ LdapField dnRaw (fun x => x = d) ∧
       DistinguishedNameString d ∧ dn = some d ∧
       ((q = [] ∧ sels = none) ∨
        ∃ aRaw q2, q = 63 :: aRaw ++ q2 ∧ LdapAttributesField aRaw sels ∧ LdapAfterAttributes q2))

/- RFC text (verbatim):
RFC 3986 3.1:
   Scheme names consist of a sequence of characters beginning with a
   letter and followed by any combination of letters, digits, plus
   ("+"), period ("."), or hyphen ("-").  Although schemes are case-
   insensitive, the canonical form is lowercase and documents that
   specify schemes must do so with lowercase letters.  An implementation
   should accept uppercase letters as equivalent to lowercase in scheme
   names (e.g., allow "HTTP" as well as "http") for the sake of
   robustness but should only produce lowercase scheme names for
   consistency.

      scheme      = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )

RFC 4516 2:
      scheme      = "ldap"
-/
/-- The URI uses the LDAP scheme (scheme names are case-insensitive,
RFC 3986 3.1). -/
def UsesLdapScheme (s : List Nat) : Prop := ∃ sch r, s = sch ++ 58 :: r ∧ CiEq sch [108, 100, 97, 112]

/-! ## Part 3. Certificate structure (RFC 5280 4.1, Appendix A.1) -/

/- RFC text (verbatim):
RFC 5280 4.1.1.2:
  An algorithm identifier is defined by the following ASN.1 structure:

  AlgorithmIdentifier  ::=  SEQUENCE  {
       algorithm               OBJECT IDENTIFIER,
       parameters              ANY DEFINED BY algorithm OPTIONAL  }

RFC 5280 4.1.1.2:
  The algorithm identifier is used to identify a cryptographic
  algorithm.  The OBJECT IDENTIFIER component identifies the algorithm
  (such as DSA with SHA-1).  The contents of the optional parameters
  field will vary according to the algorithm identified.

RFC 5280 Appendix A.1:
  AlgorithmIdentifier  ::=  SEQUENCE  {
       algorithm               OBJECT IDENTIFIER,
       parameters              ANY DEFINED BY algorithm OPTIONAL  }
                                  -- contains a value of the type
                                  -- registered for use with the
                                  -- algorithm object identifier value
-/
/-- AlgorithmIdentifier (4.1.1.2): parameters are ANY DEFINED BY algorithm. -/
structure AlgorithmIdentifier where
  /- RFC text (verbatim):
  RFC 5280 4.1.1.2:
    The algorithm identifier is used to identify a cryptographic
    algorithm.  The OBJECT IDENTIFIER component identifies the algorithm
    (such as DSA with SHA-1).  The contents of the optional parameters
    field will vary according to the algorithm identified.
  -/
  algorithm : Oid
  /- RFC text (verbatim):
  RFC 5280 4.1.1.2:
    An algorithm identifier is defined by the following ASN.1 structure:

    AlgorithmIdentifier  ::=  SEQUENCE  {
         algorithm               OBJECT IDENTIFIER,
         parameters              ANY DEFINED BY algorithm OPTIONAL  }

  RFC 5280 4.1.1.2:
    The algorithm identifier is used to identify a cryptographic
    algorithm.  The OBJECT IDENTIFIER component identifies the algorithm
    (such as DSA with SHA-1).  The contents of the optional parameters
    field will vary according to the algorithm identified.

  RFC 5280 Appendix A.1:
    AlgorithmIdentifier  ::=  SEQUENCE  {
         algorithm               OBJECT IDENTIFIER,
         parameters              ANY DEFINED BY algorithm OPTIONAL  }
                                    -- contains a value of the type
                                    -- registered for use with the
                                    -- algorithm object identifier value
  -/
  parameters : Option Node
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.1.1.2:
  An algorithm identifier is defined by the following ASN.1 structure:

  AlgorithmIdentifier  ::=  SEQUENCE  {
       algorithm               OBJECT IDENTIFIER,
       parameters              ANY DEFINED BY algorithm OPTIONAL  }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def AlgorithmIdentifier.der (a : AlgorithmIdentifier) : Node :=
  seqDer ([oidDer a.algorithm] ++ optDer a.parameters id)

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  AttributeTypeAndValue ::= SEQUENCE {
    type     AttributeType,
    value    AttributeValue }

  AttributeType ::= OBJECT IDENTIFIER

  AttributeValue ::= ANY -- DEFINED BY AttributeType

RFC 5280 4.1.2.4:
  The Name describes a hierarchical name composed of attributes, such
  as country name, and corresponding values, such as US.  The type of
  the component AttributeValue is determined by the AttributeType; in
  general it will be a DirectoryString.

RFC 5280 Appendix A.1:
  AttributeTypeAndValue   ::= SEQUENCE {
          type    AttributeType,
          value   AttributeValue }
-/
/-- AttributeTypeAndValue (4.1.2.4): the value is ANY DEFINED BY type. -/
structure ATV where
  /- RFC text (verbatim):
  RFC 5280 4.1.2.4:
    AttributeTypeAndValue ::= SEQUENCE {
      type     AttributeType,
      value    AttributeValue }

    AttributeType ::= OBJECT IDENTIFIER

    AttributeValue ::= ANY -- DEFINED BY AttributeType
  -/
  type : Oid
  /- RFC text (verbatim):
  RFC 5280 4.1.2.4:
    AttributeTypeAndValue ::= SEQUENCE {
      type     AttributeType,
      value    AttributeValue }

    AttributeType ::= OBJECT IDENTIFIER

    AttributeValue ::= ANY -- DEFINED BY AttributeType

  RFC 5280 4.1.2.4:
    The Name describes a hierarchical name composed of attributes, such
    as country name, and corresponding values, such as US.  The type of
    the component AttributeValue is determined by the AttributeType; in
    general it will be a DirectoryString.
  -/
  value : Node
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  AttributeTypeAndValue ::= SEQUENCE {
    type     AttributeType,
    value    AttributeValue }

  AttributeType ::= OBJECT IDENTIFIER

  AttributeValue ::= ANY -- DEFINED BY AttributeType

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def ATV.der (a : ATV) : Node := seqDer [oidDer a.type, a.value]

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  RelativeDistinguishedName ::=
    SET SIZE (1..MAX) OF AttributeTypeAndValue
-/
/-- RelativeDistinguishedName ::= SET SIZE (1..MAX) OF AttributeTypeAndValue -/
abbrev RDN := List ATV

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  The issuer field identifies the entity that has signed and issued the
  certificate.  The issuer field MUST contain a non-empty distinguished
  name (DN).  The issuer field is defined as the X.501 type Name
  [X.501].  Name is defined by the following ASN.1 structures:

RFC 5280 4.1.2.4:
  Name ::= CHOICE { -- only one possibility for now --
    rdnSequence  RDNSequence }

RFC 5280 4.1.2.4:
  RDNSequence ::= SEQUENCE OF RelativeDistinguishedName

RFC 5280 Appendix A.1:
  Name ::= CHOICE { -- only one possibility for now --
        rdnSequence  RDNSequence }

  RDNSequence ::= SEQUENCE OF RelativeDistinguishedName

  DistinguishedName ::=   RDNSequence

  RelativeDistinguishedName ::= SET SIZE (1..MAX) OF AttributeTypeAndValue
-/
/-- Name ::= CHOICE { rdnSequence RDNSequence } (4.1.2.4). -/
abbrev DName := List RDN

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  RelativeDistinguishedName ::=
    SET SIZE (1..MAX) OF AttributeTypeAndValue

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
-- Also ITU-T X.690 clause 11.6 (not an RFC; its text is not quoted here).
def rdnDer (r : RDN) : Node := setDer (r.map ATV.der)
/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  Name ::= CHOICE { -- only one possibility for now --
    rdnSequence  RDNSequence }

RFC 5280 4.1.2.4:
  RDNSequence ::= SEQUENCE OF RelativeDistinguishedName

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def DName.der (n : DName) : Node := seqDer (n.map rdnDer)

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  RelativeDistinguishedName ::=
    SET SIZE (1..MAX) OF AttributeTypeAndValue

RFC 5280 4.1.2.4:
  AttributeTypeAndValue ::= SEQUENCE {
    type     AttributeType,
    value    AttributeValue }

  AttributeType ::= OBJECT IDENTIFIER

  AttributeValue ::= ANY -- DEFINED BY AttributeType
-/
-- Also ITU-T X.690 clause 11.6 (not an RFC; its text is not quoted here).
def RDN.Syntax (r : RDN) : Prop :=
  r ≠ [] ∧ (∀ a ∈ r, a.type.valid) ∧ SetOfOrder .der (r.map ATV.der)

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  Name ::= CHOICE { -- only one possibility for now --
    rdnSequence  RDNSequence }

RFC 5280 4.1.2.4:
  RDNSequence ::= SEQUENCE OF RelativeDistinguishedName

RFC 5280 4.1.2.4:
  RelativeDistinguishedName ::=
    SET SIZE (1..MAX) OF AttributeTypeAndValue
-/
def DName.Syntax (n : DName) : Prop := ∀ r ∈ n, RDN.Syntax r

/- RFC text (verbatim):
RFC 5280 4.1:
  Time ::= CHOICE {
       utcTime        UTCTime,
       generalTime    GeneralizedTime }

RFC 5280 4.1.2.5:
  The certificate validity period is the time interval during which the
  CA warrants that it will maintain information about the status of the
  certificate.  The field is represented as a SEQUENCE of two dates:
  the date on which the certificate validity period begins (notBefore)
  and the date on which the certificate validity period ends
  (notAfter).  Both notBefore and notAfter may be encoded as UTCTime or
  GeneralizedTime.
-/
/-- Time ::= CHOICE { utcTime UTCTime, generalTime GeneralizedTime } -/
inductive Time where
  /- RFC text (verbatim):
  RFC 5280 4.1:
    Time ::= CHOICE {
         utcTime        UTCTime,
         generalTime    GeneralizedTime }

  RFC 5280 4.1.2.5.1:
    For the purposes of this profile, UTCTime values MUST be expressed in
    Greenwich Mean Time (Zulu) and MUST include seconds (i.e., times are
    YYMMDDHHMMSSZ), even where the number of seconds is zero.  Conforming
    systems MUST interpret the year field (YY) as follows:

       Where YY is greater than or equal to 50, the year SHALL be
       interpreted as 19YY; and

       Where YY is less than 50, the year SHALL be interpreted as 20YY.
  -/
  | utc (d : DateTime)
  /- RFC text (verbatim):
  RFC 5280 4.1:
    Time ::= CHOICE {
         utcTime        UTCTime,
         generalTime    GeneralizedTime }

  RFC 5280 4.1.2.5.2:
    For the purposes of this profile, GeneralizedTime values MUST be
    expressed in Greenwich Mean Time (Zulu) and MUST include seconds
    (i.e., times are YYYYMMDDHHMMSSZ), even where the number of seconds
    is zero.  GeneralizedTime values MUST NOT include fractional seconds.
  -/
  | gen (d : DateTime)
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.1:
  Time ::= CHOICE {
       utcTime        UTCTime,
       generalTime    GeneralizedTime }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
-- Also ITU-T X.690 clause 11.7 and clause 11.8 (not an RFC; its text is not quoted here).
def Time.der : Time → Node
  | .utc d => .prim (Tag.univ 23) (utcContent d)
  | .gen d => .prim (Tag.univ 24) (genContent d)

/- RFC text (verbatim):
RFC 5280 4.1.2.5.1:
  For the purposes of this profile, UTCTime values MUST be expressed in
  Greenwich Mean Time (Zulu) and MUST include seconds (i.e., times are
  YYMMDDHHMMSSZ), even where the number of seconds is zero.  Conforming
  systems MUST interpret the year field (YY) as follows:

     Where YY is greater than or equal to 50, the year SHALL be
     interpreted as 19YY; and

     Where YY is less than 50, the year SHALL be interpreted as 20YY.

RFC 5280 4.1.2.5.2:
  For the purposes of this profile, GeneralizedTime values MUST be
  expressed in Greenwich Mean Time (Zulu) and MUST include seconds
  (i.e., times are YYYYMMDDHHMMSSZ), even where the number of seconds
  is zero.  GeneralizedTime values MUST NOT include fractional seconds.
-/
def Time.Syntax : Time → Prop
  | .utc d => UtcOk d
  | .gen d => DateTime.Valid d

/- No RFC rule: accessor for the date and time of either choice -/
def Time.dateTime : Time → DateTime
  | .utc d => d
  | .gen d => d

/- RFC text (verbatim):
RFC 5280 4.1:
  Validity ::= SEQUENCE {
       notBefore      Time,
       notAfter       Time }

RFC 5280 4.1.2.5:
  The certificate validity period is the time interval during which the
  CA warrants that it will maintain information about the status of the
  certificate.  The field is represented as a SEQUENCE of two dates:
  the date on which the certificate validity period begins (notBefore)
  and the date on which the certificate validity period ends
  (notAfter).  Both notBefore and notAfter may be encoded as UTCTime or
  GeneralizedTime.

RFC 5280 4.1.2.5:
  The validity period for a certificate is the period of time from
  notBefore through notAfter, inclusive.
-/
structure Validity where
  /- RFC text (verbatim):
  RFC 5280 4.1.2.5:
    The certificate validity period is the time interval during which the
    CA warrants that it will maintain information about the status of the
    certificate.  The field is represented as a SEQUENCE of two dates:
    the date on which the certificate validity period begins (notBefore)
    and the date on which the certificate validity period ends
    (notAfter).  Both notBefore and notAfter may be encoded as UTCTime or
    GeneralizedTime.

  RFC 5280 4.1.2.5:
    The validity period for a certificate is the period of time from
    notBefore through notAfter, inclusive.
  -/
  notBefore : Time
  /- RFC text (verbatim):
  RFC 5280 4.1.2.5:
    The certificate validity period is the time interval during which the
    CA warrants that it will maintain information about the status of the
    certificate.  The field is represented as a SEQUENCE of two dates:
    the date on which the certificate validity period begins (notBefore)
    and the date on which the certificate validity period ends
    (notAfter).  Both notBefore and notAfter may be encoded as UTCTime or
    GeneralizedTime.

  RFC 5280 4.1.2.5:
    The validity period for a certificate is the period of time from
    notBefore through notAfter, inclusive.
  -/
  notAfter : Time
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.1:
  Validity ::= SEQUENCE {
       notBefore      Time,
       notAfter       Time }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def Validity.der (v : Validity) : Node := seqDer [v.notBefore.der, v.notAfter.der]

/- RFC text (verbatim):
RFC 5280 4.1:
  SubjectPublicKeyInfo  ::=  SEQUENCE  {
       algorithm            AlgorithmIdentifier,
       subjectPublicKey     BIT STRING  }

RFC 5280 4.1.2.7:
  This field is used to carry the public key and identify the algorithm
  with which the key is used (e.g., RSA, DSA, or Diffie-Hellman).  The
  algorithm is identified using the AlgorithmIdentifier structure
  specified in Section 4.1.1.2.  The object identifiers for the
  supported algorithms and the methods for encoding the public key
  materials (public key and parameters) are specified in [RFC3279],
  [RFC4055], and [RFC4491].
-/
structure SubjectPublicKeyInfo where
  /- RFC text (verbatim):
  RFC 5280 4.1.2.7:
    This field is used to carry the public key and identify the algorithm
    with which the key is used (e.g., RSA, DSA, or Diffie-Hellman).  The
    algorithm is identified using the AlgorithmIdentifier structure
    specified in Section 4.1.1.2.  The object identifiers for the
    supported algorithms and the methods for encoding the public key
    materials (public key and parameters) are specified in [RFC3279],
    [RFC4055], and [RFC4491].
  -/
  algorithm : AlgorithmIdentifier
  /- RFC text (verbatim):
  RFC 5280 4.1:
    SubjectPublicKeyInfo  ::=  SEQUENCE  {
         algorithm            AlgorithmIdentifier,
         subjectPublicKey     BIT STRING  }

  RFC 5280 4.1.2.7:
    This field is used to carry the public key and identify the algorithm
    with which the key is used (e.g., RSA, DSA, or Diffie-Hellman).  The
    algorithm is identified using the AlgorithmIdentifier structure
    specified in Section 4.1.1.2.  The object identifiers for the
    supported algorithms and the methods for encoding the public key
    materials (public key and parameters) are specified in [RFC3279],
    [RFC4055], and [RFC4491].
  -/
  subjectPublicKey : List Bool
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.1:
  SubjectPublicKeyInfo  ::=  SEQUENCE  {
       algorithm            AlgorithmIdentifier,
       subjectPublicKey     BIT STRING  }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def SubjectPublicKeyInfo.der (s : SubjectPublicKeyInfo) : Node :=
  seqDer [s.algorithm.der, bitsDer s.subjectPublicKey]

/- RFC text (verbatim):
RFC 5280 4.1:
  Extension  ::=  SEQUENCE  {
       extnID      OBJECT IDENTIFIER,
       critical    BOOLEAN DEFAULT FALSE,
       extnValue   OCTET STRING
                   -- contains the DER encoding of an ASN.1 value
                   -- corresponding to the extension type identified
                   -- by extnID
       }

RFC 5280 4.2:
  Each extension includes an OID and an ASN.1 structure.  When an
  extension appears in a certificate, the OID appears as the field
  extnID and the corresponding ASN.1 DER encoded structure is the value
  of the octet string extnValue.  A certificate MUST NOT include more
  than one instance of a particular extension.  For example, a
  certificate may contain only one authority key identifier extension
  (Section 4.2.1.1).  An extension includes the boolean critical, with
  a default value of FALSE.  The text for each extension specifies the
  acceptable values for the critical field for CAs conforming to this
  profile.
-/
/-- Extension (4.1, 4.2): critical is BOOLEAN DEFAULT FALSE, so DER omits it
when false (X.690 11.5). extnValue holds the DER encoding of the
extension's own type. -/
structure Extension where
  /- RFC text (verbatim):
  RFC 5280 4.1:
    Extension  ::=  SEQUENCE  {
         extnID      OBJECT IDENTIFIER,
         critical    BOOLEAN DEFAULT FALSE,
         extnValue   OCTET STRING
                     -- contains the DER encoding of an ASN.1 value
                     -- corresponding to the extension type identified
                     -- by extnID
         }

  RFC 5280 4.2:
    Each extension includes an OID and an ASN.1 structure.  When an
    extension appears in a certificate, the OID appears as the field
    extnID and the corresponding ASN.1 DER encoded structure is the value
    of the octet string extnValue.  A certificate MUST NOT include more
    than one instance of a particular extension.  For example, a
    certificate may contain only one authority key identifier extension
    (Section 4.2.1.1).  An extension includes the boolean critical, with
    a default value of FALSE.  The text for each extension specifies the
    acceptable values for the critical field for CAs conforming to this
    profile.
  -/
  extnID : Oid
  /- RFC text (verbatim):
  RFC 5280 4.1:
    Extension  ::=  SEQUENCE  {
         extnID      OBJECT IDENTIFIER,
         critical    BOOLEAN DEFAULT FALSE,
         extnValue   OCTET STRING
                     -- contains the DER encoding of an ASN.1 value
                     -- corresponding to the extension type identified
                     -- by extnID
         }

  RFC 5280 4.2:
    The extensions defined for X.509 v3 certificates provide methods for
    associating additional attributes with users or public keys and for
    managing relationships between CAs.  The X.509 v3 certificate format
    also allows communities to define private extensions to carry
    information unique to those communities.  Each extension in a
    certificate is designated as either critical or non-critical.  A
    certificate-using system MUST reject the certificate if it encounters
    a critical extension it does not recognize or a critical extension
    that contains information that it cannot process.  A non-critical
    extension MAY be ignored if it is not recognized, but MUST be
    processed if it is recognized.  The following sections present
    recommended extensions used within Internet certificates and standard
    locations for information.  Communities may elect to use additional
    extensions; however, caution ought to be exercised in adopting any
    critical extensions in certificates that might prevent use in a
    general context.

  RFC 5280 4.2:
    Each extension includes an OID and an ASN.1 structure.  When an
    extension appears in a certificate, the OID appears as the field
    extnID and the corresponding ASN.1 DER encoded structure is the value
    of the octet string extnValue.  A certificate MUST NOT include more
    than one instance of a particular extension.  For example, a
    certificate may contain only one authority key identifier extension
    (Section 4.2.1.1).  An extension includes the boolean critical, with
    a default value of FALSE.  The text for each extension specifies the
    acceptable values for the critical field for CAs conforming to this
    profile.
  -/
  critical : Bool
  /- RFC text (verbatim):
  RFC 5280 4.1:
    Extension  ::=  SEQUENCE  {
         extnID      OBJECT IDENTIFIER,
         critical    BOOLEAN DEFAULT FALSE,
         extnValue   OCTET STRING
                     -- contains the DER encoding of an ASN.1 value
                     -- corresponding to the extension type identified
                     -- by extnID
         }

  RFC 5280 4.2:
    Each extension includes an OID and an ASN.1 structure.  When an
    extension appears in a certificate, the OID appears as the field
    extnID and the corresponding ASN.1 DER encoded structure is the value
    of the octet string extnValue.  A certificate MUST NOT include more
    than one instance of a particular extension.  For example, a
    certificate may contain only one authority key identifier extension
    (Section 4.2.1.1).  An extension includes the boolean critical, with
    a default value of FALSE.  The text for each extension specifies the
    acceptable values for the critical field for CAs conforming to this
    profile.
  -/
  extnValue : Bytes
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.1:
  Extension  ::=  SEQUENCE  {
       extnID      OBJECT IDENTIFIER,
       critical    BOOLEAN DEFAULT FALSE,
       extnValue   OCTET STRING
                   -- contains the DER encoding of an ASN.1 value
                   -- corresponding to the extension type identified
                   -- by extnID
       }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
-- Also ITU-T X.690 clause 11.5 (not an RFC; its text is not quoted here).
def Extension.der (e : Extension) : Node :=
  seqDer ([oidDer e.extnID] ++ (if e.critical then [boolDer true] else []) ++ [octetsDer e.extnValue])

/- RFC text (verbatim):
RFC 5280 4.1:
  TBSCertificate  ::=  SEQUENCE  {
       version         [0]  EXPLICIT Version DEFAULT v1,
       serialNumber         CertificateSerialNumber,
       signature            AlgorithmIdentifier,
       issuer               Name,
       validity             Validity,
       subject              Name,
       subjectPublicKeyInfo SubjectPublicKeyInfo,
       issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,
                            -- If present, version MUST be v2 or v3
       subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL,
                            -- If present, version MUST be v2 or v3
       extensions      [3]  EXPLICIT Extensions OPTIONAL
                            -- If present, version MUST be v3
       }

RFC 5280 4.1:
  Version  ::=  INTEGER  {  v1(0), v2(1), v3(2)  }

RFC 5280 4.1:
  CertificateSerialNumber  ::=  INTEGER

RFC 5280 4.1:
  UniqueIdentifier  ::=  BIT STRING

RFC 5280 4.1:
  Extensions  ::=  SEQUENCE SIZE (1..MAX) OF Extension

RFC 5280 4.1.2:
  The sequence TBSCertificate contains information associated with the
  subject of the certificate and the CA that issued it.  Every
  TBSCertificate contains the names of the subject and issuer, a public
  key associated with the subject, a validity period, a version number,
  and a serial number; some MAY contain optional unique identifier
  fields.  The remainder of this section describes the syntax and
  semantics of these fields.  A TBSCertificate usually includes
  extensions.  Extensions for the Internet PKI are described in Section
  4.2.
-/
/-- TBSCertificate (4.1, 4.1.2). `version` is the INTEGER value (v1 = 0,
v2 = 1, v3 = 2); [0] EXPLICIT Version DEFAULT v1, so DER omits it when 0. -/
structure TBSCertificate where
  /- RFC text (verbatim):
  RFC 5280 4.1:
    TBSCertificate  ::=  SEQUENCE  {
         version         [0]  EXPLICIT Version DEFAULT v1,
         serialNumber         CertificateSerialNumber,
         signature            AlgorithmIdentifier,
         issuer               Name,
         validity             Validity,
         subject              Name,
         subjectPublicKeyInfo SubjectPublicKeyInfo,
         issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,
                              -- If present, version MUST be v2 or v3
         subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL,
                              -- If present, version MUST be v2 or v3
         extensions      [3]  EXPLICIT Extensions OPTIONAL
                              -- If present, version MUST be v3
         }

  RFC 5280 4.1:
    Version  ::=  INTEGER  {  v1(0), v2(1), v3(2)  }

  RFC 5280 4.1.2.1:
    This field describes the version of the encoded certificate.  When
    extensions are used, as expected in this profile, version MUST be 3
    (value is 2).  If no extensions are present, but a UniqueIdentifier
    is present, the version SHOULD be 2 (value is 1); however, the
    version MAY be 3.  If only basic fields are present, the version
    SHOULD be 1 (the value is omitted from the certificate as the default
    value); however, the version MAY be 2 or 3.

  RFC 5280 4.1.2.1:
    Implementations SHOULD be prepared to accept any version certificate.
    At a minimum, conforming implementations MUST recognize version 3
    certificates.
  -/
  version : Int
  /- RFC text (verbatim):
  RFC 5280 4.1:
    CertificateSerialNumber  ::=  INTEGER

  RFC 5280 4.1.2.2:
    The serial number MUST be a positive integer assigned by the CA to
    each certificate.  It MUST be unique for each certificate issued by a
    given CA (i.e., the issuer name and serial number identify a unique
    certificate).  CAs MUST force the serialNumber to be a non-negative
    integer.

  RFC 5280 4.1.2.2:
    Given the uniqueness requirements above, serial numbers can be
    expected to contain long integers.  Certificate users MUST be able to
    handle serialNumber values up to 20 octets.  Conforming CAs MUST NOT
    use serialNumber values longer than 20 octets.
  -/
  serialNumber : Int
  /- RFC text (verbatim):
  RFC 5280 4.1.2.3:
    This field contains the algorithm identifier for the algorithm used
    by the CA to sign the certificate.

  RFC 5280 4.1.2.3:
    This field MUST contain the same algorithm identifier as the
    signatureAlgorithm field in the sequence Certificate (Section
    4.1.1.2).  The contents of the optional parameters field will vary
    according to the algorithm identified.  [RFC3279], [RFC4055], and
    [RFC4491] list supported signature algorithms, but other signature
    algorithms MAY also be supported.
  -/
  signature : AlgorithmIdentifier
  /- RFC text (verbatim):
  RFC 5280 4.1.2.4:
    The issuer field identifies the entity that has signed and issued the
    certificate.  The issuer field MUST contain a non-empty distinguished
    name (DN).  The issuer field is defined as the X.501 type Name
    [X.501].  Name is defined by the following ASN.1 structures:
  -/
  issuer : DName
  /- RFC text (verbatim):
  RFC 5280 4.1.2.5:
    The certificate validity period is the time interval during which the
    CA warrants that it will maintain information about the status of the
    certificate.  The field is represented as a SEQUENCE of two dates:
    the date on which the certificate validity period begins (notBefore)
    and the date on which the certificate validity period ends
    (notAfter).  Both notBefore and notAfter may be encoded as UTCTime or
    GeneralizedTime.
  -/
  validity : Validity
  /- RFC text (verbatim):
  RFC 5280 4.1.2.6:
    The subject field identifies the entity associated with the public
    key stored in the subject public key field.  The subject name MAY be
    carried in the subject field and/or the subjectAltName extension.  If
    the subject is a CA (e.g., the basic constraints extension, as
    discussed in Section 4.2.1.9, is present and the value of cA is
    TRUE), then the subject field MUST be populated with a non-empty
    distinguished name matching the contents of the issuer field (Section
    4.1.2.4) in all certificates issued by the subject CA.  If the
    subject is a CRL issuer (e.g., the key usage extension, as discussed
    in Section 4.2.1.3, is present and the value of cRLSign is TRUE),
    then the subject field MUST be populated with a non-empty
    distinguished name matching the contents of the issuer field (Section
    5.1.2.3) in all CRLs issued by the subject CRL issuer.  If subject
    naming information is present only in the subjectAltName extension
    (e.g., a key bound only to an email address or URI), then the subject
    name MUST be an empty sequence and the subjectAltName extension MUST
    be critical.

  RFC 5280 4.1.2.6:
    The subject field is defined as the X.501 type Name.  Implementation
    requirements for this field are those defined for the issuer field
    (Section 4.1.2.4).  Implementations of this specification MUST be
    prepared to receive subject names containing the attribute types
    required for the issuer field.  Implementations of this specification
    SHOULD be prepared to receive subject names containing the
    recommended attribute types for the issuer field.  The syntax and
    associated object identifiers (OIDs) for these attribute types are
    provided in the ASN.1 modules in Appendix A.  Implementations of this
    specification MAY use the comparison rules in Section 7.1 to process
    unfamiliar attribute types (i.e., for name chaining) whose attribute
    values use one of the encoding options from DirectoryString.  Binary
    comparison should be used when unfamiliar attribute types include
    attribute values with encoding options other than those found in
    DirectoryString.  This allows implementations to process certificates
    with unfamiliar attributes in the subject name.
  -/
  subject : DName
  /- RFC text (verbatim):
  RFC 5280 4.1.2.7:
    This field is used to carry the public key and identify the algorithm
    with which the key is used (e.g., RSA, DSA, or Diffie-Hellman).  The
    algorithm is identified using the AlgorithmIdentifier structure
    specified in Section 4.1.1.2.  The object identifiers for the
    supported algorithms and the methods for encoding the public key
    materials (public key and parameters) are specified in [RFC3279],
    [RFC4055], and [RFC4491].
  -/
  subjectPublicKeyInfo : SubjectPublicKeyInfo
  /- RFC text (verbatim):
  RFC 5280 4.1:
    TBSCertificate  ::=  SEQUENCE  {
         version         [0]  EXPLICIT Version DEFAULT v1,
         serialNumber         CertificateSerialNumber,
         signature            AlgorithmIdentifier,
         issuer               Name,
         validity             Validity,
         subject              Name,
         subjectPublicKeyInfo SubjectPublicKeyInfo,
         issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,
                              -- If present, version MUST be v2 or v3
         subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL,
                              -- If present, version MUST be v2 or v3
         extensions      [3]  EXPLICIT Extensions OPTIONAL
                              -- If present, version MUST be v3
         }

  RFC 5280 4.1:
    UniqueIdentifier  ::=  BIT STRING

  RFC 5280 4.1.2.8:
    These fields MUST only appear if the version is 2 or 3 (Section
    4.1.2.1).  These fields MUST NOT appear if the version is 1.  The
    subject and issuer unique identifiers are present in the certificate
    to handle the possibility of reuse of subject and/or issuer names
    over time.  This profile RECOMMENDS that names not be reused for
    different entities and that Internet certificates not make use of
    unique identifiers.  CAs conforming to this profile MUST NOT generate
    certificates with unique identifiers.  Applications conforming to
    this profile SHOULD be capable of parsing certificates that include
    unique identifiers, but there are no processing requirements
    associated with the unique identifiers.
  -/
  issuerUniqueID : Option (List Bool)
  /- RFC text (verbatim):
  RFC 5280 4.1:
    TBSCertificate  ::=  SEQUENCE  {
         version         [0]  EXPLICIT Version DEFAULT v1,
         serialNumber         CertificateSerialNumber,
         signature            AlgorithmIdentifier,
         issuer               Name,
         validity             Validity,
         subject              Name,
         subjectPublicKeyInfo SubjectPublicKeyInfo,
         issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,
                              -- If present, version MUST be v2 or v3
         subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL,
                              -- If present, version MUST be v2 or v3
         extensions      [3]  EXPLICIT Extensions OPTIONAL
                              -- If present, version MUST be v3
         }

  RFC 5280 4.1:
    UniqueIdentifier  ::=  BIT STRING

  RFC 5280 4.1.2.8:
    These fields MUST only appear if the version is 2 or 3 (Section
    4.1.2.1).  These fields MUST NOT appear if the version is 1.  The
    subject and issuer unique identifiers are present in the certificate
    to handle the possibility of reuse of subject and/or issuer names
    over time.  This profile RECOMMENDS that names not be reused for
    different entities and that Internet certificates not make use of
    unique identifiers.  CAs conforming to this profile MUST NOT generate
    certificates with unique identifiers.  Applications conforming to
    this profile SHOULD be capable of parsing certificates that include
    unique identifiers, but there are no processing requirements
    associated with the unique identifiers.
  -/
  subjectUniqueID : Option (List Bool)
  /- RFC text (verbatim):
  RFC 5280 4.1:
    Extensions  ::=  SEQUENCE SIZE (1..MAX) OF Extension

  RFC 5280 4.1.2.9:
    This field MUST only appear if the version is 3 (Section 4.1.2.1).
    If present, this field is a SEQUENCE of one or more certificate
    extensions.  The format and content of certificate extensions in the
    Internet PKI are defined in Section 4.2.
  -/
  extensions : Option (List Extension)
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.1:
  TBSCertificate  ::=  SEQUENCE  {
       version         [0]  EXPLICIT Version DEFAULT v1,
       serialNumber         CertificateSerialNumber,
       signature            AlgorithmIdentifier,
       issuer               Name,
       validity             Validity,
       subject              Name,
       subjectPublicKeyInfo SubjectPublicKeyInfo,
       issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,
                            -- If present, version MUST be v2 or v3
       subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL,
                            -- If present, version MUST be v2 or v3
       extensions      [3]  EXPLICIT Extensions OPTIONAL
                            -- If present, version MUST be v3
       }

RFC 5280 4.1:
  Version  ::=  INTEGER  {  v1(0), v2(1), v3(2)  }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
-- Also ITU-T X.690 clause 11.5 (not an RFC; its text is not quoted here).
def TBSCertificate.der (t : TBSCertificate) : Node :=
  seqDer (
    (if t.version = 0 then [] else [.cons (Tag.ctx 0) [intDer t.version]]) ++
    [intDer t.serialNumber, t.signature.der, t.issuer.der, t.validity.der, t.subject.der,
      t.subjectPublicKeyInfo.der] ++
    optDer t.issuerUniqueID (fun b => .prim (Tag.ctx 1) (bitContent b)) ++
    optDer t.subjectUniqueID (fun b => .prim (Tag.ctx 2) (bitContent b)) ++
    optDer t.extensions (fun es => .cons (Tag.ctx 3) [seqDer (es.map Extension.der)]))

/- RFC text (verbatim):
RFC 5280 4.1:
  Certificate  ::=  SEQUENCE  {
       tbsCertificate       TBSCertificate,
       signatureAlgorithm   AlgorithmIdentifier,
       signatureValue       BIT STRING  }

RFC 5280 4.1.1:
  The Certificate is a SEQUENCE of three required fields.  The fields
  are described in detail in the following subsections.
-/
/-- Certificate ::= SEQUENCE { tbsCertificate, signatureAlgorithm, signatureValue } -/
structure Certificate where
  /- RFC text (verbatim):
  RFC 5280 4.1.1.1:
    The field contains the names of the subject and issuer, a public key
    associated with the subject, a validity period, and other associated
    information.  The fields are described in detail in Section 4.1.2;
    the tbsCertificate usually includes extensions, which are described
    in Section 4.2.
  -/
  tbsCertificate : TBSCertificate
  /- RFC text (verbatim):
  RFC 5280 4.1.1.2:
    The signatureAlgorithm field contains the identifier for the
    cryptographic algorithm used by the CA to sign this certificate.
    [RFC3279], [RFC4055], and [RFC4491] list supported signature
    algorithms, but other signature algorithms MAY also be supported.

  RFC 5280 4.1.1.2:
    This field MUST contain the same algorithm identifier as the
    signature field in the sequence tbsCertificate (Section 4.1.2.3).
  -/
  signatureAlgorithm : AlgorithmIdentifier
  /- RFC text (verbatim):
  RFC 5280 4.1.1.3:
    The signatureValue field contains a digital signature computed upon
    the ASN.1 DER encoded tbsCertificate.  The ASN.1 DER encoded
    tbsCertificate is used as the input to the signature function.  This
    signature value is encoded as a BIT STRING and included in the
    signature field.  The details of this process are specified for each
    of the algorithms listed in [RFC3279], [RFC4055], and [RFC4491].
  -/
  signatureValue : List Bool
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.1:
  Certificate  ::=  SEQUENCE  {
       tbsCertificate       TBSCertificate,
       signatureAlgorithm   AlgorithmIdentifier,
       signatureValue       BIT STRING  }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.

RFC 5280 4.1.1.3:
  The signatureValue field contains a digital signature computed upon
  the ASN.1 DER encoded tbsCertificate.  The ASN.1 DER encoded
  tbsCertificate is used as the input to the signature function.  This
  signature value is encoded as a BIT STRING and included in the
  signature field.  The details of this process are specified for each
  of the algorithms listed in [RFC3279], [RFC4055], and [RFC4491].
-/
-- Also ITU-T X.690 clause 10 and clause 11 (not an RFC; its text is not quoted here).
def Certificate.der (c : Certificate) : Node :=
  seqDer [c.tbsCertificate.der, c.signatureAlgorithm.der, bitsDer c.signatureValue]

/- RFC text (verbatim):
RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.

RFC 5280 4.1:
  Certificate  ::=  SEQUENCE  {
       tbsCertificate       TBSCertificate,
       signatureAlgorithm   AlgorithmIdentifier,
       signatureValue       BIT STRING  }

RFC 5280 4.1:
  TBSCertificate  ::=  SEQUENCE  {
       version         [0]  EXPLICIT Version DEFAULT v1,
       serialNumber         CertificateSerialNumber,
       signature            AlgorithmIdentifier,
       issuer               Name,
       validity             Validity,
       subject              Name,
       subjectPublicKeyInfo SubjectPublicKeyInfo,
       issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,
                            -- If present, version MUST be v2 or v3
       subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL,
                            -- If present, version MUST be v2 or v3
       extensions      [3]  EXPLICIT Extensions OPTIONAL
                            -- If present, version MUST be v3
       }

RFC 5280 4.1:
  Extensions  ::=  SEQUENCE SIZE (1..MAX) OF Extension

RFC 5280 4.1.2.4:
  RelativeDistinguishedName ::=
    SET SIZE (1..MAX) OF AttributeTypeAndValue

RFC 5280 4.1.2.5.1:
  For the purposes of this profile, UTCTime values MUST be expressed in
  Greenwich Mean Time (Zulu) and MUST include seconds (i.e., times are
  YYMMDDHHMMSSZ), even where the number of seconds is zero.  Conforming
  systems MUST interpret the year field (YY) as follows:

     Where YY is greater than or equal to 50, the year SHALL be
     interpreted as 19YY; and

     Where YY is less than 50, the year SHALL be interpreted as 20YY.

RFC 5280 4.1.2.5.2:
  For the purposes of this profile, GeneralizedTime values MUST be
  expressed in Greenwich Mean Time (Zulu) and MUST include seconds
  (i.e., times are YYYYMMDDHHMMSSZ), even where the number of seconds
  is zero.  GeneralizedTime values MUST NOT include fractional seconds.
-/
-- Also ITU-T X.690 clause 10 and clause 11 (not an RFC; its text is not quoted here).
/-- The value constraints of the ASN.1 types that the encoding itself does
not carry: valid OIDs, SIZE (1..MAX) on Extensions, the SET OF order of each
RDN, the time ranges, and DER well-formedness of every TLV (which covers the
open-type contents and string repertoires). -/
def Certificate.Syntax (c : Certificate) : Prop :=
  let t := c.tbsCertificate
  t.signature.algorithm.valid ∧ c.signatureAlgorithm.algorithm.valid ∧
  t.subjectPublicKeyInfo.algorithm.algorithm.valid ∧
  t.issuer.Syntax ∧ t.subject.Syntax ∧
  t.validity.notBefore.Syntax ∧ t.validity.notAfter.Syntax ∧
  (∀ es, t.extensions = some es → es ≠ [] ∧ ∀ e ∈ es, e.extnID.valid) ∧
  c.der.IsDer held

/-! ## Part 4. Extensions (RFC 5280 4.2, Appendix A.2, implicit tagging) -/

/- RFC text (verbatim):
RFC 5280 4.2.1:
  This section identifies standard certificate extensions defined in
  [X.509] for use in the Internet PKI.  Each extension is associated
  with an OID defined in [X.509].  These OIDs are members of the id-ce
  arc, which is defined by the following:

  id-ce   OBJECT IDENTIFIER ::=  { joint-iso-ccitt(2) ds(5) 29 }

RFC 5280 Appendix A.2:
  -- ISO arc for standard certificate and CRL extensions

  id-ce OBJECT IDENTIFIER  ::=  {joint-iso-ccitt(2) ds(5) 29}
-/
def idCe (n : Nat) : Oid := ⟨[2, 5, 29, n]⟩
/- RFC text (verbatim):
RFC 5280 4.2.2:
  Object identifiers are defined for the private extensions.  The
  object identifiers associated with the private extensions are defined
  under the arc id-pe within the arc id-pkix.  Any future extensions
  defined for the Internet PKI are also expected to be defined under
  the arc id-pe.

     id-pkix  OBJECT IDENTIFIER  ::=
              { iso(1) identified-organization(3) dod(6) internet(1)
                      security(5) mechanisms(5) pkix(7) }

     id-pe  OBJECT IDENTIFIER  ::=  { id-pkix 1 }

RFC 5280 Appendix A.1:
  id-pkix  OBJECT IDENTIFIER  ::=
           { iso(1) identified-organization(3) dod(6) internet(1)
                      security(5) mechanisms(5) pkix(7) }
-/
def idPkix (rest : List Nat) : Oid := ⟨[1, 3, 6, 1, 5, 5, 7] ++ rest⟩

/- RFC text (verbatim):
RFC 5280 4.2.1.1:
  id-ce-authorityKeyIdentifier OBJECT IDENTIFIER ::=  { id-ce 35 }

  AuthorityKeyIdentifier ::= SEQUENCE {
     keyIdentifier             [0] KeyIdentifier           OPTIONAL,
     authorityCertIssuer       [1] GeneralNames            OPTIONAL,
     authorityCertSerialNumber [2] CertificateSerialNumber OPTIONAL  }

  KeyIdentifier ::= OCTET STRING
-/
def oidAuthorityKeyIdentifier : Oid := idCe 35
/- RFC text (verbatim):
RFC 5280 4.2.1.2:
  id-ce-subjectKeyIdentifier OBJECT IDENTIFIER ::=  { id-ce 14 }

  SubjectKeyIdentifier ::= KeyIdentifier
-/
def oidSubjectKeyIdentifier : Oid := idCe 14
/- RFC text (verbatim):
RFC 5280 4.2.1.3:
  id-ce-keyUsage OBJECT IDENTIFIER ::=  { id-ce 15 }

  KeyUsage ::= BIT STRING {
       digitalSignature        (0),
       nonRepudiation          (1), -- recent editions of X.509 have
                            -- renamed this bit to contentCommitment
       keyEncipherment         (2),
       dataEncipherment        (3),
       keyAgreement            (4),
       keyCertSign             (5),
       cRLSign                 (6),
       encipherOnly            (7),
       decipherOnly            (8) }
-/
def oidKeyUsage : Oid := idCe 15
/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  id-ce-certificatePolicies OBJECT IDENTIFIER ::=  { id-ce 32 }

  anyPolicy OBJECT IDENTIFIER ::= { id-ce-certificatePolicies 0 }
-/
def oidCertificatePolicies : Oid := idCe 32
/- RFC text (verbatim):
RFC 5280 4.2.1.5:
  id-ce-policyMappings OBJECT IDENTIFIER ::=  { id-ce 33 }

  PolicyMappings ::= SEQUENCE SIZE (1..MAX) OF SEQUENCE {
       issuerDomainPolicy      CertPolicyId,
       subjectDomainPolicy     CertPolicyId }
-/
def oidPolicyMappings : Oid := idCe 33
/- RFC text (verbatim):
RFC 5280 4.2.1.6:
  id-ce-subjectAltName OBJECT IDENTIFIER ::=  { id-ce 17 }

  SubjectAltName ::= GeneralNames
-/
def oidSubjectAltName : Oid := idCe 17
/- RFC text (verbatim):
RFC 5280 4.2.1.7:
  id-ce-issuerAltName OBJECT IDENTIFIER ::=  { id-ce 18 }

  IssuerAltName ::= GeneralNames
-/
def oidIssuerAltName : Oid := idCe 18
/- RFC text (verbatim):
RFC 5280 4.2.1.8:
  id-ce-subjectDirectoryAttributes OBJECT IDENTIFIER ::=  { id-ce 9 }

  SubjectDirectoryAttributes ::= SEQUENCE SIZE (1..MAX) OF Attribute
-/
def oidSubjectDirectoryAttributes : Oid := idCe 9
/- RFC text (verbatim):
RFC 5280 4.2.1.9:
  id-ce-basicConstraints OBJECT IDENTIFIER ::=  { id-ce 19 }

  BasicConstraints ::= SEQUENCE {
       cA                      BOOLEAN DEFAULT FALSE,
       pathLenConstraint       INTEGER (0..MAX) OPTIONAL }
-/
def oidBasicConstraints : Oid := idCe 19
/- RFC text (verbatim):
RFC 5280 4.2.1.10:
  id-ce-nameConstraints OBJECT IDENTIFIER ::=  { id-ce 30 }

  NameConstraints ::= SEQUENCE {
       permittedSubtrees       [0]     GeneralSubtrees OPTIONAL,
       excludedSubtrees        [1]     GeneralSubtrees OPTIONAL }

  GeneralSubtrees ::= SEQUENCE SIZE (1..MAX) OF GeneralSubtree
  GeneralSubtree ::= SEQUENCE {
       base                    GeneralName,
       minimum         [0]     BaseDistance DEFAULT 0,
       maximum         [1]     BaseDistance OPTIONAL }

  BaseDistance ::= INTEGER (0..MAX)
-/
def oidNameConstraints : Oid := idCe 30
/- RFC text (verbatim):
RFC 5280 4.2.1.11:
  id-ce-policyConstraints OBJECT IDENTIFIER ::=  { id-ce 36 }

  PolicyConstraints ::= SEQUENCE {
       requireExplicitPolicy           [0] SkipCerts OPTIONAL,
       inhibitPolicyMapping            [1] SkipCerts OPTIONAL }

  SkipCerts ::= INTEGER (0..MAX)
-/
def oidPolicyConstraints : Oid := idCe 36
/- RFC text (verbatim):
RFC 5280 4.2.1.12:
  id-ce-extKeyUsage OBJECT IDENTIFIER ::= { id-ce 37 }

  ExtKeyUsageSyntax ::= SEQUENCE SIZE (1..MAX) OF KeyPurposeId

  KeyPurposeId ::= OBJECT IDENTIFIER
-/
def oidExtKeyUsage : Oid := idCe 37
/- RFC text (verbatim):
RFC 5280 4.2.1.13:
  id-ce-cRLDistributionPoints OBJECT IDENTIFIER ::=  { id-ce 31 }

  CRLDistributionPoints ::= SEQUENCE SIZE (1..MAX) OF DistributionPoint

  DistributionPoint ::= SEQUENCE {
       distributionPoint       [0]     DistributionPointName OPTIONAL,
       reasons                 [1]     ReasonFlags OPTIONAL,
       cRLIssuer               [2]     GeneralNames OPTIONAL }

  DistributionPointName ::= CHOICE {
       fullName                [0]     GeneralNames,
       nameRelativeToCRLIssuer [1]     RelativeDistinguishedName }
-/
def oidCrlDistributionPoints : Oid := idCe 31
/- RFC text (verbatim):
RFC 5280 4.2.1.14:
  id-ce-inhibitAnyPolicy OBJECT IDENTIFIER ::=  { id-ce 54 }

  InhibitAnyPolicy ::= SkipCerts

  SkipCerts ::= INTEGER (0..MAX)
-/
def oidInhibitAnyPolicy : Oid := idCe 54
/- RFC text (verbatim):
RFC 5280 4.2.1.15:
  id-ce-freshestCRL OBJECT IDENTIFIER ::=  { id-ce 46 }

  FreshestCRL ::= CRLDistributionPoints
-/
def oidFreshestCrl : Oid := idCe 46
/- RFC text (verbatim):
RFC 5280 4.2.2:
  Object identifiers are defined for the private extensions.  The
  object identifiers associated with the private extensions are defined
  under the arc id-pe within the arc id-pkix.  Any future extensions
  defined for the Internet PKI are also expected to be defined under
  the arc id-pe.

     id-pkix  OBJECT IDENTIFIER  ::=
              { iso(1) identified-organization(3) dod(6) internet(1)
                      security(5) mechanisms(5) pkix(7) }

     id-pe  OBJECT IDENTIFIER  ::=  { id-pkix 1 }

RFC 5280 4.2.2.1:
  id-pe-authorityInfoAccess OBJECT IDENTIFIER ::= { id-pe 1 }

  AuthorityInfoAccessSyntax  ::=
          SEQUENCE SIZE (1..MAX) OF AccessDescription

  AccessDescription  ::=  SEQUENCE {
          accessMethod          OBJECT IDENTIFIER,
          accessLocation        GeneralName  }

  id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }

  id-ad-caIssuers OBJECT IDENTIFIER ::= { id-ad 2 }

  id-ad-ocsp OBJECT IDENTIFIER ::= { id-ad 1 }
-/
def oidAuthorityInfoAccess : Oid := idPkix [1, 1]
/- RFC text (verbatim):
RFC 5280 4.2.2:
  Object identifiers are defined for the private extensions.  The
  object identifiers associated with the private extensions are defined
  under the arc id-pe within the arc id-pkix.  Any future extensions
  defined for the Internet PKI are also expected to be defined under
  the arc id-pe.

     id-pkix  OBJECT IDENTIFIER  ::=
              { iso(1) identified-organization(3) dod(6) internet(1)
                      security(5) mechanisms(5) pkix(7) }

     id-pe  OBJECT IDENTIFIER  ::=  { id-pkix 1 }

RFC 5280 4.2.2.2:
  id-pe-subjectInfoAccess OBJECT IDENTIFIER ::= { id-pe 11 }

  SubjectInfoAccessSyntax  ::=
          SEQUENCE SIZE (1..MAX) OF AccessDescription

  AccessDescription  ::=  SEQUENCE {
          accessMethod          OBJECT IDENTIFIER,
          accessLocation        GeneralName  }
-/
def oidSubjectInfoAccess : Oid := idPkix [1, 11]

/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  In an end entity certificate, these policy information terms indicate
  the policy under which the certificate has been issued and the
  purposes for which the certificate may be used.  In a CA certificate,
  these policy information terms limit the set of policies for
  certification paths that include this certificate.  When a CA does
  not wish to limit the set of policies for certification paths that
  include this certificate, it MAY assert the special policy anyPolicy,
  with a value of { 2 5 29 32 0 }.

RFC 5280 4.2.1.4:
  id-ce-certificatePolicies OBJECT IDENTIFIER ::=  { id-ce 32 }

  anyPolicy OBJECT IDENTIFIER ::= { id-ce-certificatePolicies 0 }
-/
/-- anyPolicy (4.2.1.4) -/
def oidAnyPolicy : Oid := ⟨[2, 5, 29, 32, 0]⟩
/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  PolicyQualifierInfo ::= SEQUENCE {
       policyQualifierId  PolicyQualifierId,
       qualifier          ANY DEFINED BY policyQualifierId }

  -- policyQualifierIds for Internet policy qualifiers

  id-qt          OBJECT IDENTIFIER ::=  { id-pkix 2 }
  id-qt-cps      OBJECT IDENTIFIER ::=  { id-qt 1 }
  id-qt-unotice  OBJECT IDENTIFIER ::=  { id-qt 2 }

  PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )

RFC 5280 Appendix A.1:
  -- PKIX arcs

  id-pe OBJECT IDENTIFIER ::= { id-pkix 1 }
          -- arc for private certificate extensions
  id-qt OBJECT IDENTIFIER ::= { id-pkix 2 }
          -- arc for policy qualifier types
  id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }
          -- arc for extended key purpose OIDS
  id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }
          -- arc for access descriptors

RFC 5280 Appendix A.1:
  -- policyQualifierIds for Internet policy qualifiers

  id-qt-cps      OBJECT IDENTIFIER ::=  { id-qt 1 }
        -- OID for CPS qualifier
  id-qt-unotice  OBJECT IDENTIFIER ::=  { id-qt 2 }
        -- OID for user notice qualifier
-/
/-- id-qt-cps, id-qt-unotice (4.2.1.4) -/
def oidQtCps : Oid := idPkix [2, 1]
/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  PolicyQualifierInfo ::= SEQUENCE {
       policyQualifierId  PolicyQualifierId,
       qualifier          ANY DEFINED BY policyQualifierId }

  -- policyQualifierIds for Internet policy qualifiers

  id-qt          OBJECT IDENTIFIER ::=  { id-pkix 2 }
  id-qt-cps      OBJECT IDENTIFIER ::=  { id-qt 1 }
  id-qt-unotice  OBJECT IDENTIFIER ::=  { id-qt 2 }

  PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )

RFC 5280 Appendix A.1:
  -- PKIX arcs

  id-pe OBJECT IDENTIFIER ::= { id-pkix 1 }
          -- arc for private certificate extensions
  id-qt OBJECT IDENTIFIER ::= { id-pkix 2 }
          -- arc for policy qualifier types
  id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }
          -- arc for extended key purpose OIDS
  id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }
          -- arc for access descriptors

RFC 5280 Appendix A.1:
  -- policyQualifierIds for Internet policy qualifiers

  id-qt-cps      OBJECT IDENTIFIER ::=  { id-qt 1 }
        -- OID for CPS qualifier
  id-qt-unotice  OBJECT IDENTIFIER ::=  { id-qt 2 }
        -- OID for user notice qualifier
-/
def oidQtUnotice : Oid := idPkix [2, 2]
/- RFC text (verbatim):
RFC 5280 4.2.1.12:
  If a CA includes extended key usages to satisfy such applications,
  but does not wish to restrict usages of the key, the CA can include
  the special KeyPurposeId anyExtendedKeyUsage in addition to the
  particular key purposes required by the applications.  Conforming CAs
  SHOULD NOT mark this extension as critical if the anyExtendedKeyUsage
  KeyPurposeId is present.  Applications that require the presence of a
  particular purpose MAY reject certificates that include the
  anyExtendedKeyUsage OID but not the particular OID expected for the
  application.

RFC 5280 4.2.1.12:
  anyExtendedKeyUsage OBJECT IDENTIFIER ::= { id-ce-extKeyUsage 0 }
-/
/-- anyExtendedKeyUsage and id-kp purposes (4.2.1.12) -/
def oidAnyExtendedKeyUsage : Oid := ⟨[2, 5, 29, 37, 0]⟩
/- RFC text (verbatim):
RFC 5280 4.2.1.12:
  id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }

RFC 5280 4.2.1.12:
  id-kp-serverAuth             OBJECT IDENTIFIER ::= { id-kp 1 }
  -- TLS WWW server authentication
  -- Key usage bits that may be consistent: digitalSignature,
  -- keyEncipherment or keyAgreement
-/
def oidKpServerAuth : Oid := idPkix [3, 1]
/- RFC text (verbatim):
RFC 5280 4.2.1.12:
  id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }

RFC 5280 4.2.1.12:
  id-kp-clientAuth             OBJECT IDENTIFIER ::= { id-kp 2 }
  -- TLS WWW client authentication
  -- Key usage bits that may be consistent: digitalSignature
  -- and/or keyAgreement
-/
def oidKpClientAuth : Oid := idPkix [3, 2]
/- RFC text (verbatim):
RFC 5280 4.2.1.12:
  id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }

RFC 5280 4.2.1.12:
  id-kp-codeSigning             OBJECT IDENTIFIER ::= { id-kp 3 }
  -- Signing of downloadable executable code
  -- Key usage bits that may be consistent: digitalSignature
-/
def oidKpCodeSigning : Oid := idPkix [3, 3]
/- RFC text (verbatim):
RFC 5280 4.2.1.12:
  id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }

RFC 5280 4.2.1.12:
  id-kp-emailProtection         OBJECT IDENTIFIER ::= { id-kp 4 }
  -- Email protection
  -- Key usage bits that may be consistent: digitalSignature,
  -- nonRepudiation, and/or (keyEncipherment or keyAgreement)
-/
def oidKpEmailProtection : Oid := idPkix [3, 4]
/- RFC text (verbatim):
RFC 5280 4.2.1.12:
  id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }

RFC 5280 4.2.1.12:
  id-kp-timeStamping            OBJECT IDENTIFIER ::= { id-kp 8 }
  -- Binding the hash of an object to a time
  -- Key usage bits that may be consistent: digitalSignature
  -- and/or nonRepudiation
-/
def oidKpTimeStamping : Oid := idPkix [3, 8]
/- RFC text (verbatim):
RFC 5280 4.2.1.12:
  id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }

RFC 5280 4.2.1.12:
  id-kp-OCSPSigning            OBJECT IDENTIFIER ::= { id-kp 9 }
  -- Signing OCSP responses
  -- Key usage bits that may be consistent: digitalSignature
  -- and/or nonRepudiation
-/
def oidKpOcspSigning : Oid := idPkix [3, 9]
/- RFC text (verbatim):
RFC 5280 4.2.2.1:
  id-pe-authorityInfoAccess OBJECT IDENTIFIER ::= { id-pe 1 }

  AuthorityInfoAccessSyntax  ::=
          SEQUENCE SIZE (1..MAX) OF AccessDescription

  AccessDescription  ::=  SEQUENCE {
          accessMethod          OBJECT IDENTIFIER,
          accessLocation        GeneralName  }

  id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }

  id-ad-caIssuers OBJECT IDENTIFIER ::= { id-ad 2 }

  id-ad-ocsp OBJECT IDENTIFIER ::= { id-ad 1 }

RFC 5280 4.2.2.1:
  The id-ad-ocsp OID is used when revocation information for the
  certificate containing this extension is available using the Online
  Certificate Status Protocol (OCSP) [RFC2560].
-/
/-- Access methods (4.2.2.1, 4.2.2.2) -/
def oidAdOcsp : Oid := idPkix [48, 1]
/- RFC text (verbatim):
RFC 5280 4.2.2.1:
  id-pe-authorityInfoAccess OBJECT IDENTIFIER ::= { id-pe 1 }

  AuthorityInfoAccessSyntax  ::=
          SEQUENCE SIZE (1..MAX) OF AccessDescription

  AccessDescription  ::=  SEQUENCE {
          accessMethod          OBJECT IDENTIFIER,
          accessLocation        GeneralName  }

  id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }

  id-ad-caIssuers OBJECT IDENTIFIER ::= { id-ad 2 }

  id-ad-ocsp OBJECT IDENTIFIER ::= { id-ad 1 }

RFC 5280 4.2.2.1:
  This profile defines two accessMethod OIDs: id-ad-caIssuers and
  id-ad-ocsp.
-/
def oidAdCaIssuers : Oid := idPkix [48, 2]
/- RFC text (verbatim):
RFC 5280 4.2.2.2:
  id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }

  id-ad-caRepository OBJECT IDENTIFIER ::= { id-ad 5 }

  id-ad-timeStamping OBJECT IDENTIFIER ::= { id-ad 3 }

RFC 5280 4.2.2.2:
  The id-ad-timeStamping OID is used when the subject offers
  timestamping services using the Time Stamp Protocol defined in
  [RFC3161].  Where the timestamping services are available via HTTP or
  FTP, accessLocation MUST be a uniformResourceIdentifier.  Where the
  timestamping services are available via electronic mail,
  accessLocation MUST be an rfc822Name.  Where timestamping services
  are available using TCP/IP, the dNSName or iPAddress name forms may
  be used.  The semantics of other name forms of accessLocation (when
  accessMethod is id-ad-timeStamping) are not defined by this
  specification.
-/
def oidAdTimeStamping : Oid := idPkix [48, 3]
/- RFC text (verbatim):
RFC 5280 4.2.2.2:
  id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }

  id-ad-caRepository OBJECT IDENTIFIER ::= { id-ad 5 }

  id-ad-timeStamping OBJECT IDENTIFIER ::= { id-ad 3 }

RFC 5280 4.2.2.2:
  The id-ad-caRepository OID is used when the subject is a CA that
  publishes certificates it issues in a repository.  The accessLocation
  field is defined as a GeneralName, which can take several forms.
-/
def oidAdCaRepository : Oid := idPkix [48, 5]

/- RFC text (verbatim):
RFC 5280 4.2.1:
  This section identifies standard certificate extensions defined in
  [X.509] for use in the Internet PKI.  Each extension is associated
  with an OID defined in [X.509].  These OIDs are members of the id-ce
  arc, which is defined by the following:

  id-ce   OBJECT IDENTIFIER ::=  { joint-iso-ccitt(2) ds(5) 29 }

RFC 5280 4.2.2:
  This section defines two extensions for use in the Internet Public
  Key Infrastructure.  These extensions may be used to direct
  applications to on-line information about the issuer or the subject.
  Each extension contains a sequence of access methods and access
  locations.  The access method is an object identifier that indicates
  the type of information that is available.  The access location is a
  GeneralName that implicitly specifies the location and format of the
  information and the method for obtaining the information.
-/
def knownExtensionOids : List Oid :=
  [oidAuthorityKeyIdentifier, oidSubjectKeyIdentifier, oidKeyUsage, oidCertificatePolicies,
   oidPolicyMappings, oidSubjectAltName, oidIssuerAltName, oidSubjectDirectoryAttributes,
   oidBasicConstraints, oidNameConstraints, oidPolicyConstraints, oidExtKeyUsage,
   oidCrlDistributionPoints, oidInhibitAnyPolicy, oidFreshestCrl, oidAuthorityInfoAccess,
   oidSubjectInfoAccess]

/- RFC text (verbatim):
RFC 5280 4.2:
  At a minimum, applications conforming to this profile MUST recognize
  the following extensions: key usage (Section 4.2.1.3), certificate
  policies (Section 4.2.1.4), subject alternative name (Section
  4.2.1.6), basic constraints (Section 4.2.1.9), name constraints
  (Section 4.2.1.10), policy constraints (Section 4.2.1.11), extended
  key usage (Section 4.2.1.12), and inhibit anyPolicy (Section
  4.2.1.14).
-/
/-- "applications conforming to this profile MUST recognize the following
extensions" (4.2). -/
def mustRecognizeOids : List Oid :=
  [oidKeyUsage, oidCertificatePolicies, oidSubjectAltName, oidBasicConstraints,
   oidNameConstraints, oidPolicyConstraints, oidExtKeyUsage, oidInhibitAnyPolicy]

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
  GeneralName ::= CHOICE {
       otherName                       [0]     OtherName,
       rfc822Name                      [1]     IA5String,
       dNSName                         [2]     IA5String,
       x400Address                     [3]     ORAddress,
       directoryName                   [4]     Name,
       ediPartyName                    [5]     EDIPartyName,
       uniformResourceIdentifier       [6]     IA5String,
       iPAddress                       [7]     OCTET STRING,
       registeredID                    [8]     OBJECT IDENTIFIER }

RFC 5280 Appendix A.2:
  GeneralName ::= CHOICE {
       otherName                 [0]  AnotherName,
       rfc822Name                [1]  IA5String,
       dNSName                   [2]  IA5String,
       x400Address               [3]  ORAddress,
       directoryName             [4]  Name,
       ediPartyName              [5]  EDIPartyName,
       uniformResourceIdentifier [6]  IA5String,
       iPAddress                 [7]  OCTET STRING,
       registeredID              [8]  OBJECT IDENTIFIER }
-/
/-- The name forms of GeneralName (4.2.1.6). -/
inductive NameForm where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    The subjectAltName MAY carry additional name types through the use of
    the otherName field.  The format and semantics of the name are
    indicated through the OBJECT IDENTIFIER in the type-id field.  The
    name itself is conveyed as value field in otherName.  For example,
    Kerberos [RFC4120] format names can be encoded into the otherName,
    using a Kerberos 5 principal name OID and a SEQUENCE of the Realm and
    the PrincipalName.

  RFC 5280 4.2.1.6:
    OtherName ::= SEQUENCE {
         type-id    OBJECT IDENTIFIER,
         value      [0] EXPLICIT ANY DEFINED BY type-id }
  -/
  | otherName
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    When the subjectAltName extension contains an Internet mail address,
    the address MUST be stored in the rfc822Name.  The format of an
    rfc822Name is a "Mailbox" as defined in Section 4.1.2 of [RFC2821].
    A Mailbox has the form "Local-part@Domain".  Note that a Mailbox has
    no phrase (such as a common name) before it, has no comment (text
    surrounded in parentheses) after it, and is not surrounded by "<" and
    ">".  Rules for encoding Internet mail addresses that include
    internationalized domain names are specified in Section 7.5.
  -/
  | rfc822Name
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    When the subjectAltName extension contains a domain name system
    label, the domain name MUST be stored in the dNSName (an IA5String).
    The name MUST be in the "preferred name syntax", as specified by
    Section 3.5 of [RFC1034] and as modified by Section 2.1 of
    [RFC1123].  Note that while uppercase and lowercase letters are
    allowed in domain names, no significance is attached to the case.  In
    addition, while the string " " is a legal domain name, subjectAltName
    extensions with a dNSName of " " MUST NOT be used.  Finally, the use
    of the DNS representation for Internet mail addresses
    (subscriber.example.com instead of subscriber@example.com) MUST NOT
    be used; such identities are to be encoded as rfc822Name.  Rules for
    encoding internationalized domain names are specified in Section 7.2.
  -/
  | dNSName
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }
  -/
  | x400Address
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    When the subjectAltName extension contains a DN in the directoryName,
    the encoding rules are the same as those specified for the issuer
    field in Section 4.1.2.4.  The DN MUST be unique for each subject
    entity certified by the one CA as defined by the issuer field.  A CA
    MAY issue more than one certificate with the same DN to the same
    subject entity.
  -/
  | directoryName
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    EDIPartyName ::= SEQUENCE {
         nameAssigner            [0]     DirectoryString OPTIONAL,
         partyName               [1]     DirectoryString }
  -/
  | ediPartyName
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    When the subjectAltName extension contains a URI, the name MUST be
    stored in the uniformResourceIdentifier (an IA5String).  The name
    MUST NOT be a relative URI, and it MUST follow the URI syntax and
    encoding rules specified in [RFC3986].  The name MUST include both a
    scheme (e.g., "http" or "ftp") and a scheme-specific-part.  URIs that
    include an authority ([RFC3986], Section 3.2) MUST include a fully
    qualified domain name or IP address as the host.  Rules for encoding
    Internationalized Resource Identifiers (IRIs) are specified in
    Section 7.4.
  -/
  | uniformResourceIdentifier
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    When the subjectAltName extension contains an iPAddress, the address
    MUST be stored in the octet string in "network byte order", as
    specified in [RFC791].  The least significant bit (LSB) of each octet
    is the LSB of the corresponding byte in the network address.  For IP
    version 4, as specified in [RFC791], the octet string MUST contain
    exactly four octets.  For IP version 6, as specified in
    [RFC2460], the octet string MUST contain exactly sixteen octets.
  -/
  | iPAddress
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }
  -/
  | registeredID
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 4.2:
  The extensions defined for X.509 v3 certificates provide methods for
  associating additional attributes with users or public keys and for
  managing relationships between CAs.  The X.509 v3 certificate format
  also allows communities to define private extensions to carry
  information unique to those communities.  Each extension in a
  certificate is designated as either critical or non-critical.  A
  certificate-using system MUST reject the certificate if it encounters
  a critical extension it does not recognize or a critical extension
  that contains information that it cannot process.  A non-critical
  extension MAY be ignored if it is not recognized, but MUST be
  processed if it is recognized.  The following sections present
  recommended extensions used within Internet certificates and standard
  locations for information.  Communities may elect to use additional
  extensions; however, caution ought to be exercised in adopting any
  critical extensions in certificates that might prevent use in a
  general context.

RFC 5280 4.2.1.6:
  id-ce-subjectAltName OBJECT IDENTIFIER ::=  { id-ce 17 }

  SubjectAltName ::= GeneralNames

RFC 5280 4.2.1.6:
  GeneralNames ::= SEQUENCE SIZE (1..MAX) OF GeneralName
-/
/-- The places in an extension where a GeneralName appears. -/
inductive NameSite where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    The subject alternative name extension allows identities to be bound
    to the subject of the certificate.  These identities may be included
    in addition to or in place of the identity in the subject field of
    the certificate.  Defined options include an Internet electronic mail
    address, a DNS name, an IP address, and a Uniform Resource Identifier
    (URI).  Other options exist, including completely local definitions.
    Multiple name forms, and multiple instances of each name form, MAY be
    included.  Whenever such identities are to be bound into a
    certificate, the subject alternative name (or issuer alternative
    name) extension MUST be used; however, a DNS name MAY also be
    represented in the subject field using the domainComponent attribute
    as described in Section 4.1.2.4.  Note that where such names are
    represented in the subject field implementations are not required to
    convert them into DNS names.

  RFC 5280 4.2.1.7:
    As with Section 4.2.1.6, this extension is used to associate Internet
    style identities with the certificate issuer.  Issuer alternative
    name MUST be encoded as in 4.2.1.6.  Issuer alternative names are not
    processed as part of the certification path validation algorithm in
    Section 6.  (That is, issuer alternative names are not used in name
    chaining and name constraints are not enforced.)
  -/
  /-- subjectAltName and issuerAltName (4.2.1.6, 4.2.1.7). -/
  | altName
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
    Restrictions are defined in terms of permitted or excluded name
    subtrees.  Any name matching a restriction in the excludedSubtrees
    field is invalid regardless of information appearing in the
    permittedSubtrees.  Conforming CAs MUST mark this extension as
    critical and SHOULD NOT impose name constraints on the x400Address,
    ediPartyName, or registeredID name forms.  Conforming CAs MUST NOT
    issue certificates where name constraints is an empty sequence.  That
    is, either the permittedSubtrees field or the excludedSubtrees MUST
    be present.

  RFC 5280 4.2.1.10:
    id-ce-nameConstraints OBJECT IDENTIFIER ::=  { id-ce 30 }

    NameConstraints ::= SEQUENCE {
         permittedSubtrees       [0]     GeneralSubtrees OPTIONAL,
         excludedSubtrees        [1]     GeneralSubtrees OPTIONAL }

    GeneralSubtrees ::= SEQUENCE SIZE (1..MAX) OF GeneralSubtree
    GeneralSubtree ::= SEQUENCE {
         base                    GeneralName,
         minimum         [0]     BaseDistance DEFAULT 0,
         maximum         [1]     BaseDistance OPTIONAL }

    BaseDistance ::= INTEGER (0..MAX)
  -/
  /-- The base of a name constraint subtree (4.2.1.10). -/
  | constraint
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
    When the distributionPoint field is present, it contains either a
    SEQUENCE of general names or a single value, nameRelativeToCRLIssuer.
    If the DistributionPointName contains multiple values, each name
    describes a different mechanism to obtain the same CRL.  For example,
    the same CRL could be available for retrieval through both LDAP and
    HTTP.

  RFC 5280 4.2.1.13:
    id-ce-cRLDistributionPoints OBJECT IDENTIFIER ::=  { id-ce 31 }

    CRLDistributionPoints ::= SEQUENCE SIZE (1..MAX) OF DistributionPoint

    DistributionPoint ::= SEQUENCE {
         distributionPoint       [0]     DistributionPointName OPTIONAL,
         reasons                 [1]     ReasonFlags OPTIONAL,
         cRLIssuer               [2]     GeneralNames OPTIONAL }

    DistributionPointName ::= CHOICE {
         fullName                [0]     GeneralNames,
         nameRelativeToCRLIssuer [1]     RelativeDistinguishedName }

  RFC 5280 4.2.1.15:
    The same syntax is used for this extension and the
    cRLDistributionPoints extension, and is described in Section
    4.2.1.13.  The same conventions apply to both extensions.
  -/
  /-- A fullName of a DistributionPointName in cRLDistributionPoints or
  freshestCRL (4.2.1.13, 4.2.1.15). -/
  | distributionPoint
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
    The cRLIssuer identifies the entity that signs and issues the CRL.
    If present, the cRLIssuer MUST only contain the distinguished name
    (DN) from the issuer field of the CRL to which the DistributionPoint
    is pointing.  The encoding of the name in the cRLIssuer field MUST be
    exactly the same as the encoding in issuer field of the CRL.  If the
    cRLIssuer field is included and the DN in that field does not
    correspond to an X.500 or LDAP directory entry where CRL is located,
    then conforming CAs MUST include the distributionPoint field.

  RFC 5280 4.2.1.13:
    id-ce-cRLDistributionPoints OBJECT IDENTIFIER ::=  { id-ce 31 }

    CRLDistributionPoints ::= SEQUENCE SIZE (1..MAX) OF DistributionPoint

    DistributionPoint ::= SEQUENCE {
         distributionPoint       [0]     DistributionPointName OPTIONAL,
         reasons                 [1]     ReasonFlags OPTIONAL,
         cRLIssuer               [2]     GeneralNames OPTIONAL }

    DistributionPointName ::= CHOICE {
         fullName                [0]     GeneralNames,
         nameRelativeToCRLIssuer [1]     RelativeDistinguishedName }

  RFC 5280 4.2.1.15:
    The same syntax is used for this extension and the
    cRLDistributionPoints extension, and is described in Section
    4.2.1.13.  The same conventions apply to both extensions.
  -/
  /-- The cRLIssuer of a DistributionPoint in cRLDistributionPoints or
  freshestCRL (4.2.1.13, 4.2.1.15). -/
  | crlIssuer
  /- RFC text (verbatim):
  RFC 5280 4.2.1.1:
    The authority key identifier extension provides a means of
    identifying the public key corresponding to the private key used to
    sign a certificate.  This extension is used where an issuer has
    multiple signing keys (either due to multiple concurrent key pairs or
    due to changeover).  The identification MAY be based on either the
    key identifier (the subject key identifier in the issuer's
    certificate) or the issuer name and serial number.

  RFC 5280 4.2.1.1:
    id-ce-authorityKeyIdentifier OBJECT IDENTIFIER ::=  { id-ce 35 }

    AuthorityKeyIdentifier ::= SEQUENCE {
       keyIdentifier             [0] KeyIdentifier           OPTIONAL,
       authorityCertIssuer       [1] GeneralNames            OPTIONAL,
       authorityCertSerialNumber [2] CertificateSerialNumber OPTIONAL  }

    KeyIdentifier ::= OCTET STRING
  -/
  /-- authorityCertIssuer of authorityKeyIdentifier (4.2.1.1). -/
  | authorityCertIssuer
  /- RFC text (verbatim):
  RFC 5280 4.2.2.1:
    Each entry in the sequence AuthorityInfoAccessSyntax describes the
    format and location of additional information provided by the issuer
    of the certificate in which this extension appears.  The type and
    format of the information are specified by the accessMethod field;
    the accessLocation field specifies the location of the information.
    The retrieval mechanism may be implied by the accessMethod or
    specified by accessLocation.

  RFC 5280 4.2.2.1:
    id-pe-authorityInfoAccess OBJECT IDENTIFIER ::= { id-pe 1 }

    AuthorityInfoAccessSyntax  ::=
            SEQUENCE SIZE (1..MAX) OF AccessDescription

    AccessDescription  ::=  SEQUENCE {
            accessMethod          OBJECT IDENTIFIER,
            accessLocation        GeneralName  }

    id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }

    id-ad-caIssuers OBJECT IDENTIFIER ::= { id-ad 2 }

    id-ad-ocsp OBJECT IDENTIFIER ::= { id-ad 1 }

  RFC 5280 4.2.2.2:
    Each entry in the sequence SubjectInfoAccessSyntax describes the
    format and location of additional information provided by the subject
    of the certificate in which this extension appears.  The type and
    format of the information are specified by the accessMethod field;
    the accessLocation field specifies the location of the information.
    The retrieval mechanism may be implied by the accessMethod or
    specified by accessLocation.
  -/
  /-- accessLocation of authorityInfoAccess or subjectInfoAccess (4.2.2.1,
  4.2.2.2). -/
  | accessLocation
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 4.2:
  The extensions defined for X.509 v3 certificates provide methods for
  associating additional attributes with users or public keys and for
  managing relationships between CAs.  The X.509 v3 certificate format
  also allows communities to define private extensions to carry
  information unique to those communities.  Each extension in a
  certificate is designated as either critical or non-critical.  A
  certificate-using system MUST reject the certificate if it encounters
  a critical extension it does not recognize or a critical extension
  that contains information that it cannot process.  A non-critical
  extension MAY be ignored if it is not recognized, but MUST be
  processed if it is recognized.  The following sections present
  recommended extensions used within Internet certificates and standard
  locations for information.  Communities may elect to use additional
  extensions; however, caution ought to be exercised in adopting any
  critical extensions in certificates that might prevent use in a
  general context.

RFC 5280 4.2:
  At a minimum, applications conforming to this profile MUST recognize
  the following extensions: key usage (Section 4.2.1.3), certificate
  policies (Section 4.2.1.4), subject alternative name (Section
  4.2.1.6), basic constraints (Section 4.2.1.9), name constraints
  (Section 4.2.1.10), policy constraints (Section 4.2.1.11), extended
  key usage (Section 4.2.1.12), and inhibit anyPolicy (Section
  4.2.1.14).

RFC 5280 4.2:
  In addition, applications conforming to this profile SHOULD recognize
  the authority and subject key identifier (Sections 4.2.1.1 and
  4.2.1.2) and policy mappings (Section 4.2.1.5) extensions.
-/
/-- What an implementation recognizes and can process: at least the
required extensions, and only ones this spec defines. Which of the others
it recognizes is the implementation's choice (authority and subject key
identifier and policy mappings SHOULD be recognized). Section 4.2 makes a
critical extension whose information the implementation "cannot process"
a mandatory rejection, so the record also says which name forms (at each
place a general name appears), constraints, qualifiers, access methods and
directory attribute types it processes. -/
structure Recognition where
  /- RFC text (verbatim):
  RFC 5280 4.2:
    The extensions defined for X.509 v3 certificates provide methods for
    associating additional attributes with users or public keys and for
    managing relationships between CAs.  The X.509 v3 certificate format
    also allows communities to define private extensions to carry
    information unique to those communities.  Each extension in a
    certificate is designated as either critical or non-critical.  A
    certificate-using system MUST reject the certificate if it encounters
    a critical extension it does not recognize or a critical extension
    that contains information that it cannot process.  A non-critical
    extension MAY be ignored if it is not recognized, but MUST be
    processed if it is recognized.  The following sections present
    recommended extensions used within Internet certificates and standard
    locations for information.  Communities may elect to use additional
    extensions; however, caution ought to be exercised in adopting any
    critical extensions in certificates that might prevent use in a
    general context.
  -/
  oids : List Oid
  /- RFC text (verbatim):
  RFC 5280 4.2:
    At a minimum, applications conforming to this profile MUST recognize
    the following extensions: key usage (Section 4.2.1.3), certificate
    policies (Section 4.2.1.4), subject alternative name (Section
    4.2.1.6), basic constraints (Section 4.2.1.9), name constraints
    (Section 4.2.1.10), policy constraints (Section 4.2.1.11), extended
    key usage (Section 4.2.1.12), and inhibit anyPolicy (Section
    4.2.1.14).
  -/
  required : ∀ o ∈ mustRecognizeOids, o ∈ oids
  /- RFC text (verbatim):
  RFC 5280 4.2:
    The extensions defined for X.509 v3 certificates provide methods for
    associating additional attributes with users or public keys and for
    managing relationships between CAs.  The X.509 v3 certificate format
    also allows communities to define private extensions to carry
    information unique to those communities.  Each extension in a
    certificate is designated as either critical or non-critical.  A
    certificate-using system MUST reject the certificate if it encounters
    a critical extension it does not recognize or a critical extension
    that contains information that it cannot process.  A non-critical
    extension MAY be ignored if it is not recognized, but MUST be
    processed if it is recognized.  The following sections present
    recommended extensions used within Internet certificates and standard
    locations for information.  Communities may elect to use additional
    extensions; however, caution ought to be exercised in adopting any
    critical extensions in certificates that might prevent use in a
    general context.

  RFC 5280 4.2.1:
    This section identifies standard certificate extensions defined in
    [X.509] for use in the Internet PKI.  Each extension is associated
    with an OID defined in [X.509].  These OIDs are members of the id-ce
    arc, which is defined by the following:

    id-ce   OBJECT IDENTIFIER ::=  { joint-iso-ccitt(2) ds(5) 29 }
  -/
  defined : ∀ o ∈ oids, o ∈ knownExtensionOids
  /- RFC text (verbatim):
  RFC 5280 4.2.1.11:
    Conforming applications MUST be able to process the
    requireExplicitPolicy field and SHOULD be able to process the
    inhibitPolicyMapping field.  Applications that support the
    inhibitPolicyMapping field MUST also implement support for the
    policyMappings extension.  If the policyConstraints extension is
    marked as critical and the inhibitPolicyMapping field is present,
    applications that do not implement support for the
    inhibitPolicyMapping field MUST reject the certificate.
  -/
  /-- The implementation supports the inhibitPolicyMapping field, which
  conforming applications SHOULD (4.2.1.11). -/
  supportsInhibitPolicyMapping : Bool
  /- RFC text (verbatim):
  RFC 5280 4.2.1.11:
    Conforming applications MUST be able to process the
    requireExplicitPolicy field and SHOULD be able to process the
    inhibitPolicyMapping field.  Applications that support the
    inhibitPolicyMapping field MUST also implement support for the
    policyMappings extension.  If the policyConstraints extension is
    marked as critical and the inhibitPolicyMapping field is present,
    applications that do not implement support for the
    inhibitPolicyMapping field MUST reject the certificate.
  -/
  /-- "Applications that support the inhibitPolicyMapping field MUST also
  implement support for the policyMappings extension" (4.2.1.11). -/
  inhibitNeedsMappings : supportsInhibitPolicyMapping = true → oidPolicyMappings ∈ oids
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    The subject alternative name extension allows identities to be bound
    to the subject of the certificate.  These identities may be included
    in addition to or in place of the identity in the subject field of
    the certificate.  Defined options include an Internet electronic mail
    address, a DNS name, an IP address, and a Uniform Resource Identifier
    (URI).  Other options exist, including completely local definitions.
    Multiple name forms, and multiple instances of each name form, MAY be
    included.  Whenever such identities are to be bound into a
    certificate, the subject alternative name (or issuer alternative
    name) extension MUST be used; however, a DNS name MAY also be
    represented in the subject field using the domainComponent attribute
    as described in Section 4.1.2.4.  Note that where such names are
    represented in the subject field implementations are not required to
    convert them into DNS names.

  RFC 5280 4.2.1.10:
    Applications conforming to this profile MUST be able to process name
    constraints that are imposed on the directoryName name form and
    SHOULD be able to process name constraints that are imposed on the
    rfc822Name, uniformResourceIdentifier, dNSName, and iPAddress name
    forms.  If a name constraints extension that is marked as critical
    imposes constraints on a particular name form, and an instance of
    that name form appears in the subject field or subjectAltName
    extension of a subsequent certificate, then the application MUST
    either process the constraint or reject the certificate.

  RFC 5280 4.2.1.10:
    The syntax and semantics for name constraints for otherName,
    ediPartyName, and registeredID are not defined by this specification,
    however, syntax and semantics for name constraints for other name
    forms may be specified in other documents.

  RFC 5280 4.2:
    The extensions defined for X.509 v3 certificates provide methods for
    associating additional attributes with users or public keys and for
    managing relationships between CAs.  The X.509 v3 certificate format
    also allows communities to define private extensions to carry
    information unique to those communities.  Each extension in a
    certificate is designated as either critical or non-critical.  A
    certificate-using system MUST reject the certificate if it encounters
    a critical extension it does not recognize or a critical extension
    that contains information that it cannot process.  A non-critical
    extension MAY be ignored if it is not recognized, but MUST be
    processed if it is recognized.  The following sections present
    recommended extensions used within Internet certificates and standard
    locations for information.  Communities may elect to use additional
    extensions; however, caution ought to be exercised in adopting any
    critical extensions in certificates that might prevent use in a
    general context.
  -/
  /-- The name forms it can process at each place a general name appears
  ("Other options exist, including completely local definitions", 4.2.1.6);
  for otherName, see `processesOtherName`. At `.constraint` these are the
  name forms whose name constraints it processes (4.2.1.10). -/
  processesNameForm : NameSite → NameForm → Bool
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    The subjectAltName MAY carry additional name types through the use of
    the otherName field.  The format and semantics of the name are
    indicated through the OBJECT IDENTIFIER in the type-id field.  The
    name itself is conveyed as value field in otherName.  For example,
    Kerberos [RFC4120] format names can be encoded into the otherName,
    using a Kerberos 5 principal name OID and a SEQUENCE of the Realm and
    the PrincipalName.

  RFC 5280 4.2:
    The extensions defined for X.509 v3 certificates provide methods for
    associating additional attributes with users or public keys and for
    managing relationships between CAs.  The X.509 v3 certificate format
    also allows communities to define private extensions to carry
    information unique to those communities.  Each extension in a
    certificate is designated as either critical or non-critical.  A
    certificate-using system MUST reject the certificate if it encounters
    a critical extension it does not recognize or a critical extension
    that contains information that it cannot process.  A non-critical
    extension MAY be ignored if it is not recognized, but MUST be
    processed if it is recognized.  The following sections present
    recommended extensions used within Internet certificates and standard
    locations for information.  Communities may elect to use additional
    extensions; however, caution ought to be exercised in adopting any
    critical extensions in certificates that might prevent use in a
    general context.
  -/
  /-- The otherName type-ids it can process at each place. -/
  processesOtherName : NameSite → Oid → Bool
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
    Applications conforming to this profile MUST be able to process name
    constraints that are imposed on the directoryName name form and
    SHOULD be able to process name constraints that are imposed on the
    rfc822Name, uniformResourceIdentifier, dNSName, and iPAddress name
    forms.  If a name constraints extension that is marked as critical
    imposes constraints on a particular name form, and an instance of
    that name form appears in the subject field or subjectAltName
    extension of a subsequent certificate, then the application MUST
    either process the constraint or reject the certificate.
  -/
  /-- "Applications conforming to this profile MUST be able to process name
  constraints that are imposed on the directoryName name form" (4.2.1.10).
  The rfc822Name, URI, dNSName and iPAddress forms are SHOULD. -/
  directoryNameConstraints : processesNameForm .constraint .directoryName = true
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
    If the DistributionPointName contains the single value
    nameRelativeToCRLIssuer, the value provides a distinguished name
    fragment.  The fragment is appended to the X.500 distinguished name
    of the CRL issuer to obtain the distribution point name.  If the
    cRLIssuer field in the DistributionPoint is present, then the name
    fragment is appended to the distinguished name that it contains;
    otherwise, the name fragment is appended to the certificate issuer
    distinguished name.  Conforming CAs SHOULD NOT use
    nameRelativeToCRLIssuer to specify distribution point names.  The
    DistributionPointName MUST NOT use the nameRelativeToCRLIssuer
    alternative when cRLIssuer contains more than one distinguished name.

  RFC 5280 4.2:
    The extensions defined for X.509 v3 certificates provide methods for
    associating additional attributes with users or public keys and for
    managing relationships between CAs.  The X.509 v3 certificate format
    also allows communities to define private extensions to carry
    information unique to those communities.  Each extension in a
    certificate is designated as either critical or non-critical.  A
    certificate-using system MUST reject the certificate if it encounters
    a critical extension it does not recognize or a critical extension
    that contains information that it cannot process.  A non-critical
    extension MAY be ignored if it is not recognized, but MUST be
    processed if it is recognized.  The following sections present
    recommended extensions used within Internet certificates and standard
    locations for information.  Communities may elect to use additional
    extensions; however, caution ought to be exercised in adopting any
    critical extensions in certificates that might prevent use in a
    general context.
  -/
  /-- It processes nameRelativeToCRLIssuer in a DistributionPointName
  (4.2.1.13, 4.2.1.15). -/
  processesRelativeCrlName : Bool
  /- RFC text (verbatim):
  RFC 5280 4.2.2.1:
    Each entry in the sequence AuthorityInfoAccessSyntax describes the
    format and location of additional information provided by the issuer
    of the certificate in which this extension appears.  The type and
    format of the information are specified by the accessMethod field;
    the accessLocation field specifies the location of the information.
    The retrieval mechanism may be implied by the accessMethod or
    specified by accessLocation.

  RFC 5280 4.2.2.1:
    Additional access descriptors may be defined in other PKIX
    specifications.

  RFC 5280 4.2.2.2:
    This profile defines one access method to be used when the subject is
    a CA and one access method to be used when the subject is an end
    entity.  Additional access methods may be defined in the future in
    the protocol specifications for other services.

  RFC 5280 4.2:
    The extensions defined for X.509 v3 certificates provide methods for
    associating additional attributes with users or public keys and for
    managing relationships between CAs.  The X.509 v3 certificate format
    also allows communities to define private extensions to carry
    information unique to those communities.  Each extension in a
    certificate is designated as either critical or non-critical.  A
    certificate-using system MUST reject the certificate if it encounters
    a critical extension it does not recognize or a critical extension
    that contains information that it cannot process.  A non-critical
    extension MAY be ignored if it is not recognized, but MUST be
    processed if it is recognized.  The following sections present
    recommended extensions used within Internet certificates and standard
    locations for information.  Communities may elect to use additional
    extensions; however, caution ought to be exercised in adopting any
    critical extensions in certificates that might prevent use in a
    general context.
  -/
  /-- The access methods it processes in authorityInfoAccess and
  subjectInfoAccess ("Additional access descriptors may be defined in other
  PKIX specifications", 4.2.2.1). -/
  processesAccessMethod : Oid → Bool
  /- RFC text (verbatim):
  RFC 5280 4.2.1.8:
    The subject directory attributes extension is used to convey
    identification attributes (e.g., nationality) of the subject.  The
    extension is defined as a sequence of one or more attributes.
    Conforming CAs MUST mark this extension as non-critical.

  RFC 5280 4.2:
    The extensions defined for X.509 v3 certificates provide methods for
    associating additional attributes with users or public keys and for
    managing relationships between CAs.  The X.509 v3 certificate format
    also allows communities to define private extensions to carry
    information unique to those communities.  Each extension in a
    certificate is designated as either critical or non-critical.  A
    certificate-using system MUST reject the certificate if it encounters
    a critical extension it does not recognize or a critical extension
    that contains information that it cannot process.  A non-critical
    extension MAY be ignored if it is not recognized, but MUST be
    processed if it is recognized.  The following sections present
    recommended extensions used within Internet certificates and standard
    locations for information.  Communities may elect to use additional
    extensions; however, caution ought to be exercised in adopting any
    critical extensions in certificates that might prevent use in a
    general context.
  -/
  /-- The attribute types it processes in subjectDirectoryAttributes
  (4.2.1.8). -/
  processesDirectoryAttribute : Oid → Bool
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
    Within this profile, the minimum and maximum fields are not used with
    any name forms, thus, the minimum MUST be zero, and maximum MUST be
    absent.  However, if an application encounters a critical name
    constraints extension that specifies other values for minimum or
    maximum for a name form that appears in a subsequent certificate, the
    application MUST either process these fields or reject the
    certificate.
  -/
  /-- It processes subtree minimum and maximum values other than 0 and
  absent ("the application MUST either process these fields or reject the
  certificate", 4.2.1.10). -/
  processesSubtreeBounds : Bool
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
    Applications with specific policy requirements are expected to have a
    list of those policies that they will accept and to compare the
    policy OIDs in the certificate to that list.  If this extension is
    critical, the path validation software MUST be able to interpret this
    extension (including the optional qualifier), or MUST reject the
    certificate.

  RFC 5280 4.2.1.4:
    User notice is intended for display to a relying party when a
    certificate is used.  Only user notices returned as a result of path
    validation are intended for display to the user.  If a notice is
    duplicated, only one copy need be displayed.  To prevent such
    duplication, this qualifier SHOULD only be present in end entity
    certificates and CA certificates issued to other organizations.
  -/
  /-- It interprets the User Notice qualifier ("the path validation
  software MUST be able to interpret this extension (including the
  optional qualifier), or MUST reject the certificate", 4.2.1.4). The CPS
  Pointer qualifier has no such field: "No action is mandated by this
  specification regardless of the criticality value asserted for the
  extension". -/
  interpretsUserNotice : Bool
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
    Applications with specific policy requirements are expected to have a
    list of those policies that they will accept and to compare the
    policy OIDs in the certificate to that list.  If this extension is
    critical, the path validation software MUST be able to interpret this
    extension (including the optional qualifier), or MUST reject the
    certificate.

  RFC 5280 4.2.1.4:
    To promote interoperability, this profile RECOMMENDS that policy
    information terms consist of only an OID.  Where an OID alone is
    insufficient, this profile strongly recommends that the use of
    qualifiers be limited to those identified in this section.  When
    qualifiers are used with the special policy anyPolicy, they MUST be
    limited to the qualifiers identified in this section.  Only those
    qualifiers returned as a result of path validation are considered.

  RFC 5280 Appendix A.2:
    PolicyQualifierInfo ::= SEQUENCE {
         policyQualifierId  PolicyQualifierId,
         qualifier          ANY DEFINED BY policyQualifierId }

    -- Implementations that recognize additional policy qualifiers MUST
    -- augment the following definition for PolicyQualifierId

    PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )
  -/
  /-- 4.2.1.4 and Appendix A.2 allow additional locally defined policy
  qualifiers. Recognition of those qualifiers is also an implementation
  capability, not an unconditional reason to reject a critical policy. -/
  interpretsOtherQualifier : Oid → Bool

/- RFC text (verbatim):
RFC 5280 4.2:
  The extensions defined for X.509 v3 certificates provide methods for
  associating additional attributes with users or public keys and for
  managing relationships between CAs.  The X.509 v3 certificate format
  also allows communities to define private extensions to carry
  information unique to those communities.  Each extension in a
  certificate is designated as either critical or non-critical.  A
  certificate-using system MUST reject the certificate if it encounters
  a critical extension it does not recognize or a critical extension
  that contains information that it cannot process.  A non-critical
  extension MAY be ignored if it is not recognized, but MUST be
  processed if it is recognized.  The following sections present
  recommended extensions used within Internet certificates and standard
  locations for information.  Communities may elect to use additional
  extensions; however, caution ought to be exercised in adopting any
  critical extensions in certificates that might prevent use in a
  general context.

RFC 5280 4.2:
  Each extension includes an OID and an ASN.1 structure.  When an
  extension appears in a certificate, the OID appears as the field
  extnID and the corresponding ASN.1 DER encoded structure is the value
  of the octet string extnValue.  A certificate MUST NOT include more
  than one instance of a particular extension.  For example, a
  certificate may contain only one authority key identifier extension
  (Section 4.2.1.1).  An extension includes the boolean critical, with
  a default value of FALSE.  The text for each extension specifies the
  acceptable values for the critical field for CAs conforming to this
  profile.

RFC 5280 4.2:
  At a minimum, applications conforming to this profile MUST recognize
  the following extensions: key usage (Section 4.2.1.3), certificate
  policies (Section 4.2.1.4), subject alternative name (Section
  4.2.1.6), basic constraints (Section 4.2.1.9), name constraints
  (Section 4.2.1.10), policy constraints (Section 4.2.1.11), extended
  key usage (Section 4.2.1.12), and inhibit anyPolicy (Section
  4.2.1.14).
-/
/-- Every extension of sections 4.2.1 and 4.2.2 decoded. A CA's obligations
come from the certificate's bytes, so conformance (`Conforming`) is judged
on this decoding, whatever a relying party recognizes. -/
def Recognition.full : Recognition where
  oids := knownExtensionOids
  required := by decide
  defined := fun _ h => h
  supportsInhibitPolicyMapping := true
  inhibitNeedsMappings := fun _ => by decide
  processesNameForm := fun _ _ => true
  processesOtherName := fun _ _ => true
  directoryNameConstraints := rfl
  processesRelativeCrlName := true
  processesAccessMethod := fun _ => true
  processesDirectoryAttribute := fun _ => true
  processesSubtreeBounds := true
  interpretsUserNotice := true
  interpretsOtherQualifier := fun _ => true

/-! ### GeneralName (4.2.1.6) -/

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  DirectoryString ::= CHOICE {
        teletexString           TeletexString (SIZE (1..MAX)),
        printableString         PrintableString (SIZE (1..MAX)),
        universalString         UniversalString (SIZE (1..MAX)),
        utf8String              UTF8String (SIZE (1..MAX)),
        bmpString               BMPString (SIZE (1..MAX)) }

RFC 5280 4.1.2.4:
  The DirectoryString type is defined as a choice of PrintableString,
  TeletexString, BMPString, UTF8String, and UniversalString.  CAs
  conforming to this profile MUST use either the PrintableString or
  UTF8String encoding of DirectoryString, with two exceptions.  When
  CAs have previously issued certificates with issuer fields with
  attributes encoded using TeletexString, BMPString, or
  UniversalString, then the CA MAY continue to use these encodings of
  the DirectoryString to preserve backward compatibility.  Also, new
  CAs that are added to a domain where existing CAs issue certificates
  with issuer fields with attributes encoded using TeletexString,
  BMPString, or UniversalString MAY encode attributes that they share
  with the existing CAs using the same encodings as the existing CAs
  use.
-/
/-- DirectoryString (4.1.2.4): one of five string types, SIZE (1..MAX). -/
def isDirectoryString : StringKind → Prop
  | .teletex | .printable | .universal | .utf8 | .bmp => True
  | _ => False

/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  DisplayText ::= CHOICE {
       ia5String        IA5String      (SIZE (1..200)),
       visibleString    VisibleString  (SIZE (1..200)),
       bmpString        BMPString      (SIZE (1..200)),
       utf8String       UTF8String     (SIZE (1..200)) }

RFC 5280 4.2.1.4:
  An explicitText field includes the textual statement directly in
  the certificate.  The explicitText field is a string with a
  maximum size of 200 characters.  Conforming CAs SHOULD use the
  UTF8String encoding for explicitText, but MAY use IA5String.
  Conforming CAs MUST NOT encode explicitText as VisibleString or
  BMPString.  The explicitText string SHOULD NOT include any control
  characters (e.g., U+0000 to U+001F and U+007F to U+009F).  When
  the UTF8String encoding is used, all character sequences SHOULD be
  normalized according to Unicode normalization form C (NFC) [NFC].
-/
/-- DisplayText (4.2.1.4): IA5String, VisibleString, BMPString or UTF8String. -/
def isDisplayText : StringKind → Prop
  | .ia5 | .visible | .bmp | .utf8 => True
  | _ => False

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  DirectoryString ::= CHOICE {
        teletexString           TeletexString (SIZE (1..MAX)),
        printableString         PrintableString (SIZE (1..MAX)),
        universalString         UniversalString (SIZE (1..MAX)),
        utf8String              UTF8String (SIZE (1..MAX)),
        bmpString               BMPString (SIZE (1..MAX)) }

RFC 5280 Appendix A.1:
  -- Directory string type --

  DirectoryString ::= CHOICE {
        teletexString       TeletexString   (SIZE (1..MAX)),
        printableString     PrintableString (SIZE (1..MAX)),
        universalString     UniversalString (SIZE (1..MAX)),
        utf8String          UTF8String      (SIZE (1..MAX)),
        bmpString           BMPString       (SIZE (1..MAX)) }
-/
def DirectoryStringSyntax (s : Str) : Prop := isDirectoryString s.kind ∧ s.SizeIn 1 none

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
  GeneralNames ::= SEQUENCE SIZE (1..MAX) OF GeneralName

RFC 5280 4.2.1.6:
  GeneralName ::= CHOICE {
       otherName                       [0]     OtherName,
       rfc822Name                      [1]     IA5String,
       dNSName                         [2]     IA5String,
       x400Address                     [3]     ORAddress,
       directoryName                   [4]     Name,
       ediPartyName                    [5]     EDIPartyName,
       uniformResourceIdentifier       [6]     IA5String,
       iPAddress                       [7]     OCTET STRING,
       registeredID                    [8]     OBJECT IDENTIFIER }

RFC 5280 Appendix A.2:
  GeneralName ::= CHOICE {
       otherName                 [0]  AnotherName,
       rfc822Name                [1]  IA5String,
       dNSName                   [2]  IA5String,
       x400Address               [3]  ORAddress,
       directoryName             [4]  Name,
       ediPartyName              [5]  EDIPartyName,
       uniformResourceIdentifier [6]  IA5String,
       iPAddress                 [7]  OCTET STRING,
       registeredID              [8]  OBJECT IDENTIFIER }

RFC 5280 Appendix A.2:
  -- AnotherName replaces OTHER-NAME ::= TYPE-IDENTIFIER, as
  -- TYPE-IDENTIFIER is not supported in the '88 ASN.1 syntax

  AnotherName ::= SEQUENCE {
       type-id    OBJECT IDENTIFIER,
       value      [0] EXPLICIT ANY DEFINED BY type-id }

RFC 5280 Appendix A.2:
  EDIPartyName ::= SEQUENCE {
       nameAssigner              [0]  DirectoryString OPTIONAL,
       partyName                 [1]  DirectoryString }
-/
inductive GeneralName where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    OtherName ::= SEQUENCE {
         type-id    OBJECT IDENTIFIER,
         value      [0] EXPLICIT ANY DEFINED BY type-id }

  RFC 5280 Appendix A.2:
    -- AnotherName replaces OTHER-NAME ::= TYPE-IDENTIFIER, as
    -- TYPE-IDENTIFIER is not supported in the '88 ASN.1 syntax

    AnotherName ::= SEQUENCE {
         type-id    OBJECT IDENTIFIER,
         value      [0] EXPLICIT ANY DEFINED BY type-id }

  RFC 5280 4.2.1.6:
    The subjectAltName MAY carry additional name types through the use of
    the otherName field.  The format and semantics of the name are
    indicated through the OBJECT IDENTIFIER in the type-id field.  The
    name itself is conveyed as value field in otherName.  For example,
    Kerberos [RFC4120] format names can be encoded into the otherName,
    using a Kerberos 5 principal name OID and a SEQUENCE of the Realm and
    the PrincipalName.
  -/
  /-- [0] OtherName: SEQUENCE { type-id OID, value [0] EXPLICIT ANY } -/
  | otherName (typeId : Oid) (value : Node)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    When the subjectAltName extension contains an Internet mail address,
    the address MUST be stored in the rfc822Name.  The format of an
    rfc822Name is a "Mailbox" as defined in Section 4.1.2 of [RFC2821].
    A Mailbox has the form "Local-part@Domain".  Note that a Mailbox has
    no phrase (such as a common name) before it, has no comment (text
    surrounded in parentheses) after it, and is not surrounded by "<" and
    ">".  Rules for encoding Internet mail addresses that include
    internationalized domain names are specified in Section 7.5.
  -/
  /-- [1] IA5String -/
  | rfc822Name (s : Bytes)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    When the subjectAltName extension contains a domain name system
    label, the domain name MUST be stored in the dNSName (an IA5String).
    The name MUST be in the "preferred name syntax", as specified by
    Section 3.5 of [RFC1034] and as modified by Section 2.1 of
    [RFC1123].  Note that while uppercase and lowercase letters are
    allowed in domain names, no significance is attached to the case.  In
    addition, while the string " " is a legal domain name, subjectAltName
    extensions with a dNSName of " " MUST NOT be used.  Finally, the use
    of the DNS representation for Internet mail addresses
    (subscriber.example.com instead of subscriber@example.com) MUST NOT
    be used; such identities are to be encoded as rfc822Name.  Rules for
    encoding internationalized domain names are specified in Section 7.2.
  -/
  /-- [2] IA5String -/
  | dNSName (s : Bytes)
  /- RFC text (verbatim):
  RFC 5280 Appendix A.2:
    GeneralName ::= CHOICE {
         otherName                 [0]  AnotherName,
         rfc822Name                [1]  IA5String,
         dNSName                   [2]  IA5String,
         x400Address               [3]  ORAddress,
         directoryName             [4]  Name,
         ediPartyName              [5]  EDIPartyName,
         uniformResourceIdentifier [6]  IA5String,
         iPAddress                 [7]  OCTET STRING,
         registeredID              [8]  OBJECT IDENTIFIER }

  RFC 5280 Appendix A.1:
    -- X.400 address syntax starts here

    ORAddress ::= SEQUENCE {
       built-in-standard-attributes BuiltInStandardAttributes,
       built-in-domain-defined-attributes
                       BuiltInDomainDefinedAttributes OPTIONAL,
       -- see also teletex-domain-defined-attributes
       extension-attributes ExtensionAttributes OPTIONAL }
  -/
  /-- [3] ORAddress (implicit): the components of its SEQUENCE, checked by
  `ORAddressSyntax` -/
  | x400Address (components : List Node)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    When the subjectAltName extension contains a DN in the directoryName,
    the encoding rules are the same as those specified for the issuer
    field in Section 4.1.2.4.  The DN MUST be unique for each subject
    entity certified by the one CA as defined by the issuer field.  A CA
    MAY issue more than one certificate with the same DN to the same
    subject entity.
  -/
  /-- [4] Name; explicit, since Name is a CHOICE -/
  | directoryName (n : DName)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    EDIPartyName ::= SEQUENCE {
         nameAssigner            [0]     DirectoryString OPTIONAL,
         partyName               [1]     DirectoryString }

  RFC 5280 Appendix A.2:
    EDIPartyName ::= SEQUENCE {
         nameAssigner              [0]  DirectoryString OPTIONAL,
         partyName                 [1]  DirectoryString }
  -/
  /-- [5] EDIPartyName: SEQUENCE { nameAssigner [0] DirectoryString OPTIONAL,
  partyName [1] DirectoryString }; the inner tags are explicit (CHOICE) -/
  | ediPartyName (nameAssigner : Option Str) (partyName : Str)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    When the subjectAltName extension contains a URI, the name MUST be
    stored in the uniformResourceIdentifier (an IA5String).  The name
    MUST NOT be a relative URI, and it MUST follow the URI syntax and
    encoding rules specified in [RFC3986].  The name MUST include both a
    scheme (e.g., "http" or "ftp") and a scheme-specific-part.  URIs that
    include an authority ([RFC3986], Section 3.2) MUST include a fully
    qualified domain name or IP address as the host.  Rules for encoding
    Internationalized Resource Identifiers (IRIs) are specified in
    Section 7.4.
  -/
  /-- [6] IA5String -/
  | uniformResourceIdentifier (s : Bytes)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    When the subjectAltName extension contains an iPAddress, the address
    MUST be stored in the octet string in "network byte order", as
    specified in [RFC791].  The least significant bit (LSB) of each octet
    is the LSB of the corresponding byte in the network address.  For IP
    version 4, as specified in [RFC791], the octet string MUST contain
    exactly four octets.  For IP version 6, as specified in
    [RFC2460], the octet string MUST contain exactly sixteen octets.

  RFC 5280 4.2.1.10:
    The syntax of iPAddress MUST be as described in Section 4.2.1.6 with
    the following additions specifically for name constraints.  For IPv4
    addresses, the iPAddress field of GeneralName MUST contain eight (8)
    octets, encoded in the style of RFC 4632 (CIDR) to represent an
    address range [RFC4632].  For IPv6 addresses, the iPAddress field
    MUST contain 32 octets similarly encoded.  For example, a name
    constraint for "class C" subnet 192.0.2.0 is represented as the
    octets C0 00 02 00 FF FF FF 00, representing the CIDR notation
    192.0.2.0/24 (mask 255.255.255.0).
  -/
  /-- [7] OCTET STRING -/
  | iPAddress (b : Bytes)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }
  -/
  /-- [8] OBJECT IDENTIFIER -/
  | registeredID (o : Oid)
  deriving Repr

/- RFC text (verbatim):
RFC 5280 Appendix A.2:
  GeneralName ::= CHOICE {
       otherName                 [0]  AnotherName,
       rfc822Name                [1]  IA5String,
       dNSName                   [2]  IA5String,
       x400Address               [3]  ORAddress,
       directoryName             [4]  Name,
       ediPartyName              [5]  EDIPartyName,
       uniformResourceIdentifier [6]  IA5String,
       iPAddress                 [7]  OCTET STRING,
       registeredID              [8]  OBJECT IDENTIFIER }

RFC 5280 Appendix A.2:
  -- AnotherName replaces OTHER-NAME ::= TYPE-IDENTIFIER, as
  -- TYPE-IDENTIFIER is not supported in the '88 ASN.1 syntax

  AnotherName ::= SEQUENCE {
       type-id    OBJECT IDENTIFIER,
       value      [0] EXPLICIT ANY DEFINED BY type-id }

RFC 5280 Appendix A.2:
  EDIPartyName ::= SEQUENCE {
       nameAssigner              [0]  DirectoryString OPTIONAL,
       partyName                 [1]  DirectoryString }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def GeneralName.der : GeneralName → Node
  | .otherName o v => .cons (Tag.ctx 0) [oidDer o, .cons (Tag.ctx 0) [v]]
  | .rfc822Name s => .prim (Tag.ctx 1) s
  | .dNSName s => .prim (Tag.ctx 2) s
  | .x400Address cs => .cons (Tag.ctx 3) cs
  | .directoryName n => .cons (Tag.ctx 4) [n.der]
  | .ediPartyName a p => .cons (Tag.ctx 5) (optDer a (fun s => .cons (Tag.ctx 0) [s.der]) ++ [.cons (Tag.ctx 1) [p.der]])
  | .uniformResourceIdentifier s => .prim (Tag.ctx 6) s
  | .iPAddress b => .prim (Tag.ctx 7) b
  | .registeredID o => .prim (Tag.ctx 8) o.content

/- No RFC rule: maps each general name to its name form (the CHOICE alternative) -/
def GeneralName.form : GeneralName → NameForm
  | .otherName .. => .otherName
  | .rfc822Name .. => .rfc822Name
  | .dNSName .. => .dNSName
  | .x400Address .. => .x400Address
  | .directoryName .. => .directoryName
  | .ediPartyName .. => .ediPartyName
  | .uniformResourceIdentifier .. => .uniformResourceIdentifier
  | .iPAddress .. => .iPAddress
  | .registeredID .. => .registeredID

/- RFC text (verbatim):
RFC 5280 4.2:
  The extensions defined for X.509 v3 certificates provide methods for
  associating additional attributes with users or public keys and for
  managing relationships between CAs.  The X.509 v3 certificate format
  also allows communities to define private extensions to carry
  information unique to those communities.  Each extension in a
  certificate is designated as either critical or non-critical.  A
  certificate-using system MUST reject the certificate if it encounters
  a critical extension it does not recognize or a critical extension
  that contains information that it cannot process.  A non-critical
  extension MAY be ignored if it is not recognized, but MUST be
  processed if it is recognized.  The following sections present
  recommended extensions used within Internet certificates and standard
  locations for information.  Communities may elect to use additional
  extensions; however, caution ought to be exercised in adopting any
  critical extensions in certificates that might prevent use in a
  general context.

RFC 5280 4.2.1.6:
  The subject alternative name extension allows identities to be bound
  to the subject of the certificate.  These identities may be included
  in addition to or in place of the identity in the subject field of
  the certificate.  Defined options include an Internet electronic mail
  address, a DNS name, an IP address, and a Uniform Resource Identifier
  (URI).  Other options exist, including completely local definitions.
  Multiple name forms, and multiple instances of each name form, MAY be
  included.  Whenever such identities are to be bound into a
  certificate, the subject alternative name (or issuer alternative
  name) extension MUST be used; however, a DNS name MAY also be
  represented in the subject field using the domainComponent attribute
  as described in Section 4.1.2.4.  Note that where such names are
  represented in the subject field implementations are not required to
  convert them into DNS names.

RFC 5280 4.2.1.6:
  The subjectAltName MAY carry additional name types through the use of
  the otherName field.  The format and semantics of the name are
  indicated through the OBJECT IDENTIFIER in the type-id field.  The
  name itself is conveyed as value field in otherName.  For example,
  Kerberos [RFC4120] format names can be encoded into the otherName,
  using a Kerberos 5 principal name OID and a SEQUENCE of the Realm and
  the PrincipalName.
-/
/-- The implementation can process this general name at this place. -/
def Recognition.ProcessesName (R : Recognition) (site : NameSite) : GeneralName → Prop
  | .otherName o _ => R.processesOtherName site o = true
  | g => R.processesNameForm site g.form = true

/-! ### ORAddress (4.2.1.6, Appendix A.1)

x400Address is "[3] ORAddress" in the implicitly tagged module (A.2), so
its value is the component list of the ORAddress SEQUENCE under tag [3].
ORAddress and its parts are defined in the explicitly tagged module A.1:
a tag marked IMPLICIT replaces the inner tag, any other tag wraps the
inner value; a tagged CHOICE is always wrapped. "specifications of Upper
Bounds MUST be regarded as mandatory" (A.1). Every SET here has
components with distinct tags; DER orders them by tag (X.690 10.3), which
for each of these SETs is their textual order. -/

/- No RFC rule: notation for one SEQUENCE or SET component, required or OPTIONAL (X.680 notation, not an RFC rule) -/
/-- One component of a SEQUENCE (or of a SET listed in DER tag order). -/
inductive Comp where
  /- No RFC rule: a required component (X.680 notation) -/
  | req (P : Node → Prop)
  /- No RFC rule: an OPTIONAL component (X.680 notation) -/
  | opt (P : Node → Prop)

/- No RFC rule: matches component values against a component list (X.680 notation) -/
/-- The values `cs` are the components described, in order, each optional
one present or absent. -/
def SeqComps : List Comp → List Node → Prop
  | [], cs => cs = []
  | .req P :: ps, cs => ∃ d r, cs = d :: r ∧ P d ∧ SeqComps ps r
  | .opt P :: ps, cs => SeqComps ps cs ∨ ∃ d r, cs = d :: r ∧ P d ∧ SeqComps ps r

/- No RFC rule: a tagged string with a SIZE range (X.680 notation) -/
/-- A string of kind `k` under tag `t` with SIZE (lo..hi) in characters. -/
def StrAt (t : Tag) (k : StringKind) (lo hi : Nat) (d : Node) : Prop :=
  ∃ c, d = .prim t c ∧ Str.SizeIn ⟨k, c⟩ lo (some hi)

/- No RFC rule: a universally tagged string with a SIZE range (X.680 notation) -/
/-- A string of kind `k` under its universal tag with SIZE (lo..hi). -/
def UStr (k : StringKind) (lo hi : Nat) (d : Node) : Prop := StrAt (Tag.univ k.tagNumber) k lo hi d

/- No RFC rule: SEQUENCE SIZE OF and SET SIZE OF element rule (X.680 notation) -/
/-- SEQUENCE SIZE (lo..hi) OF, or SET SIZE (lo..hi) OF, element rule. -/
def SizeOf (lo hi : Nat) (P : Node → Prop) (cs : List Node) : Prop :=
  lo ≤ cs.length ∧ cs.length ≤ hi ∧ ∀ d ∈ cs, P d

/- No RFC rule: a tagged INTEGER in a value range (X.680 notation) -/
/-- An INTEGER under tag `t` with a value in lo..hi. -/
def IntIn (t : Tag) (lo hi : Int) (d : Node) : Prop :=
  ∃ v, d = .prim t (intContent v) ∧ lo ≤ v ∧ v ≤ hi

/- No RFC rule: a CHOICE of NumericString and PrintableString with SIZE ranges (X.680 notation) -/
/-- A choice between NumericString and PrintableString of the given sizes. -/
def NumOrPrint (nlo nhi plo phi : Nat) (d : Node) : Prop :=
  UStr .numeric nlo nhi d ∨ UStr .printable plo phi d

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  CountryName ::= [APPLICATION 1] CHOICE {
     x121-dcc-code         NumericString
                             (SIZE (ub-country-name-numeric-length)),
     iso-3166-alpha2-code  PrintableString
                             (SIZE (ub-country-name-alpha-length)) }

RFC 5280 Appendix A.1:
  physical-delivery-country-name INTEGER ::= 8

  PhysicalDeliveryCountryName ::= CHOICE {
     x121-dcc-code NumericString (SIZE (ub-country-name-numeric-length)),
     iso-3166-alpha2-code PrintableString
                                 (SIZE (ub-country-name-alpha-length)) }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-country-name-alpha-length INTEGER ::= 2
  ub-country-name-numeric-length INTEGER ::= 3
-/
/-- CountryName ::= [APPLICATION 1] CHOICE { x121-dcc-code NumericString
(SIZE (ub-country-name-numeric-length = 3)), iso-3166-alpha2-code
PrintableString (SIZE (ub-country-name-alpha-length = 2)) }. Also the
type of PhysicalDeliveryCountryName, untagged. -/
def CountryChoice (d : Node) : Prop := NumOrPrint 3 3 2 2 d

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  PersonalName ::= SET {
     surname     [0] IMPLICIT PrintableString
                      (SIZE (1..ub-surname-length)),
     given-name  [1] IMPLICIT PrintableString
                      (SIZE (1..ub-given-name-length)) OPTIONAL,
     initials    [2] IMPLICIT PrintableString
                      (SIZE (1..ub-initials-length)) OPTIONAL,
     generation-qualifier [3] IMPLICIT PrintableString
                      (SIZE (1..ub-generation-qualifier-length))
                      OPTIONAL }
    -- see also teletex-personal-name

RFC 5280 Appendix A.1:
  teletex-personal-name INTEGER ::= 4

  TeletexPersonalName ::= SET {
     surname     [0] IMPLICIT TeletexString
                      (SIZE (1..ub-surname-length)),
     given-name  [1] IMPLICIT TeletexString
                      (SIZE (1..ub-given-name-length)) OPTIONAL,
     initials    [2] IMPLICIT TeletexString
                      (SIZE (1..ub-initials-length)) OPTIONAL,
     generation-qualifier [3] IMPLICIT TeletexString
                      (SIZE (1..ub-generation-qualifier-length))
                      OPTIONAL }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-generation-qualifier-length INTEGER ::= 3
  ub-given-name-length INTEGER ::= 16
  ub-initials-length INTEGER ::= 5

  ub-surname-length INTEGER ::= 40
-/
-- Also ITU-T X.690 clause 10.3 (not an RFC; its text is not quoted here).
/-- PersonalName and TeletexPersonalName: SET { surname [0] IMPLICIT
(SIZE (1..40)), given-name [1] IMPLICIT (SIZE (1..16)) OPTIONAL, initials
[2] IMPLICIT (SIZE (1..5)) OPTIONAL, generation-qualifier [3] IMPLICIT
(SIZE (1..3)) OPTIONAL }, strings of kind `k`. -/
def PersonalNameComps (k : StringKind) (cs : List Node) : Prop :=
  SeqComps [.req (StrAt (Tag.ctx 0) k 1 40), .opt (StrAt (Tag.ctx 1) k 1 16), .opt (StrAt (Tag.ctx 2) k 1 5),
    .opt (StrAt (Tag.ctx 3) k 1 3)] cs

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Built-in Standard Attributes

  BuiltInStandardAttributes ::= SEQUENCE {
     country-name                  CountryName OPTIONAL,
     administration-domain-name    AdministrationDomainName OPTIONAL,
     network-address           [0] IMPLICIT NetworkAddress OPTIONAL,
       -- see also extended-network-address
     terminal-identifier       [1] IMPLICIT TerminalIdentifier OPTIONAL,
     private-domain-name       [2] PrivateDomainName OPTIONAL,
     organization-name         [3] IMPLICIT OrganizationName OPTIONAL,
       -- see also teletex-organization-name
     numeric-user-identifier   [4] IMPLICIT NumericUserIdentifier
                                   OPTIONAL,
     personal-name             [5] IMPLICIT PersonalName OPTIONAL,
       -- see also teletex-personal-name
     organizational-unit-names [6] IMPLICIT OrganizationalUnitNames
                                   OPTIONAL }
       -- see also teletex-organizational-unit-names

RFC 5280 Appendix A.1:
  CountryName ::= [APPLICATION 1] CHOICE {
     x121-dcc-code         NumericString
                             (SIZE (ub-country-name-numeric-length)),
     iso-3166-alpha2-code  PrintableString
                             (SIZE (ub-country-name-alpha-length)) }

RFC 5280 Appendix A.1:
  AdministrationDomainName ::= [APPLICATION 2] CHOICE {
     numeric   NumericString   (SIZE (0..ub-domain-name-length)),
     printable PrintableString (SIZE (0..ub-domain-name-length)) }

RFC 5280 Appendix A.1:
  NetworkAddress ::= X121Address  -- see also extended-network-address

  X121Address ::= NumericString (SIZE (1..ub-x121-address-length))

RFC 5280 Appendix A.1:
  TerminalIdentifier ::= PrintableString (SIZE (1..ub-terminal-id-length))

RFC 5280 Appendix A.1:
  PrivateDomainName ::= CHOICE {
     numeric   NumericString   (SIZE (1..ub-domain-name-length)),
     printable PrintableString (SIZE (1..ub-domain-name-length)) }

RFC 5280 Appendix A.1:
  OrganizationName ::= PrintableString
                              (SIZE (1..ub-organization-name-length))
    -- see also teletex-organization-name

RFC 5280 Appendix A.1:
  NumericUserIdentifier ::= NumericString
                              (SIZE (1..ub-numeric-user-id-length))

RFC 5280 Appendix A.1:
  PersonalName ::= SET {
     surname     [0] IMPLICIT PrintableString
                      (SIZE (1..ub-surname-length)),
     given-name  [1] IMPLICIT PrintableString
                      (SIZE (1..ub-given-name-length)) OPTIONAL,
     initials    [2] IMPLICIT PrintableString
                      (SIZE (1..ub-initials-length)) OPTIONAL,
     generation-qualifier [3] IMPLICIT PrintableString
                      (SIZE (1..ub-generation-qualifier-length))
                      OPTIONAL }
    -- see also teletex-personal-name

RFC 5280 Appendix A.1:
  OrganizationalUnitNames ::= SEQUENCE SIZE (1..ub-organizational-units)
                               OF OrganizationalUnitName
    -- see also teletex-organizational-unit-names

  OrganizationalUnitName ::= PrintableString (SIZE
                      (1..ub-organizational-unit-name-length))

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-country-name-alpha-length INTEGER ::= 2
  ub-country-name-numeric-length INTEGER ::= 3

  ub-domain-name-length INTEGER ::= 16

  ub-generation-qualifier-length INTEGER ::= 3
  ub-given-name-length INTEGER ::= 16
  ub-initials-length INTEGER ::= 5

  ub-numeric-user-id-length INTEGER ::= 32
  ub-organization-name-length INTEGER ::= 64
  ub-organizational-unit-name-length INTEGER ::= 32
  ub-organizational-units INTEGER ::= 4

  ub-surname-length INTEGER ::= 40
  ub-terminal-id-length INTEGER ::= 24

  ub-x121-address-length INTEGER ::= 16
-/
/-- BuiltInStandardAttributes ::= SEQUENCE { country-name, administration-
domain-name, network-address [0] IMPLICIT, terminal-identifier [1]
IMPLICIT, private-domain-name [2], organization-name [3] IMPLICIT,
numeric-user-identifier [4] IMPLICIT, personal-name [5] IMPLICIT,
organizational-unit-names [6] IMPLICIT }, every component OPTIONAL. -/
def BuiltInStandardAttributesOk (d : Node) : Prop :=
  ∃ cs, d = seqDer cs ∧ SeqComps [
    -- CountryName ::= [APPLICATION 1] CHOICE
    .opt (fun x => ∃ v, x = .cons ⟨.application, 1⟩ [v] ∧ CountryChoice v),
    -- AdministrationDomainName ::= [APPLICATION 2] CHOICE { numeric
    -- NumericString (SIZE (0..16)), printable PrintableString (SIZE (0..16)) }
    .opt (fun x => ∃ v, x = .cons ⟨.application, 2⟩ [v] ∧ NumOrPrint 0 16 0 16 v),
    -- NetworkAddress ::= X121Address ::= NumericString (SIZE (1..16))
    .opt (StrAt (Tag.ctx 0) .numeric 1 16),
    -- TerminalIdentifier ::= PrintableString (SIZE (1..24))
    .opt (StrAt (Tag.ctx 1) .printable 1 24),
    -- PrivateDomainName ::= CHOICE { NumericString (SIZE (1..16)),
    -- PrintableString (SIZE (1..16)) }
    .opt (fun x => ∃ v, x = .cons (Tag.ctx 2) [v] ∧ NumOrPrint 1 16 1 16 v),
    -- OrganizationName ::= PrintableString (SIZE (1..64))
    .opt (StrAt (Tag.ctx 3) .printable 1 64),
    -- NumericUserIdentifier ::= NumericString (SIZE (1..32))
    .opt (StrAt (Tag.ctx 4) .numeric 1 32),
    -- PersonalName
    .opt (fun x => ∃ ps, x = .cons (Tag.ctx 5) ps ∧ PersonalNameComps .printable ps),
    -- OrganizationalUnitNames ::= SEQUENCE SIZE (1..4) OF PrintableString (SIZE (1..32))
    .opt (fun x => ∃ us, x = .cons (Tag.ctx 6) us ∧ SizeOf 1 4 (UStr .printable 1 32) us)] cs

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Built-in Domain-defined Attributes

  BuiltInDomainDefinedAttributes ::= SEQUENCE SIZE
                      (1..ub-domain-defined-attributes) OF
                      BuiltInDomainDefinedAttribute

  BuiltInDomainDefinedAttribute ::= SEQUENCE {
     type PrintableString (SIZE
                     (1..ub-domain-defined-attribute-type-length)),
     value PrintableString (SIZE
                     (1..ub-domain-defined-attribute-value-length)) }

RFC 5280 Appendix A.1:
  -- Extension Domain-defined Attributes

  teletex-domain-defined-attributes INTEGER ::= 6

  TeletexDomainDefinedAttributes ::= SEQUENCE SIZE
     (1..ub-domain-defined-attributes) OF TeletexDomainDefinedAttribute

  TeletexDomainDefinedAttribute ::= SEQUENCE {
          type TeletexString
                 (SIZE (1..ub-domain-defined-attribute-type-length)),
          value TeletexString
                 (SIZE (1..ub-domain-defined-attribute-value-length)) }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-domain-defined-attribute-type-length INTEGER ::= 8
  ub-domain-defined-attribute-value-length INTEGER ::= 128
-/
/-- A domain-defined attribute: SEQUENCE { type (SIZE (1..8)), value
(SIZE (1..128)) }, strings of kind `k`. -/
def DomainDefinedAttributeOk (k : StringKind) (d : Node) : Prop :=
  ∃ t v, d = seqDer [t, v] ∧ UStr k 1 8 t ∧ UStr k 1 128 v

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Built-in Domain-defined Attributes

  BuiltInDomainDefinedAttributes ::= SEQUENCE SIZE
                      (1..ub-domain-defined-attributes) OF
                      BuiltInDomainDefinedAttribute

  BuiltInDomainDefinedAttribute ::= SEQUENCE {
     type PrintableString (SIZE
                     (1..ub-domain-defined-attribute-type-length)),
     value PrintableString (SIZE
                     (1..ub-domain-defined-attribute-value-length)) }

RFC 5280 Appendix A.1:
  -- Extension Domain-defined Attributes

  teletex-domain-defined-attributes INTEGER ::= 6

  TeletexDomainDefinedAttributes ::= SEQUENCE SIZE
     (1..ub-domain-defined-attributes) OF TeletexDomainDefinedAttribute

  TeletexDomainDefinedAttribute ::= SEQUENCE {
          type TeletexString
                 (SIZE (1..ub-domain-defined-attribute-type-length)),
          value TeletexString
                 (SIZE (1..ub-domain-defined-attribute-value-length)) }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-domain-defined-attributes INTEGER ::= 4
  ub-domain-defined-attribute-type-length INTEGER ::= 8
  ub-domain-defined-attribute-value-length INTEGER ::= 128
-/
/-- BuiltInDomainDefinedAttributes ::= SEQUENCE SIZE (1..4) OF
BuiltInDomainDefinedAttribute (PrintableString); also
TeletexDomainDefinedAttributes with TeletexString. -/
def DomainDefinedAttributesOk (k : StringKind) (d : Node) : Prop :=
  ∃ xs, d = seqDer xs ∧ SizeOf 1 4 (DomainDefinedAttributeOk k) xs

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  PDSParameter ::= SET {
     printable-string PrintableString
                  (SIZE(1..ub-pds-parameter-length)) OPTIONAL,
     teletex-string TeletexString
                  (SIZE(1..ub-pds-parameter-length)) OPTIONAL }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-pds-parameter-length INTEGER ::= 30
-/
-- Also ITU-T X.690 clause 10.3 (not an RFC; its text is not quoted here).
/-- PDSParameter ::= SET { printable-string PrintableString
(SIZE (1..30)) OPTIONAL, teletex-string TeletexString (SIZE (1..30)) OPTIONAL } -/
def PDSParameterOk (d : Node) : Prop :=
  ∃ cs, d = setDer cs ∧ SeqComps [.opt (UStr .printable 1 30), .opt (UStr .teletex 1 30)] cs

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  unformatted-postal-address INTEGER ::= 16

  UnformattedPostalAddress ::= SET {
     printable-address SEQUENCE SIZE (1..ub-pds-physical-address-lines)
          OF PrintableString (SIZE (1..ub-pds-parameter-length)) OPTIONAL,
     teletex-string TeletexString
          (SIZE (1..ub-unformatted-address-length)) OPTIONAL }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-pds-parameter-length INTEGER ::= 30
  ub-pds-physical-address-lines INTEGER ::= 6

  ub-unformatted-address-length INTEGER ::= 180
-/
-- Also ITU-T X.690 clause 10.3 (not an RFC; its text is not quoted here).
/-- UnformattedPostalAddress ::= SET { printable-address SEQUENCE SIZE
(1..6) OF PrintableString (SIZE (1..30)) OPTIONAL, teletex-string
TeletexString (SIZE (1..180)) OPTIONAL } -/
def UnformattedPostalAddressOk (d : Node) : Prop :=
  ∃ cs, d = setDer cs ∧
    SeqComps [.opt (fun x => ∃ ls, x = seqDer ls ∧ SizeOf 1 6 (UStr .printable 1 30) ls),
      .opt (UStr .teletex 1 180)] cs

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  PresentationAddress ::= SEQUENCE {
      pSelector     [0] EXPLICIT OCTET STRING OPTIONAL,
      sSelector     [1] EXPLICIT OCTET STRING OPTIONAL,
      tSelector     [2] EXPLICIT OCTET STRING OPTIONAL,
      nAddresses    [3] EXPLICIT SET SIZE (1..MAX) OF OCTET STRING }
-/
-- Also ITU-T X.690 clause 11.6 (not an RFC; its text is not quoted here).
/-- PresentationAddress ::= SEQUENCE { pSelector [0] EXPLICIT OCTET STRING
OPTIONAL, sSelector [1] EXPLICIT OCTET STRING OPTIONAL, tSelector [2]
EXPLICIT OCTET STRING OPTIONAL, nAddresses [3] EXPLICIT SET SIZE (1..MAX)
OF OCTET STRING }; the SET OF in DER order (X.690 11.6). -/
def PresentationAddressComps (cs : List Node) : Prop :=
  let octets : Node → Prop := fun x => ∃ b, x = octetsDer b
  SeqComps [.opt (fun x => ∃ o, x = .cons (Tag.ctx 0) [o] ∧ octets o),
    .opt (fun x => ∃ o, x = .cons (Tag.ctx 1) [o] ∧ octets o),
    .opt (fun x => ∃ o, x = .cons (Tag.ctx 2) [o] ∧ octets o),
    .req (fun x => ∃ ns, x = .cons (Tag.ctx 3) [setDer ns] ∧ ns ≠ [] ∧ (∀ n ∈ ns, octets n) ∧ SetOfOrder .der ns)] cs

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  extended-network-address INTEGER ::= 22

  ExtendedNetworkAddress ::= CHOICE {
     e163-4-address SEQUENCE {
        number      [0] IMPLICIT NumericString
                         (SIZE (1..ub-e163-4-number-length)),
        sub-address [1] IMPLICIT NumericString
                         (SIZE (1..ub-e163-4-sub-address-length))
                         OPTIONAL },
     psap-address   [0] IMPLICIT PresentationAddress }

RFC 5280 Appendix A.1:
  PresentationAddress ::= SEQUENCE {
      pSelector     [0] EXPLICIT OCTET STRING OPTIONAL,
      sSelector     [1] EXPLICIT OCTET STRING OPTIONAL,
      tSelector     [2] EXPLICIT OCTET STRING OPTIONAL,
      nAddresses    [3] EXPLICIT SET SIZE (1..MAX) OF OCTET STRING }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-e163-4-number-length INTEGER ::= 15
  ub-e163-4-sub-address-length INTEGER ::= 40
-/
/-- ExtendedNetworkAddress ::= CHOICE { e163-4-address SEQUENCE { number
[0] IMPLICIT NumericString (SIZE (1..15)), sub-address [1] IMPLICIT
NumericString (SIZE (1..40)) OPTIONAL }, psap-address [0] IMPLICIT
PresentationAddress } -/
def ExtendedNetworkAddressOk (d : Node) : Prop :=
  (∃ cs, d = seqDer cs ∧ SeqComps [.req (StrAt (Tag.ctx 0) .numeric 1 15), .opt (StrAt (Tag.ctx 1) .numeric 1 40)] cs) ∨
  (∃ cs, d = .cons (Tag.ctx 0) cs ∧ PresentationAddressComps cs)

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Extension types and attribute values

  common-name INTEGER ::= 1

  CommonName ::= PrintableString (SIZE (1..ub-common-name-length))

  teletex-common-name INTEGER ::= 2

  TeletexCommonName ::= TeletexString (SIZE (1..ub-common-name-length))

  teletex-organization-name INTEGER ::= 3

  TeletexOrganizationName ::=
                  TeletexString (SIZE (1..ub-organization-name-length))

  teletex-personal-name INTEGER ::= 4

  TeletexPersonalName ::= SET {
     surname     [0] IMPLICIT TeletexString
                      (SIZE (1..ub-surname-length)),
     given-name  [1] IMPLICIT TeletexString
                      (SIZE (1..ub-given-name-length)) OPTIONAL,
     initials    [2] IMPLICIT TeletexString
                      (SIZE (1..ub-initials-length)) OPTIONAL,
     generation-qualifier [3] IMPLICIT TeletexString
                      (SIZE (1..ub-generation-qualifier-length))
                      OPTIONAL }

  teletex-organizational-unit-names INTEGER ::= 5

  TeletexOrganizationalUnitNames ::= SEQUENCE SIZE
        (1..ub-organizational-units) OF TeletexOrganizationalUnitName

  TeletexOrganizationalUnitName ::= TeletexString
                    (SIZE (1..ub-organizational-unit-name-length))

  pds-name INTEGER ::= 7

  PDSName ::= PrintableString (SIZE (1..ub-pds-name-length))

  physical-delivery-country-name INTEGER ::= 8

  PhysicalDeliveryCountryName ::= CHOICE {
     x121-dcc-code NumericString (SIZE (ub-country-name-numeric-length)),
     iso-3166-alpha2-code PrintableString
                                 (SIZE (ub-country-name-alpha-length)) }

  postal-code INTEGER ::= 9

  PostalCode ::= CHOICE {
     numeric-code   NumericString (SIZE (1..ub-postal-code-length)),
     printable-code PrintableString (SIZE (1..ub-postal-code-length)) }

  physical-delivery-office-name INTEGER ::= 10

  PhysicalDeliveryOfficeName ::= PDSParameter

  physical-delivery-office-number INTEGER ::= 11

  PhysicalDeliveryOfficeNumber ::= PDSParameter

  extension-OR-address-components INTEGER ::= 12

  ExtensionORAddressComponents ::= PDSParameter

  physical-delivery-personal-name INTEGER ::= 13

  PhysicalDeliveryPersonalName ::= PDSParameter

  physical-delivery-organization-name INTEGER ::= 14

  PhysicalDeliveryOrganizationName ::= PDSParameter

  extension-physical-delivery-address-components INTEGER ::= 15

  ExtensionPhysicalDeliveryAddressComponents ::= PDSParameter

  unformatted-postal-address INTEGER ::= 16

  UnformattedPostalAddress ::= SET {
     printable-address SEQUENCE SIZE (1..ub-pds-physical-address-lines)
          OF PrintableString (SIZE (1..ub-pds-parameter-length)) OPTIONAL,
     teletex-string TeletexString
          (SIZE (1..ub-unformatted-address-length)) OPTIONAL }

  street-address INTEGER ::= 17

  StreetAddress ::= PDSParameter

  post-office-box-address INTEGER ::= 18

  PostOfficeBoxAddress ::= PDSParameter

  poste-restante-address INTEGER ::= 19

  PosteRestanteAddress ::= PDSParameter

  unique-postal-name INTEGER ::= 20

  UniquePostalName ::= PDSParameter

  local-postal-attributes INTEGER ::= 21

  LocalPostalAttributes ::= PDSParameter

  PDSParameter ::= SET {
     printable-string PrintableString
                  (SIZE(1..ub-pds-parameter-length)) OPTIONAL,
     teletex-string TeletexString
                  (SIZE(1..ub-pds-parameter-length)) OPTIONAL }

  extended-network-address INTEGER ::= 22

  ExtendedNetworkAddress ::= CHOICE {
     e163-4-address SEQUENCE {
        number      [0] IMPLICIT NumericString
                         (SIZE (1..ub-e163-4-number-length)),
        sub-address [1] IMPLICIT NumericString
                         (SIZE (1..ub-e163-4-sub-address-length))
                         OPTIONAL },
     psap-address   [0] IMPLICIT PresentationAddress }

  PresentationAddress ::= SEQUENCE {
      pSelector     [0] EXPLICIT OCTET STRING OPTIONAL,
      sSelector     [1] EXPLICIT OCTET STRING OPTIONAL,
      tSelector     [2] EXPLICIT OCTET STRING OPTIONAL,
      nAddresses    [3] EXPLICIT SET SIZE (1..MAX) OF OCTET STRING }

  terminal-type  INTEGER ::= 23

  TerminalType ::= INTEGER {
     telex        (3),
     teletex      (4),
     g3-facsimile (5),
     g4-facsimile (6),
     ia5-terminal (7),
     videotex     (8) } (0..ub-integer-options)

RFC 5280 Appendix A.1:
  -- Extension Domain-defined Attributes

  teletex-domain-defined-attributes INTEGER ::= 6

  TeletexDomainDefinedAttributes ::= SEQUENCE SIZE
     (1..ub-domain-defined-attributes) OF TeletexDomainDefinedAttribute

  TeletexDomainDefinedAttribute ::= SEQUENCE {
          type TeletexString
                 (SIZE (1..ub-domain-defined-attribute-type-length)),
          value TeletexString
                 (SIZE (1..ub-domain-defined-attribute-value-length)) }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-common-name-length INTEGER ::= 64
  ub-country-name-alpha-length INTEGER ::= 2
  ub-country-name-numeric-length INTEGER ::= 3
  ub-domain-defined-attributes INTEGER ::= 4
  ub-domain-defined-attribute-type-length INTEGER ::= 8
  ub-domain-defined-attribute-value-length INTEGER ::= 128

  ub-e163-4-number-length INTEGER ::= 15
  ub-e163-4-sub-address-length INTEGER ::= 40
  ub-generation-qualifier-length INTEGER ::= 3
  ub-given-name-length INTEGER ::= 16
  ub-initials-length INTEGER ::= 5
  ub-integer-options INTEGER ::= 256

  ub-organization-name-length INTEGER ::= 64
  ub-organizational-unit-name-length INTEGER ::= 32
  ub-organizational-units INTEGER ::= 4
  ub-pds-name-length INTEGER ::= 16
  ub-pds-parameter-length INTEGER ::= 30
  ub-pds-physical-address-lines INTEGER ::= 6
  ub-postal-code-length INTEGER ::= 16

  ub-surname-length INTEGER ::= 40

  ub-unformatted-address-length INTEGER ::= 180
-/
/-- The value of an extension attribute, by its extension-attribute-type
(Appendix A.1, "Extension types and attribute values"). Types A.1 does not
define are ANY. -/
def ExtensionAttributeValueOk (n : Int) (v : Node) : Prop :=
  -- common-name 1: PrintableString (SIZE (1..ub-common-name-length = 64))
  if n = 1 then UStr .printable 1 64 v
  -- teletex-common-name 2, teletex-organization-name 3: TeletexString (SIZE (1..64))
  else if n = 2 ∨ n = 3 then UStr .teletex 1 64 v
  -- teletex-personal-name 4
  else if n = 4 then ∃ ps, v = setDer ps ∧ PersonalNameComps .teletex ps
  -- teletex-organizational-unit-names 5: SEQUENCE SIZE (1..4) OF TeletexString (SIZE (1..32))
  else if n = 5 then ∃ us, v = seqDer us ∧ SizeOf 1 4 (UStr .teletex 1 32) us
  -- teletex-domain-defined-attributes 6
  else if n = 6 then DomainDefinedAttributesOk .teletex v
  -- pds-name 7: PrintableString (SIZE (1..16))
  else if n = 7 then UStr .printable 1 16 v
  -- physical-delivery-country-name 8
  else if n = 8 then CountryChoice v
  -- postal-code 9: CHOICE { NumericString (SIZE (1..16)), PrintableString (SIZE (1..16)) }
  else if n = 9 then NumOrPrint 1 16 1 16 v
  -- 10..15 and 17..21: PDSParameter
  else if (10 ≤ n ∧ n ≤ 15) ∨ (17 ≤ n ∧ n ≤ 21) then PDSParameterOk v
  -- unformatted-postal-address 16
  else if n = 16 then UnformattedPostalAddressOk v
  -- extended-network-address 22
  else if n = 22 then ExtendedNetworkAddressOk v
  -- terminal-type 23: INTEGER (0..ub-integer-options = 256)
  else if n = 23 then IntIn (Tag.univ 2) 0 256 v
  else True

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Extension Attributes

  ExtensionAttributes ::= SET SIZE (1..ub-extension-attributes) OF
                 ExtensionAttribute

  ExtensionAttribute ::=  SEQUENCE {
     extension-attribute-type [0] IMPLICIT INTEGER
                     (0..ub-extension-attributes),
     extension-attribute-value [1]
                     ANY DEFINED BY extension-attribute-type }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-extension-attributes INTEGER ::= 256
-/
/-- ExtensionAttribute ::= SEQUENCE { extension-attribute-type [0] IMPLICIT
INTEGER (0..ub-extension-attributes = 256), extension-attribute-value [1]
ANY DEFINED BY extension-attribute-type } -/
def ExtensionAttributeOk (d : Node) : Prop :=
  ∃ n v, d = seqDer [.prim (Tag.ctx 0) (intContent n), .cons (Tag.ctx 1) [v]] ∧ 0 ≤ n ∧ n ≤ 256 ∧
    ExtensionAttributeValueOk n v

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Extension Attributes

  ExtensionAttributes ::= SET SIZE (1..ub-extension-attributes) OF
                 ExtensionAttribute

  ExtensionAttribute ::=  SEQUENCE {
     extension-attribute-type [0] IMPLICIT INTEGER
                     (0..ub-extension-attributes),
     extension-attribute-value [1]
                     ANY DEFINED BY extension-attribute-type }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-extension-attributes INTEGER ::= 256
-/
-- Also ITU-T X.690 clause 11.6 (not an RFC; its text is not quoted here).
/-- ExtensionAttributes ::= SET SIZE (1..256) OF ExtensionAttribute, in DER
SET OF order (X.690 11.6). -/
def ExtensionAttributesOk (d : Node) : Prop :=
  ∃ xs, d = setDer xs ∧ SizeOf 1 256 ExtensionAttributeOk xs ∧ SetOfOrder .der xs

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- X.400 address syntax starts here

  ORAddress ::= SEQUENCE {
     built-in-standard-attributes BuiltInStandardAttributes,
     built-in-domain-defined-attributes
                     BuiltInDomainDefinedAttributes OPTIONAL,
     -- see also teletex-domain-defined-attributes
     extension-attributes ExtensionAttributes OPTIONAL }

RFC 5280 Appendix A.2:
  GeneralName ::= CHOICE {
       otherName                 [0]  AnotherName,
       rfc822Name                [1]  IA5String,
       dNSName                   [2]  IA5String,
       x400Address               [3]  ORAddress,
       directoryName             [4]  Name,
       ediPartyName              [5]  EDIPartyName,
       uniformResourceIdentifier [6]  IA5String,
       iPAddress                 [7]  OCTET STRING,
       registeredID              [8]  OBJECT IDENTIFIER }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds
  ub-name INTEGER ::= 32768
  ub-common-name INTEGER ::= 64
  ub-locality-name INTEGER ::= 128
  ub-state-name INTEGER ::= 128
  ub-organization-name INTEGER ::= 64
  ub-organizational-unit-name INTEGER ::= 64
  ub-title INTEGER ::= 64
  ub-serial-number INTEGER ::= 64
  ub-match INTEGER ::= 128
  ub-emailaddress-length INTEGER ::= 255
  ub-common-name-length INTEGER ::= 64
  ub-country-name-alpha-length INTEGER ::= 2
  ub-country-name-numeric-length INTEGER ::= 3
  ub-domain-defined-attributes INTEGER ::= 4
  ub-domain-defined-attribute-type-length INTEGER ::= 8
  ub-domain-defined-attribute-value-length INTEGER ::= 128
  ub-domain-name-length INTEGER ::= 16
  ub-extension-attributes INTEGER ::= 256
  ub-e163-4-number-length INTEGER ::= 15
  ub-e163-4-sub-address-length INTEGER ::= 40
  ub-generation-qualifier-length INTEGER ::= 3
  ub-given-name-length INTEGER ::= 16
  ub-initials-length INTEGER ::= 5
  ub-integer-options INTEGER ::= 256
  ub-numeric-user-id-length INTEGER ::= 32
  ub-organization-name-length INTEGER ::= 64
  ub-organizational-unit-name-length INTEGER ::= 32
  ub-organizational-units INTEGER ::= 4
  ub-pds-name-length INTEGER ::= 16
  ub-pds-parameter-length INTEGER ::= 30
  ub-pds-physical-address-lines INTEGER ::= 6
  ub-postal-code-length INTEGER ::= 16
  ub-pseudonym INTEGER ::= 128
  ub-surname-length INTEGER ::= 40
  ub-terminal-id-length INTEGER ::= 24
  ub-unformatted-address-length INTEGER ::= 180
  ub-x121-address-length INTEGER ::= 16
-/
/-- ORAddress ::= SEQUENCE { built-in-standard-attributes,
built-in-domain-defined-attributes OPTIONAL, extension-attributes OPTIONAL } -/
def ORAddressSyntax (cs : List Node) : Prop :=
  SeqComps [.req BuiltInStandardAttributesOk, .opt (DomainDefinedAttributesOk .printable),
    .opt ExtensionAttributesOk] cs

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
  GeneralName ::= CHOICE {
       otherName                       [0]     OtherName,
       rfc822Name                      [1]     IA5String,
       dNSName                         [2]     IA5String,
       x400Address                     [3]     ORAddress,
       directoryName                   [4]     Name,
       ediPartyName                    [5]     EDIPartyName,
       uniformResourceIdentifier       [6]     IA5String,
       iPAddress                       [7]     OCTET STRING,
       registeredID                    [8]     OBJECT IDENTIFIER }

RFC 5280 4.2.1.6:
  If the subjectAltName extension is present, the sequence MUST contain
  at least one entry.  Unlike the subject field, conforming CAs MUST
  NOT issue certificates with subjectAltNames containing empty
  GeneralName fields.  For example, an rfc822Name is represented as an
  IA5String.  While an empty string is a valid IA5String, such an
  rfc822Name is not permitted by this profile.  The behavior of clients
  that encounter such a certificate when processing a certification
  path is not defined by this profile.
-/
def isIA5 (s : Bytes) : Prop := ∀ c ∈ s.codes, c < 128

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
  GeneralName ::= CHOICE {
       otherName                       [0]     OtherName,
       rfc822Name                      [1]     IA5String,
       dNSName                         [2]     IA5String,
       x400Address                     [3]     ORAddress,
       directoryName                   [4]     Name,
       ediPartyName                    [5]     EDIPartyName,
       uniformResourceIdentifier       [6]     IA5String,
       iPAddress                       [7]     OCTET STRING,
       registeredID                    [8]     OBJECT IDENTIFIER }

RFC 5280 4.2.1.6:
  OtherName ::= SEQUENCE {
       type-id    OBJECT IDENTIFIER,
       value      [0] EXPLICIT ANY DEFINED BY type-id }

RFC 5280 4.2.1.6:
  EDIPartyName ::= SEQUENCE {
       nameAssigner            [0]     DirectoryString OPTIONAL,
       partyName               [1]     DirectoryString }

RFC 5280 Appendix A.1:
  -- X.400 address syntax starts here

  ORAddress ::= SEQUENCE {
     built-in-standard-attributes BuiltInStandardAttributes,
     built-in-domain-defined-attributes
                     BuiltInDomainDefinedAttributes OPTIONAL,
     -- see also teletex-domain-defined-attributes
     extension-attributes ExtensionAttributes OPTIONAL }

RFC 5280 4.2.1.6:
  When the subjectAltName extension contains a DN in the directoryName,
  the encoding rules are the same as those specified for the issuer
  field in Section 4.1.2.4.  The DN MUST be unique for each subject
  entity certified by the one CA as defined by the issuer field.  A CA
  MAY issue more than one certificate with the same DN to the same
  subject entity.
-/
def GeneralName.Syntax : GeneralName → Prop
  | .otherName o _ => o.valid
  | .rfc822Name s => isIA5 s
  | .dNSName s => isIA5 s
  | .x400Address cs => ORAddressSyntax cs
  | .directoryName n => n.Syntax
  | .ediPartyName a p => (∀ s, a = some s → DirectoryStringSyntax s) ∧ DirectoryStringSyntax p
  | .uniformResourceIdentifier s => isIA5 s
  | .iPAddress _ => True
  | .registeredID o => o.valid

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
  GeneralNames ::= SEQUENCE SIZE (1..MAX) OF GeneralName

RFC 5280 4.2.1.6:
  If the subjectAltName extension is present, the sequence MUST contain
  at least one entry.  Unlike the subject field, conforming CAs MUST
  NOT issue certificates with subjectAltNames containing empty
  GeneralName fields.  For example, an rfc822Name is represented as an
  IA5String.  While an empty string is a valid IA5String, such an
  rfc822Name is not permitted by this profile.  The behavior of clients
  that encounter such a certificate when processing a certification
  path is not defined by this profile.
-/
/-- GeneralNames ::= SEQUENCE SIZE (1..MAX) OF GeneralName -/
def GeneralNamesSyntax (gs : List GeneralName) : Prop := gs ≠ [] ∧ ∀ g ∈ gs, g.Syntax

/- No RFC rule: the component encodings of a GeneralNames sequence -/
def generalNamesChildren (gs : List GeneralName) : List Node := gs.map GeneralName.der

/-! ### Extension value types -/

/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  Qualifier ::= CHOICE {
       cPSuri           CPSuri,
       userNotice       UserNotice }

  CPSuri ::= IA5String

  UserNotice ::= SEQUENCE {
       noticeRef        NoticeReference OPTIONAL,
       explicitText     DisplayText OPTIONAL }

  NoticeReference ::= SEQUENCE {
       organization     DisplayText,
       noticeNumbers    SEQUENCE OF INTEGER }

RFC 5280 4.2.1.4:
  The noticeRef field, if used, names an organization and
  identifies, by number, a particular textual statement prepared by
  that organization.  For example, it might identify the
  organization "CertsRUs" and notice number 1.  In a typical
  implementation, the application software will have a notice file
  containing the current set of notices for CertsRUs; the
  application will extract the notice text from the file and display
  it.  Messages MAY be multilingual, allowing the software to select
  the particular language message for its own environment.
-/
/-- PolicyQualifierInfo (4.2.1.4). `other` is a qualifier whose id is not
id-qt-cps or id-qt-unotice (Appendix A.2 allows augmenting the list). -/
structure NoticeReference where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
    Qualifier ::= CHOICE {
         cPSuri           CPSuri,
         userNotice       UserNotice }

    CPSuri ::= IA5String

    UserNotice ::= SEQUENCE {
         noticeRef        NoticeReference OPTIONAL,
         explicitText     DisplayText OPTIONAL }

    NoticeReference ::= SEQUENCE {
         organization     DisplayText,
         noticeNumbers    SEQUENCE OF INTEGER }

  RFC 5280 4.2.1.4:
    DisplayText ::= CHOICE {
         ia5String        IA5String      (SIZE (1..200)),
         visibleString    VisibleString  (SIZE (1..200)),
         bmpString        BMPString      (SIZE (1..200)),
         utf8String       UTF8String     (SIZE (1..200)) }

  RFC 5280 4.2.1.4:
    The noticeRef field, if used, names an organization and
    identifies, by number, a particular textual statement prepared by
    that organization.  For example, it might identify the
    organization "CertsRUs" and notice number 1.  In a typical
    implementation, the application software will have a notice file
    containing the current set of notices for CertsRUs; the
    application will extract the notice text from the file and display
    it.  Messages MAY be multilingual, allowing the software to select
    the particular language message for its own environment.
  -/
  organization : Str
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
    Qualifier ::= CHOICE {
         cPSuri           CPSuri,
         userNotice       UserNotice }

    CPSuri ::= IA5String

    UserNotice ::= SEQUENCE {
         noticeRef        NoticeReference OPTIONAL,
         explicitText     DisplayText OPTIONAL }

    NoticeReference ::= SEQUENCE {
         organization     DisplayText,
         noticeNumbers    SEQUENCE OF INTEGER }

  RFC 5280 4.2.1.4:
    The noticeRef field, if used, names an organization and
    identifies, by number, a particular textual statement prepared by
    that organization.  For example, it might identify the
    organization "CertsRUs" and notice number 1.  In a typical
    implementation, the application software will have a notice file
    containing the current set of notices for CertsRUs; the
    application will extract the notice text from the file and display
    it.  Messages MAY be multilingual, allowing the software to select
    the particular language message for its own environment.
  -/
  noticeNumbers : List Int
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  PolicyQualifierInfo ::= SEQUENCE {
       policyQualifierId  PolicyQualifierId,
       qualifier          ANY DEFINED BY policyQualifierId }

  -- policyQualifierIds for Internet policy qualifiers

  id-qt          OBJECT IDENTIFIER ::=  { id-pkix 2 }
  id-qt-cps      OBJECT IDENTIFIER ::=  { id-qt 1 }
  id-qt-unotice  OBJECT IDENTIFIER ::=  { id-qt 2 }

  PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )

RFC 5280 4.2.1.4:
  Qualifier ::= CHOICE {
       cPSuri           CPSuri,
       userNotice       UserNotice }

  CPSuri ::= IA5String

  UserNotice ::= SEQUENCE {
       noticeRef        NoticeReference OPTIONAL,
       explicitText     DisplayText OPTIONAL }

  NoticeReference ::= SEQUENCE {
       organization     DisplayText,
       noticeNumbers    SEQUENCE OF INTEGER }

RFC 5280 Appendix A.2:
  PolicyQualifierInfo ::= SEQUENCE {
       policyQualifierId  PolicyQualifierId,
       qualifier          ANY DEFINED BY policyQualifierId }

  -- Implementations that recognize additional policy qualifiers MUST
  -- augment the following definition for PolicyQualifierId

  PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )
-/
inductive PolicyQualifier where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
    The CPS Pointer qualifier contains a pointer to a Certification
    Practice Statement (CPS) published by the CA.  The pointer is in the
    form of a URI.  Processing requirements for this qualifier are a
    local matter.  No action is mandated by this specification regardless
    of the criticality value asserted for the extension.

  RFC 5280 4.2.1.4:
    Qualifier ::= CHOICE {
         cPSuri           CPSuri,
         userNotice       UserNotice }

    CPSuri ::= IA5String

    UserNotice ::= SEQUENCE {
         noticeRef        NoticeReference OPTIONAL,
         explicitText     DisplayText OPTIONAL }

    NoticeReference ::= SEQUENCE {
         organization     DisplayText,
         noticeNumbers    SEQUENCE OF INTEGER }
  -/
  | cps (uri : Bytes)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
    The user notice has two optional fields: the noticeRef field and the
    explicitText field.  Conforming CAs SHOULD NOT use the noticeRef
    option.

  RFC 5280 4.2.1.4:
    The noticeRef field, if used, names an organization and
    identifies, by number, a particular textual statement prepared by
    that organization.  For example, it might identify the
    organization "CertsRUs" and notice number 1.  In a typical
    implementation, the application software will have a notice file
    containing the current set of notices for CertsRUs; the
    application will extract the notice text from the file and display
    it.  Messages MAY be multilingual, allowing the software to select
    the particular language message for its own environment.

  RFC 5280 4.2.1.4:
    An explicitText field includes the textual statement directly in
    the certificate.  The explicitText field is a string with a
    maximum size of 200 characters.  Conforming CAs SHOULD use the
    UTF8String encoding for explicitText, but MAY use IA5String.
    Conforming CAs MUST NOT encode explicitText as VisibleString or
    BMPString.  The explicitText string SHOULD NOT include any control
    characters (e.g., U+0000 to U+001F and U+007F to U+009F).  When
    the UTF8String encoding is used, all character sequences SHOULD be
    normalized according to Unicode normalization form C (NFC) [NFC].

  RFC 5280 4.2.1.4:
    Qualifier ::= CHOICE {
         cPSuri           CPSuri,
         userNotice       UserNotice }

    CPSuri ::= IA5String

    UserNotice ::= SEQUENCE {
         noticeRef        NoticeReference OPTIONAL,
         explicitText     DisplayText OPTIONAL }

    NoticeReference ::= SEQUENCE {
         organization     DisplayText,
         noticeNumbers    SEQUENCE OF INTEGER }
  -/
  | userNotice (noticeRef : Option NoticeReference) (explicitText : Option Str)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
    To promote interoperability, this profile RECOMMENDS that policy
    information terms consist of only an OID.  Where an OID alone is
    insufficient, this profile strongly recommends that the use of
    qualifiers be limited to those identified in this section.  When
    qualifiers are used with the special policy anyPolicy, they MUST be
    limited to the qualifiers identified in this section.  Only those
    qualifiers returned as a result of path validation are considered.

  RFC 5280 Appendix A.2:
    PolicyQualifierInfo ::= SEQUENCE {
         policyQualifierId  PolicyQualifierId,
         qualifier          ANY DEFINED BY policyQualifierId }

    -- Implementations that recognize additional policy qualifiers MUST
    -- augment the following definition for PolicyQualifierId

    PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )
  -/
  | other (id : Oid) (qualifier : Node)
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  The certificate policies extension contains a sequence of one or more
  policy information terms, each of which consists of an object
  identifier (OID) and optional qualifiers.  Optional qualifiers, which
  MAY be present, are not expected to change the definition of the
  policy.  A certificate policy OID MUST NOT appear more than once in a
  certificate policies extension.

RFC 5280 4.2.1.4:
  certificatePolicies ::= SEQUENCE SIZE (1..MAX) OF PolicyInformation

  PolicyInformation ::= SEQUENCE {
       policyIdentifier   CertPolicyId,
       policyQualifiers   SEQUENCE SIZE (1..MAX) OF
                               PolicyQualifierInfo OPTIONAL }

  CertPolicyId ::= OBJECT IDENTIFIER

RFC 5280 4.2.1.4:
  PolicyQualifierInfo ::= SEQUENCE {
       policyQualifierId  PolicyQualifierId,
       qualifier          ANY DEFINED BY policyQualifierId }

  -- policyQualifierIds for Internet policy qualifiers

  id-qt          OBJECT IDENTIFIER ::=  { id-pkix 2 }
  id-qt-cps      OBJECT IDENTIFIER ::=  { id-qt 1 }
  id-qt-unotice  OBJECT IDENTIFIER ::=  { id-qt 2 }

  PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )
-/
structure PolicyInformation where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
    The certificate policies extension contains a sequence of one or more
    policy information terms, each of which consists of an object
    identifier (OID) and optional qualifiers.  Optional qualifiers, which
    MAY be present, are not expected to change the definition of the
    policy.  A certificate policy OID MUST NOT appear more than once in a
    certificate policies extension.

  RFC 5280 4.2.1.4:
    certificatePolicies ::= SEQUENCE SIZE (1..MAX) OF PolicyInformation

    PolicyInformation ::= SEQUENCE {
         policyIdentifier   CertPolicyId,
         policyQualifiers   SEQUENCE SIZE (1..MAX) OF
                                 PolicyQualifierInfo OPTIONAL }

    CertPolicyId ::= OBJECT IDENTIFIER
  -/
  policyIdentifier : Oid
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
    The certificate policies extension contains a sequence of one or more
    policy information terms, each of which consists of an object
    identifier (OID) and optional qualifiers.  Optional qualifiers, which
    MAY be present, are not expected to change the definition of the
    policy.  A certificate policy OID MUST NOT appear more than once in a
    certificate policies extension.

  RFC 5280 4.2.1.4:
    certificatePolicies ::= SEQUENCE SIZE (1..MAX) OF PolicyInformation

    PolicyInformation ::= SEQUENCE {
         policyIdentifier   CertPolicyId,
         policyQualifiers   SEQUENCE SIZE (1..MAX) OF
                                 PolicyQualifierInfo OPTIONAL }

    CertPolicyId ::= OBJECT IDENTIFIER
  -/
  policyQualifiers : Option (List PolicyQualifier)
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
  id-ce-nameConstraints OBJECT IDENTIFIER ::=  { id-ce 30 }

  NameConstraints ::= SEQUENCE {
       permittedSubtrees       [0]     GeneralSubtrees OPTIONAL,
       excludedSubtrees        [1]     GeneralSubtrees OPTIONAL }

  GeneralSubtrees ::= SEQUENCE SIZE (1..MAX) OF GeneralSubtree
  GeneralSubtree ::= SEQUENCE {
       base                    GeneralName,
       minimum         [0]     BaseDistance DEFAULT 0,
       maximum         [1]     BaseDistance OPTIONAL }

  BaseDistance ::= INTEGER (0..MAX)
-/
structure GeneralSubtree where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
    id-ce-nameConstraints OBJECT IDENTIFIER ::=  { id-ce 30 }

    NameConstraints ::= SEQUENCE {
         permittedSubtrees       [0]     GeneralSubtrees OPTIONAL,
         excludedSubtrees        [1]     GeneralSubtrees OPTIONAL }

    GeneralSubtrees ::= SEQUENCE SIZE (1..MAX) OF GeneralSubtree
    GeneralSubtree ::= SEQUENCE {
         base                    GeneralName,
         minimum         [0]     BaseDistance DEFAULT 0,
         maximum         [1]     BaseDistance OPTIONAL }

    BaseDistance ::= INTEGER (0..MAX)

  RFC 5280 4.2.1.10:
    Restrictions are defined in terms of permitted or excluded name
    subtrees.  Any name matching a restriction in the excludedSubtrees
    field is invalid regardless of information appearing in the
    permittedSubtrees.  Conforming CAs MUST mark this extension as
    critical and SHOULD NOT impose name constraints on the x400Address,
    ediPartyName, or registeredID name forms.  Conforming CAs MUST NOT
    issue certificates where name constraints is an empty sequence.  That
    is, either the permittedSubtrees field or the excludedSubtrees MUST
    be present.
  -/
  base : GeneralName
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
    id-ce-nameConstraints OBJECT IDENTIFIER ::=  { id-ce 30 }

    NameConstraints ::= SEQUENCE {
         permittedSubtrees       [0]     GeneralSubtrees OPTIONAL,
         excludedSubtrees        [1]     GeneralSubtrees OPTIONAL }

    GeneralSubtrees ::= SEQUENCE SIZE (1..MAX) OF GeneralSubtree
    GeneralSubtree ::= SEQUENCE {
         base                    GeneralName,
         minimum         [0]     BaseDistance DEFAULT 0,
         maximum         [1]     BaseDistance OPTIONAL }

    BaseDistance ::= INTEGER (0..MAX)

  RFC 5280 4.2.1.10:
    Within this profile, the minimum and maximum fields are not used with
    any name forms, thus, the minimum MUST be zero, and maximum MUST be
    absent.  However, if an application encounters a critical name
    constraints extension that specifies other values for minimum or
    maximum for a name form that appears in a subsequent certificate, the
    application MUST either process these fields or reject the
    certificate.
  -/
  minimum : Nat
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
    id-ce-nameConstraints OBJECT IDENTIFIER ::=  { id-ce 30 }

    NameConstraints ::= SEQUENCE {
         permittedSubtrees       [0]     GeneralSubtrees OPTIONAL,
         excludedSubtrees        [1]     GeneralSubtrees OPTIONAL }

    GeneralSubtrees ::= SEQUENCE SIZE (1..MAX) OF GeneralSubtree
    GeneralSubtree ::= SEQUENCE {
         base                    GeneralName,
         minimum         [0]     BaseDistance DEFAULT 0,
         maximum         [1]     BaseDistance OPTIONAL }

    BaseDistance ::= INTEGER (0..MAX)

  RFC 5280 4.2.1.10:
    Within this profile, the minimum and maximum fields are not used with
    any name forms, thus, the minimum MUST be zero, and maximum MUST be
    absent.  However, if an application encounters a critical name
    constraints extension that specifies other values for minimum or
    maximum for a name form that appears in a subsequent certificate, the
    application MUST either process these fields or reject the
    certificate.
  -/
  maximum : Option Nat
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.2.1.13:
  id-ce-cRLDistributionPoints OBJECT IDENTIFIER ::=  { id-ce 31 }

  CRLDistributionPoints ::= SEQUENCE SIZE (1..MAX) OF DistributionPoint

  DistributionPoint ::= SEQUENCE {
       distributionPoint       [0]     DistributionPointName OPTIONAL,
       reasons                 [1]     ReasonFlags OPTIONAL,
       cRLIssuer               [2]     GeneralNames OPTIONAL }

  DistributionPointName ::= CHOICE {
       fullName                [0]     GeneralNames,
       nameRelativeToCRLIssuer [1]     RelativeDistinguishedName }

RFC 5280 4.2.1.13:
  When the distributionPoint field is present, it contains either a
  SEQUENCE of general names or a single value, nameRelativeToCRLIssuer.
  If the DistributionPointName contains multiple values, each name
  describes a different mechanism to obtain the same CRL.  For example,
  the same CRL could be available for retrieval through both LDAP and
  HTTP.
-/
inductive DistributionPointName where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
    When the distributionPoint field is present, it contains either a
    SEQUENCE of general names or a single value, nameRelativeToCRLIssuer.
    If the DistributionPointName contains multiple values, each name
    describes a different mechanism to obtain the same CRL.  For example,
    the same CRL could be available for retrieval through both LDAP and
    HTTP.

  RFC 5280 4.2.1.13:
    id-ce-cRLDistributionPoints OBJECT IDENTIFIER ::=  { id-ce 31 }

    CRLDistributionPoints ::= SEQUENCE SIZE (1..MAX) OF DistributionPoint

    DistributionPoint ::= SEQUENCE {
         distributionPoint       [0]     DistributionPointName OPTIONAL,
         reasons                 [1]     ReasonFlags OPTIONAL,
         cRLIssuer               [2]     GeneralNames OPTIONAL }

    DistributionPointName ::= CHOICE {
         fullName                [0]     GeneralNames,
         nameRelativeToCRLIssuer [1]     RelativeDistinguishedName }
  -/
  | fullName (names : List GeneralName)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
    If the DistributionPointName contains the single value
    nameRelativeToCRLIssuer, the value provides a distinguished name
    fragment.  The fragment is appended to the X.500 distinguished name
    of the CRL issuer to obtain the distribution point name.  If the
    cRLIssuer field in the DistributionPoint is present, then the name
    fragment is appended to the distinguished name that it contains;
    otherwise, the name fragment is appended to the certificate issuer
    distinguished name.  Conforming CAs SHOULD NOT use
    nameRelativeToCRLIssuer to specify distribution point names.  The
    DistributionPointName MUST NOT use the nameRelativeToCRLIssuer
    alternative when cRLIssuer contains more than one distinguished name.

  RFC 5280 4.2.1.13:
    id-ce-cRLDistributionPoints OBJECT IDENTIFIER ::=  { id-ce 31 }

    CRLDistributionPoints ::= SEQUENCE SIZE (1..MAX) OF DistributionPoint

    DistributionPoint ::= SEQUENCE {
         distributionPoint       [0]     DistributionPointName OPTIONAL,
         reasons                 [1]     ReasonFlags OPTIONAL,
         cRLIssuer               [2]     GeneralNames OPTIONAL }

    DistributionPointName ::= CHOICE {
         fullName                [0]     GeneralNames,
         nameRelativeToCRLIssuer [1]     RelativeDistinguishedName }
  -/
  | nameRelativeToCRLIssuer (rdn : RDN)
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.2.1.13:
  The cRLDistributionPoints extension is a SEQUENCE of
  DistributionPoint.  A DistributionPoint consists of three fields,
  each of which is optional: distributionPoint, reasons, and cRLIssuer.
  While each of these fields is optional, a DistributionPoint MUST NOT
  consist of only the reasons field; either distributionPoint or
  cRLIssuer MUST be present.  If the certificate issuer is not the CRL
  issuer, then the cRLIssuer field MUST be present and contain the Name
  of the CRL issuer.  If the certificate issuer is also the CRL issuer,
  then conforming CAs MUST omit the cRLIssuer field and MUST include
  the distributionPoint field.

RFC 5280 4.2.1.13:
  id-ce-cRLDistributionPoints OBJECT IDENTIFIER ::=  { id-ce 31 }

  CRLDistributionPoints ::= SEQUENCE SIZE (1..MAX) OF DistributionPoint

  DistributionPoint ::= SEQUENCE {
       distributionPoint       [0]     DistributionPointName OPTIONAL,
       reasons                 [1]     ReasonFlags OPTIONAL,
       cRLIssuer               [2]     GeneralNames OPTIONAL }

  DistributionPointName ::= CHOICE {
       fullName                [0]     GeneralNames,
       nameRelativeToCRLIssuer [1]     RelativeDistinguishedName }

RFC 5280 4.2.1.13:
  ReasonFlags ::= BIT STRING {
       unused                  (0),
       keyCompromise           (1),
       cACompromise            (2),
       affiliationChanged      (3),
       superseded              (4),
       cessationOfOperation    (5),
       certificateHold         (6),
       privilegeWithdrawn      (7),
       aACompromise            (8) }
-/
structure DistributionPoint where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
    The cRLDistributionPoints extension is a SEQUENCE of
    DistributionPoint.  A DistributionPoint consists of three fields,
    each of which is optional: distributionPoint, reasons, and cRLIssuer.
    While each of these fields is optional, a DistributionPoint MUST NOT
    consist of only the reasons field; either distributionPoint or
    cRLIssuer MUST be present.  If the certificate issuer is not the CRL
    issuer, then the cRLIssuer field MUST be present and contain the Name
    of the CRL issuer.  If the certificate issuer is also the CRL issuer,
    then conforming CAs MUST omit the cRLIssuer field and MUST include
    the distributionPoint field.

  RFC 5280 4.2.1.13:
    When the distributionPoint field is present, it contains either a
    SEQUENCE of general names or a single value, nameRelativeToCRLIssuer.
    If the DistributionPointName contains multiple values, each name
    describes a different mechanism to obtain the same CRL.  For example,
    the same CRL could be available for retrieval through both LDAP and
    HTTP.
  -/
  distributionPoint : Option DistributionPointName
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
    If the DistributionPoint omits the reasons field, the CRL MUST
    include revocation information for all reasons.  This profile
    RECOMMENDS against segmenting CRLs by reason code.  When a conforming
    CA includes a cRLDistributionPoints extension in a certificate, it
    MUST include at least one DistributionPoint that points to a CRL that
    covers the certificate for all reasons.

  RFC 5280 4.2.1.13:
    ReasonFlags ::= BIT STRING {
         unused                  (0),
         keyCompromise           (1),
         cACompromise            (2),
         affiliationChanged      (3),
         superseded              (4),
         cessationOfOperation    (5),
         certificateHold         (6),
         privilegeWithdrawn      (7),
         aACompromise            (8) }
  -/
  reasons : Option (List Bool)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
    The cRLDistributionPoints extension is a SEQUENCE of
    DistributionPoint.  A DistributionPoint consists of three fields,
    each of which is optional: distributionPoint, reasons, and cRLIssuer.
    While each of these fields is optional, a DistributionPoint MUST NOT
    consist of only the reasons field; either distributionPoint or
    cRLIssuer MUST be present.  If the certificate issuer is not the CRL
    issuer, then the cRLIssuer field MUST be present and contain the Name
    of the CRL issuer.  If the certificate issuer is also the CRL issuer,
    then conforming CAs MUST omit the cRLIssuer field and MUST include
    the distributionPoint field.

  RFC 5280 4.2.1.13:
    The cRLIssuer identifies the entity that signs and issues the CRL.
    If present, the cRLIssuer MUST only contain the distinguished name
    (DN) from the issuer field of the CRL to which the DistributionPoint
    is pointing.  The encoding of the name in the cRLIssuer field MUST be
    exactly the same as the encoding in issuer field of the CRL.  If the
    cRLIssuer field is included and the DN in that field does not
    correspond to an X.500 or LDAP directory entry where CRL is located,
    then conforming CAs MUST include the distributionPoint field.
  -/
  cRLIssuer : Option (List GeneralName)
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.2.2.1:
  id-pe-authorityInfoAccess OBJECT IDENTIFIER ::= { id-pe 1 }

  AuthorityInfoAccessSyntax  ::=
          SEQUENCE SIZE (1..MAX) OF AccessDescription

  AccessDescription  ::=  SEQUENCE {
          accessMethod          OBJECT IDENTIFIER,
          accessLocation        GeneralName  }

  id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }

  id-ad-caIssuers OBJECT IDENTIFIER ::= { id-ad 2 }

  id-ad-ocsp OBJECT IDENTIFIER ::= { id-ad 1 }

RFC 5280 4.2.2.1:
  Each entry in the sequence AuthorityInfoAccessSyntax describes the
  format and location of additional information provided by the issuer
  of the certificate in which this extension appears.  The type and
  format of the information are specified by the accessMethod field;
  the accessLocation field specifies the location of the information.
  The retrieval mechanism may be implied by the accessMethod or
  specified by accessLocation.
-/
structure AccessDescription where
  /- RFC text (verbatim):
  RFC 5280 4.2.2.1:
    Each entry in the sequence AuthorityInfoAccessSyntax describes the
    format and location of additional information provided by the issuer
    of the certificate in which this extension appears.  The type and
    format of the information are specified by the accessMethod field;
    the accessLocation field specifies the location of the information.
    The retrieval mechanism may be implied by the accessMethod or
    specified by accessLocation.

  RFC 5280 4.2.2.1:
    Additional access descriptors may be defined in other PKIX
    specifications.
  -/
  accessMethod : Oid
  /- RFC text (verbatim):
  RFC 5280 4.2.2.1:
    Each entry in the sequence AuthorityInfoAccessSyntax describes the
    format and location of additional information provided by the issuer
    of the certificate in which this extension appears.  The type and
    format of the information are specified by the accessMethod field;
    the accessLocation field specifies the location of the information.
    The retrieval mechanism may be implied by the accessMethod or
    specified by accessLocation.
  -/
  accessLocation : GeneralName
  deriving Repr

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  Attribute               ::= SEQUENCE {
        type             AttributeType,
        values    SET OF AttributeValue }
              -- at least one value is required

  AttributeType           ::= OBJECT IDENTIFIER

  AttributeValue          ::= ANY -- DEFINED BY AttributeType

RFC 5280 4.2.1.8:
  id-ce-subjectDirectoryAttributes OBJECT IDENTIFIER ::=  { id-ce 9 }

  SubjectDirectoryAttributes ::= SEQUENCE SIZE (1..MAX) OF Attribute
-/
/-- Attribute (Appendix A.1): SET OF AttributeValue, at least one value. -/
structure Attribute where
  /- RFC text (verbatim):
  RFC 5280 Appendix A.1:
    Attribute               ::= SEQUENCE {
          type             AttributeType,
          values    SET OF AttributeValue }
                -- at least one value is required

    AttributeType           ::= OBJECT IDENTIFIER

    AttributeValue          ::= ANY -- DEFINED BY AttributeType
  -/
  type : Oid
  /- RFC text (verbatim):
  RFC 5280 Appendix A.1:
    Attribute               ::= SEQUENCE {
          type             AttributeType,
          values    SET OF AttributeValue }
                -- at least one value is required

    AttributeType           ::= OBJECT IDENTIFIER

    AttributeValue          ::= ANY -- DEFINED BY AttributeType
  -/
  values : List Node
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.2:
  Each extension includes an OID and an ASN.1 structure.  When an
  extension appears in a certificate, the OID appears as the field
  extnID and the corresponding ASN.1 DER encoded structure is the value
  of the octet string extnValue.  A certificate MUST NOT include more
  than one instance of a particular extension.  For example, a
  certificate may contain only one authority key identifier extension
  (Section 4.2.1.1).  An extension includes the boolean critical, with
  a default value of FALSE.  The text for each extension specifies the
  acceptable values for the critical field for CAs conforming to this
  profile.

RFC 5280 4.2.1:
  This section identifies standard certificate extensions defined in
  [X.509] for use in the Internet PKI.  Each extension is associated
  with an OID defined in [X.509].  These OIDs are members of the id-ce
  arc, which is defined by the following:

  id-ce   OBJECT IDENTIFIER ::=  { joint-iso-ccitt(2) ds(5) 29 }

RFC 5280 4.2.2:
  This section defines two extensions for use in the Internet Public
  Key Infrastructure.  These extensions may be used to direct
  applications to on-line information about the issuer or the subject.
  Each extension contains a sequence of access methods and access
  locations.  The access method is an object identifier that indicates
  the type of information that is available.  The access location is a
  GeneralName that implicitly specifies the location and format of the
  information and the method for obtaining the information.
-/
/-- The decoded value of each extension of sections 4.2.1 and 4.2.2. -/
inductive ExtValue where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.1:
    The authority key identifier extension provides a means of
    identifying the public key corresponding to the private key used to
    sign a certificate.  This extension is used where an issuer has
    multiple signing keys (either due to multiple concurrent key pairs or
    due to changeover).  The identification MAY be based on either the
    key identifier (the subject key identifier in the issuer's
    certificate) or the issuer name and serial number.

  RFC 5280 4.2.1.1:
    id-ce-authorityKeyIdentifier OBJECT IDENTIFIER ::=  { id-ce 35 }

    AuthorityKeyIdentifier ::= SEQUENCE {
       keyIdentifier             [0] KeyIdentifier           OPTIONAL,
       authorityCertIssuer       [1] GeneralNames            OPTIONAL,
       authorityCertSerialNumber [2] CertificateSerialNumber OPTIONAL  }

    KeyIdentifier ::= OCTET STRING

  RFC 5280 Appendix A.2:
    -- authority key identifier OID and syntax

    id-ce-authorityKeyIdentifier OBJECT IDENTIFIER ::=  { id-ce 35 }

    AuthorityKeyIdentifier ::= SEQUENCE {
        keyIdentifier             [0] KeyIdentifier            OPTIONAL,
        authorityCertIssuer       [1] GeneralNames             OPTIONAL,
        authorityCertSerialNumber [2] CertificateSerialNumber  OPTIONAL }
        -- authorityCertIssuer and authorityCertSerialNumber MUST both
        -- be present or both be absent

    KeyIdentifier ::= OCTET STRING
  -/
  | authorityKeyIdentifier (keyIdentifier : Option Bytes) (authorityCertIssuer : Option (List GeneralName))
      (authorityCertSerialNumber : Option Int)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.2:
    The subject key identifier extension provides a means of identifying
    certificates that contain a particular public key.

  RFC 5280 4.2.1.2:
    id-ce-subjectKeyIdentifier OBJECT IDENTIFIER ::=  { id-ce 14 }

    SubjectKeyIdentifier ::= KeyIdentifier
  -/
  | subjectKeyIdentifier (keyIdentifier : Bytes)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
    The key usage extension defines the purpose (e.g., encipherment,
    signature, certificate signing) of the key contained in the
    certificate.  The usage restriction might be employed when a key that
    could be used for more than one operation is to be restricted.  For
    example, when an RSA key should be used only to verify signatures on
    objects other than public key certificates and CRLs, the
    digitalSignature and/or nonRepudiation bits would be asserted.
    Likewise, when an RSA key should be used only for key management, the
    keyEncipherment bit would be asserted.

  RFC 5280 4.2.1.3:
    id-ce-keyUsage OBJECT IDENTIFIER ::=  { id-ce 15 }

    KeyUsage ::= BIT STRING {
         digitalSignature        (0),
         nonRepudiation          (1), -- recent editions of X.509 have
                              -- renamed this bit to contentCommitment
         keyEncipherment         (2),
         dataEncipherment        (3),
         keyAgreement            (4),
         keyCertSign             (5),
         cRLSign                 (6),
         encipherOnly            (7),
         decipherOnly            (8) }

  RFC 5280 4.2.1.3:
    Bits in the KeyUsage type are used as follows:

       The digitalSignature bit is asserted when the subject public key
       is used for verifying digital signatures, other than signatures on
       certificates (bit 5) and CRLs (bit 6), such as those used in an
       entity authentication service, a data origin authentication
       service, and/or an integrity service.

       The nonRepudiation bit is asserted when the subject public key is
       used to verify digital signatures, other than signatures on
       certificates (bit 5) and CRLs (bit 6), used to provide a non-
       repudiation service that protects against the signing entity
       falsely denying some action.  In the case of later conflict, a
       reliable third party may determine the authenticity of the signed
       data.  (Note that recent editions of X.509 have renamed the
       nonRepudiation bit to contentCommitment.)

       The keyEncipherment bit is asserted when the subject public key is
       used for enciphering private or secret keys, i.e., for key
       transport.  For example, this bit shall be set when an RSA public
       key is to be used for encrypting a symmetric content-decryption
       key or an asymmetric private key.

       The dataEncipherment bit is asserted when the subject public key
       is used for directly enciphering raw user data without the use of
       an intermediate symmetric cipher.  Note that the use of this bit
       is extremely uncommon; almost all applications use key transport
       or key agreement to establish a symmetric key.

       The keyAgreement bit is asserted when the subject public key is
       used for key agreement.  For example, when a Diffie-Hellman key is
       to be used for key management, then this bit is set.

       The keyCertSign bit is asserted when the subject public key is
       used for verifying signatures on public key certificates.  If the
       keyCertSign bit is asserted, then the cA bit in the basic
       constraints extension (Section 4.2.1.9) MUST also be asserted.

       The cRLSign bit is asserted when the subject public key is used
       for verifying signatures on certificate revocation lists (e.g.,
       CRLs, delta CRLs, or ARLs).

       The meaning of the encipherOnly bit is undefined in the absence of
       the keyAgreement bit.  When the encipherOnly bit is asserted and
       the keyAgreement bit is also set, the subject public key may be
       used only for enciphering data while performing key agreement.

       The meaning of the decipherOnly bit is undefined in the absence of
       the keyAgreement bit.  When the decipherOnly bit is asserted and
       the keyAgreement bit is also set, the subject public key may be
       used only for deciphering data while performing key agreement.
  -/
  /-- Bit i asserted iff `bits[i]` is true; bits 0..8 are digitalSignature,
  nonRepudiation, keyEncipherment, dataEncipherment, keyAgreement,
  keyCertSign, cRLSign, encipherOnly, decipherOnly. -/
  | keyUsage (bits : List Bool)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
    The certificate policies extension contains a sequence of one or more
    policy information terms, each of which consists of an object
    identifier (OID) and optional qualifiers.  Optional qualifiers, which
    MAY be present, are not expected to change the definition of the
    policy.  A certificate policy OID MUST NOT appear more than once in a
    certificate policies extension.

  RFC 5280 4.2.1.4:
    id-ce-certificatePolicies OBJECT IDENTIFIER ::=  { id-ce 32 }

    anyPolicy OBJECT IDENTIFIER ::= { id-ce-certificatePolicies 0 }

  RFC 5280 4.2.1.4:
    certificatePolicies ::= SEQUENCE SIZE (1..MAX) OF PolicyInformation

    PolicyInformation ::= SEQUENCE {
         policyIdentifier   CertPolicyId,
         policyQualifiers   SEQUENCE SIZE (1..MAX) OF
                                 PolicyQualifierInfo OPTIONAL }

    CertPolicyId ::= OBJECT IDENTIFIER
  -/
  | certificatePolicies (policies : List PolicyInformation)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.5:
    This extension is used in CA certificates.  It lists one or more
    pairs of OIDs; each pair includes an issuerDomainPolicy and a
    subjectDomainPolicy.  The pairing indicates the issuing CA considers
    its issuerDomainPolicy equivalent to the subject CA's
    subjectDomainPolicy.

  RFC 5280 4.2.1.5:
    id-ce-policyMappings OBJECT IDENTIFIER ::=  { id-ce 33 }

    PolicyMappings ::= SEQUENCE SIZE (1..MAX) OF SEQUENCE {
         issuerDomainPolicy      CertPolicyId,
         subjectDomainPolicy     CertPolicyId }
  -/
  | policyMappings (pairs : List (Oid × Oid))
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    The subject alternative name extension allows identities to be bound
    to the subject of the certificate.  These identities may be included
    in addition to or in place of the identity in the subject field of
    the certificate.  Defined options include an Internet electronic mail
    address, a DNS name, an IP address, and a Uniform Resource Identifier
    (URI).  Other options exist, including completely local definitions.
    Multiple name forms, and multiple instances of each name form, MAY be
    included.  Whenever such identities are to be bound into a
    certificate, the subject alternative name (or issuer alternative
    name) extension MUST be used; however, a DNS name MAY also be
    represented in the subject field using the domainComponent attribute
    as described in Section 4.1.2.4.  Note that where such names are
    represented in the subject field implementations are not required to
    convert them into DNS names.

  RFC 5280 4.2.1.6:
    id-ce-subjectAltName OBJECT IDENTIFIER ::=  { id-ce 17 }

    SubjectAltName ::= GeneralNames

  RFC 5280 4.2.1.6:
    GeneralNames ::= SEQUENCE SIZE (1..MAX) OF GeneralName
  -/
  | subjectAltName (names : List GeneralName)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.7:
    As with Section 4.2.1.6, this extension is used to associate Internet
    style identities with the certificate issuer.  Issuer alternative
    name MUST be encoded as in 4.2.1.6.  Issuer alternative names are not
    processed as part of the certification path validation algorithm in
    Section 6.  (That is, issuer alternative names are not used in name
    chaining and name constraints are not enforced.)

  RFC 5280 4.2.1.7:
    id-ce-issuerAltName OBJECT IDENTIFIER ::=  { id-ce 18 }

    IssuerAltName ::= GeneralNames
  -/
  | issuerAltName (names : List GeneralName)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.8:
    The subject directory attributes extension is used to convey
    identification attributes (e.g., nationality) of the subject.  The
    extension is defined as a sequence of one or more attributes.
    Conforming CAs MUST mark this extension as non-critical.

  RFC 5280 4.2.1.8:
    id-ce-subjectDirectoryAttributes OBJECT IDENTIFIER ::=  { id-ce 9 }

    SubjectDirectoryAttributes ::= SEQUENCE SIZE (1..MAX) OF Attribute

  RFC 5280 Appendix A.1:
    Attribute               ::= SEQUENCE {
          type             AttributeType,
          values    SET OF AttributeValue }
                -- at least one value is required

    AttributeType           ::= OBJECT IDENTIFIER

    AttributeValue          ::= ANY -- DEFINED BY AttributeType
  -/
  | subjectDirectoryAttributes (attrs : List Attribute)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.9:
    The basic constraints extension identifies whether the subject of the
    certificate is a CA and the maximum depth of valid certification
    paths that include this certificate.

  RFC 5280 4.2.1.9:
    The cA boolean indicates whether the certified public key may be used
    to verify certificate signatures.  If the cA boolean is not asserted,
    then the keyCertSign bit in the key usage extension MUST NOT be
    asserted.  If the basic constraints extension is not present in a
    version 3 certificate, or the extension is present but the cA boolean
    is not asserted, then the certified public key MUST NOT be used to
    verify certificate signatures.

  RFC 5280 4.2.1.9:
    The pathLenConstraint field is meaningful only if the cA boolean is
    asserted and the key usage extension, if present, asserts the
    keyCertSign bit (Section 4.2.1.3).  In this case, it gives the
    maximum number of non-self-issued intermediate certificates that may
    follow this certificate in a valid certification path.  (Note: The
    last certificate in the certification path is not an intermediate
    certificate, and is not included in this limit.  Usually, the last
    certificate is an end entity certificate, but it can be a CA
    certificate.)  A pathLenConstraint of zero indicates that no non-
    self-issued intermediate CA certificates may follow in a valid
    certification path.  Where it appears, the pathLenConstraint field
    MUST be greater than or equal to zero.  Where pathLenConstraint does
    not appear, no limit is imposed.

  RFC 5280 4.2.1.9:
    id-ce-basicConstraints OBJECT IDENTIFIER ::=  { id-ce 19 }

    BasicConstraints ::= SEQUENCE {
         cA                      BOOLEAN DEFAULT FALSE,
         pathLenConstraint       INTEGER (0..MAX) OPTIONAL }
  -/
  | basicConstraints (cA : Bool) (pathLenConstraint : Option Nat)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
    Restrictions are defined in terms of permitted or excluded name
    subtrees.  Any name matching a restriction in the excludedSubtrees
    field is invalid regardless of information appearing in the
    permittedSubtrees.  Conforming CAs MUST mark this extension as
    critical and SHOULD NOT impose name constraints on the x400Address,
    ediPartyName, or registeredID name forms.  Conforming CAs MUST NOT
    issue certificates where name constraints is an empty sequence.  That
    is, either the permittedSubtrees field or the excludedSubtrees MUST
    be present.

  RFC 5280 4.2.1.10:
    id-ce-nameConstraints OBJECT IDENTIFIER ::=  { id-ce 30 }

    NameConstraints ::= SEQUENCE {
         permittedSubtrees       [0]     GeneralSubtrees OPTIONAL,
         excludedSubtrees        [1]     GeneralSubtrees OPTIONAL }

    GeneralSubtrees ::= SEQUENCE SIZE (1..MAX) OF GeneralSubtree
    GeneralSubtree ::= SEQUENCE {
         base                    GeneralName,
         minimum         [0]     BaseDistance DEFAULT 0,
         maximum         [1]     BaseDistance OPTIONAL }

    BaseDistance ::= INTEGER (0..MAX)
  -/
  | nameConstraints (permitted : Option (List GeneralSubtree)) (excluded : Option (List GeneralSubtree))
  /- RFC text (verbatim):
  RFC 5280 4.2.1.11:
    The policy constraints extension can be used in certificates issued
    to CAs.  The policy constraints extension constrains path validation
    in two ways.  It can be used to prohibit policy mapping or require
    that each certificate in a path contain an acceptable policy
    identifier.

  RFC 5280 4.2.1.11:
    If the inhibitPolicyMapping field is present, the value indicates the
    number of additional certificates that may appear in the path before
    policy mapping is no longer permitted.  For example, a value of one
    indicates that policy mapping may be processed in certificates issued
    by the subject of this certificate, but not in additional
    certificates in the path.

  RFC 5280 4.2.1.11:
    If the requireExplicitPolicy field is present, the value of
    requireExplicitPolicy indicates the number of additional certificates
    that may appear in the path before an explicit policy is required for
    the entire path.  When an explicit policy is required, it is
    necessary for all certificates in the path to contain an acceptable
    policy identifier in the certificate policies extension.  An
    acceptable policy identifier is the identifier of a policy required
    by the user of the certification path or the identifier of a policy
    that has been declared equivalent through policy mapping.

  RFC 5280 4.2.1.11:
    id-ce-policyConstraints OBJECT IDENTIFIER ::=  { id-ce 36 }

    PolicyConstraints ::= SEQUENCE {
         requireExplicitPolicy           [0] SkipCerts OPTIONAL,
         inhibitPolicyMapping            [1] SkipCerts OPTIONAL }

    SkipCerts ::= INTEGER (0..MAX)
  -/
  | policyConstraints (requireExplicitPolicy : Option Nat) (inhibitPolicyMapping : Option Nat)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.12:
    This extension indicates one or more purposes for which the certified
    public key may be used, in addition to or in place of the basic
    purposes indicated in the key usage extension.  In general, this
    extension will appear only in end entity certificates.  This
    extension is defined as follows:

  RFC 5280 4.2.1.12:
    id-ce-extKeyUsage OBJECT IDENTIFIER ::= { id-ce 37 }

    ExtKeyUsageSyntax ::= SEQUENCE SIZE (1..MAX) OF KeyPurposeId

    KeyPurposeId ::= OBJECT IDENTIFIER
  -/
  | extKeyUsage (purposes : List Oid)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
    The cRLDistributionPoints extension is a SEQUENCE of
    DistributionPoint.  A DistributionPoint consists of three fields,
    each of which is optional: distributionPoint, reasons, and cRLIssuer.
    While each of these fields is optional, a DistributionPoint MUST NOT
    consist of only the reasons field; either distributionPoint or
    cRLIssuer MUST be present.  If the certificate issuer is not the CRL
    issuer, then the cRLIssuer field MUST be present and contain the Name
    of the CRL issuer.  If the certificate issuer is also the CRL issuer,
    then conforming CAs MUST omit the cRLIssuer field and MUST include
    the distributionPoint field.

  RFC 5280 4.2.1.13:
    id-ce-cRLDistributionPoints OBJECT IDENTIFIER ::=  { id-ce 31 }

    CRLDistributionPoints ::= SEQUENCE SIZE (1..MAX) OF DistributionPoint

    DistributionPoint ::= SEQUENCE {
         distributionPoint       [0]     DistributionPointName OPTIONAL,
         reasons                 [1]     ReasonFlags OPTIONAL,
         cRLIssuer               [2]     GeneralNames OPTIONAL }

    DistributionPointName ::= CHOICE {
         fullName                [0]     GeneralNames,
         nameRelativeToCRLIssuer [1]     RelativeDistinguishedName }
  -/
  | cRLDistributionPoints (points : List DistributionPoint)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.14:
    The inhibit anyPolicy extension can be used in certificates issued to
    CAs.  The inhibit anyPolicy extension indicates that the special
    anyPolicy OID, with the value { 2 5 29 32 0 }, is not considered an
    explicit match for other certificate policies except when it appears
    in an intermediate self-issued CA certificate.  The value indicates
    the number of additional non-self-issued certificates that may appear
    in the path before anyPolicy is no longer permitted.  For example, a
    value of one indicates that anyPolicy may be processed in
    certificates issued by the subject of this certificate, but not in
    additional certificates in the path.

  RFC 5280 4.2.1.14:
    id-ce-inhibitAnyPolicy OBJECT IDENTIFIER ::=  { id-ce 54 }

    InhibitAnyPolicy ::= SkipCerts

    SkipCerts ::= INTEGER (0..MAX)
  -/
  | inhibitAnyPolicy (skipCerts : Nat)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.15:
    The freshest CRL extension identifies how delta CRL information is
    obtained.  The extension MUST be marked as non-critical by conforming
    CAs.  Further discussion of CRL management is contained in Section 5.

  RFC 5280 4.2.1.15:
    The same syntax is used for this extension and the
    cRLDistributionPoints extension, and is described in Section
    4.2.1.13.  The same conventions apply to both extensions.

  RFC 5280 4.2.1.15:
    id-ce-freshestCRL OBJECT IDENTIFIER ::=  { id-ce 46 }

    FreshestCRL ::= CRLDistributionPoints
  -/
  | freshestCRL (points : List DistributionPoint)
  /- RFC text (verbatim):
  RFC 5280 4.2.2.1:
    The authority information access extension indicates how to access
    information and services for the issuer of the certificate in which
    the extension appears.  Information and services may include on-line
    validation services and CA policy data.  (The location of CRLs is not
    specified in this extension; that information is provided by the
    cRLDistributionPoints extension.)  This extension may be included in
    end entity or CA certificates.  Conforming CAs MUST mark this
    extension as non-critical.

  RFC 5280 4.2.2.1:
    id-pe-authorityInfoAccess OBJECT IDENTIFIER ::= { id-pe 1 }

    AuthorityInfoAccessSyntax  ::=
            SEQUENCE SIZE (1..MAX) OF AccessDescription

    AccessDescription  ::=  SEQUENCE {
            accessMethod          OBJECT IDENTIFIER,
            accessLocation        GeneralName  }

    id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }

    id-ad-caIssuers OBJECT IDENTIFIER ::= { id-ad 2 }

    id-ad-ocsp OBJECT IDENTIFIER ::= { id-ad 1 }
  -/
  | authorityInfoAccess (descriptions : List AccessDescription)
  /- RFC text (verbatim):
  RFC 5280 4.2.2.2:
    The subject information access extension indicates how to access
    information and services for the subject of the certificate in which
    the extension appears.  When the subject is a CA, information and
    services may include certificate validation services and CA policy
    data.  When the subject is an end entity, the information describes
    the type of services offered and how to access them.  In this case,
    the contents of this extension are defined in the protocol
    specifications for the supported services.  This extension may be
    included in end entity or CA certificates.  Conforming CAs MUST mark
    this extension as non-critical.

  RFC 5280 4.2.2.2:
    id-pe-subjectInfoAccess OBJECT IDENTIFIER ::= { id-pe 11 }

    SubjectInfoAccessSyntax  ::=
            SEQUENCE SIZE (1..MAX) OF AccessDescription

    AccessDescription  ::=  SEQUENCE {
            accessMethod          OBJECT IDENTIFIER,
            accessLocation        GeneralName  }
  -/
  | subjectInfoAccess (descriptions : List AccessDescription)
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.2:
  Each extension includes an OID and an ASN.1 structure.  When an
  extension appears in a certificate, the OID appears as the field
  extnID and the corresponding ASN.1 DER encoded structure is the value
  of the octet string extnValue.  A certificate MUST NOT include more
  than one instance of a particular extension.  For example, a
  certificate may contain only one authority key identifier extension
  (Section 4.2.1.1).  An extension includes the boolean critical, with
  a default value of FALSE.  The text for each extension specifies the
  acceptable values for the critical field for CAs conforming to this
  profile.
-/
def ExtValue.oid : ExtValue → Oid
  | .authorityKeyIdentifier .. => oidAuthorityKeyIdentifier
  | .subjectKeyIdentifier .. => oidSubjectKeyIdentifier
  | .keyUsage .. => oidKeyUsage
  | .certificatePolicies .. => oidCertificatePolicies
  | .policyMappings .. => oidPolicyMappings
  | .subjectAltName .. => oidSubjectAltName
  | .issuerAltName .. => oidIssuerAltName
  | .subjectDirectoryAttributes .. => oidSubjectDirectoryAttributes
  | .basicConstraints .. => oidBasicConstraints
  | .nameConstraints .. => oidNameConstraints
  | .policyConstraints .. => oidPolicyConstraints
  | .extKeyUsage .. => oidExtKeyUsage
  | .cRLDistributionPoints .. => oidCrlDistributionPoints
  | .inhibitAnyPolicy .. => oidInhibitAnyPolicy
  | .freshestCRL .. => oidFreshestCrl
  | .authorityInfoAccess .. => oidAuthorityInfoAccess
  | .subjectInfoAccess .. => oidSubjectInfoAccess

/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  Qualifier ::= CHOICE {
       cPSuri           CPSuri,
       userNotice       UserNotice }

  CPSuri ::= IA5String

  UserNotice ::= SEQUENCE {
       noticeRef        NoticeReference OPTIONAL,
       explicitText     DisplayText OPTIONAL }

  NoticeReference ::= SEQUENCE {
       organization     DisplayText,
       noticeNumbers    SEQUENCE OF INTEGER }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def NoticeReference.der (n : NoticeReference) : Node :=
  seqDer [n.organization.der, seqDer (n.noticeNumbers.map intDer)]

/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  PolicyQualifierInfo ::= SEQUENCE {
       policyQualifierId  PolicyQualifierId,
       qualifier          ANY DEFINED BY policyQualifierId }

  -- policyQualifierIds for Internet policy qualifiers

  id-qt          OBJECT IDENTIFIER ::=  { id-pkix 2 }
  id-qt-cps      OBJECT IDENTIFIER ::=  { id-qt 1 }
  id-qt-unotice  OBJECT IDENTIFIER ::=  { id-qt 2 }

  PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )

RFC 5280 4.2.1.4:
  Qualifier ::= CHOICE {
       cPSuri           CPSuri,
       userNotice       UserNotice }

  CPSuri ::= IA5String

  UserNotice ::= SEQUENCE {
       noticeRef        NoticeReference OPTIONAL,
       explicitText     DisplayText OPTIONAL }

  NoticeReference ::= SEQUENCE {
       organization     DisplayText,
       noticeNumbers    SEQUENCE OF INTEGER }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def PolicyQualifier.der : PolicyQualifier → Node
  | .cps u => seqDer [oidDer oidQtCps, Str.der ⟨.ia5, u⟩]
  | .userNotice r t => seqDer [oidDer oidQtUnotice, seqDer (optDer r NoticeReference.der ++ optDer t Str.der)]
  | .other o q => seqDer [oidDer o, q]

/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  certificatePolicies ::= SEQUENCE SIZE (1..MAX) OF PolicyInformation

  PolicyInformation ::= SEQUENCE {
       policyIdentifier   CertPolicyId,
       policyQualifiers   SEQUENCE SIZE (1..MAX) OF
                               PolicyQualifierInfo OPTIONAL }

  CertPolicyId ::= OBJECT IDENTIFIER

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def PolicyInformation.der (p : PolicyInformation) : Node :=
  seqDer ([oidDer p.policyIdentifier] ++ optDer p.policyQualifiers (fun qs => seqDer (qs.map PolicyQualifier.der)))

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
  id-ce-nameConstraints OBJECT IDENTIFIER ::=  { id-ce 30 }

  NameConstraints ::= SEQUENCE {
       permittedSubtrees       [0]     GeneralSubtrees OPTIONAL,
       excludedSubtrees        [1]     GeneralSubtrees OPTIONAL }

  GeneralSubtrees ::= SEQUENCE SIZE (1..MAX) OF GeneralSubtree
  GeneralSubtree ::= SEQUENCE {
       base                    GeneralName,
       minimum         [0]     BaseDistance DEFAULT 0,
       maximum         [1]     BaseDistance OPTIONAL }

  BaseDistance ::= INTEGER (0..MAX)

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
-- Also ITU-T X.690 clause 11.5 (not an RFC; its text is not quoted here).
/-- GeneralSubtree: minimum [0] BaseDistance DEFAULT 0, maximum [1] OPTIONAL. -/
def GeneralSubtree.der (s : GeneralSubtree) : Node :=
  seqDer ([s.base.der] ++ (if s.minimum = 0 then [] else [.prim (Tag.ctx 0) (intContent s.minimum)]) ++
    optDer s.maximum (fun m => .prim (Tag.ctx 1) (intContent m)))

/- RFC text (verbatim):
RFC 5280 4.2.1.13:
  id-ce-cRLDistributionPoints OBJECT IDENTIFIER ::=  { id-ce 31 }

  CRLDistributionPoints ::= SEQUENCE SIZE (1..MAX) OF DistributionPoint

  DistributionPoint ::= SEQUENCE {
       distributionPoint       [0]     DistributionPointName OPTIONAL,
       reasons                 [1]     ReasonFlags OPTIONAL,
       cRLIssuer               [2]     GeneralNames OPTIONAL }

  DistributionPointName ::= CHOICE {
       fullName                [0]     GeneralNames,
       nameRelativeToCRLIssuer [1]     RelativeDistinguishedName }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def DistributionPointName.der : DistributionPointName → Node
  | .fullName gs => .cons (Tag.ctx 0) (generalNamesChildren gs)
  | .nameRelativeToCRLIssuer r => .cons (Tag.ctx 1) (r.map ATV.der)

/- RFC text (verbatim):
RFC 5280 4.2.1.13:
  id-ce-cRLDistributionPoints OBJECT IDENTIFIER ::=  { id-ce 31 }

  CRLDistributionPoints ::= SEQUENCE SIZE (1..MAX) OF DistributionPoint

  DistributionPoint ::= SEQUENCE {
       distributionPoint       [0]     DistributionPointName OPTIONAL,
       reasons                 [1]     ReasonFlags OPTIONAL,
       cRLIssuer               [2]     GeneralNames OPTIONAL }

  DistributionPointName ::= CHOICE {
       fullName                [0]     GeneralNames,
       nameRelativeToCRLIssuer [1]     RelativeDistinguishedName }

RFC 5280 4.2.1.13:
  ReasonFlags ::= BIT STRING {
       unused                  (0),
       keyCompromise           (1),
       cACompromise            (2),
       affiliationChanged      (3),
       superseded              (4),
       cessationOfOperation    (5),
       certificateHold         (6),
       privilegeWithdrawn      (7),
       aACompromise            (8) }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
-- Also ITU-T X.690 clause 11.2.2 (not an RFC; its text is not quoted here).
/-- distributionPoint [0] is explicit (DistributionPointName is a CHOICE). -/
def DistributionPoint.der (d : DistributionPoint) : Node :=
  seqDer (optDer d.distributionPoint (fun n => .cons (Tag.ctx 0) [n.der]) ++
    optDer d.reasons (fun r => .prim (Tag.ctx 1) (bitContent r)) ++
    optDer d.cRLIssuer (fun g => .cons (Tag.ctx 2) (generalNamesChildren g)))

/- RFC text (verbatim):
RFC 5280 4.2.2.1:
  id-pe-authorityInfoAccess OBJECT IDENTIFIER ::= { id-pe 1 }

  AuthorityInfoAccessSyntax  ::=
          SEQUENCE SIZE (1..MAX) OF AccessDescription

  AccessDescription  ::=  SEQUENCE {
          accessMethod          OBJECT IDENTIFIER,
          accessLocation        GeneralName  }

  id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }

  id-ad-caIssuers OBJECT IDENTIFIER ::= { id-ad 2 }

  id-ad-ocsp OBJECT IDENTIFIER ::= { id-ad 1 }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def AccessDescription.der (a : AccessDescription) : Node := seqDer [oidDer a.accessMethod, a.accessLocation.der]

/- RFC text (verbatim):
RFC 5280 4.2:
  Each extension includes an OID and an ASN.1 structure.  When an
  extension appears in a certificate, the OID appears as the field
  extnID and the corresponding ASN.1 DER encoded structure is the value
  of the octet string extnValue.  A certificate MUST NOT include more
  than one instance of a particular extension.  For example, a
  certificate may contain only one authority key identifier extension
  (Section 4.2.1.1).  An extension includes the boolean critical, with
  a default value of FALSE.  The text for each extension specifies the
  acceptable values for the critical field for CAs conforming to this
  profile.

RFC 5280 4.2.1.1:
  id-ce-authorityKeyIdentifier OBJECT IDENTIFIER ::=  { id-ce 35 }

  AuthorityKeyIdentifier ::= SEQUENCE {
     keyIdentifier             [0] KeyIdentifier           OPTIONAL,
     authorityCertIssuer       [1] GeneralNames            OPTIONAL,
     authorityCertSerialNumber [2] CertificateSerialNumber OPTIONAL  }

  KeyIdentifier ::= OCTET STRING

RFC 5280 4.2.1.3:
  id-ce-keyUsage OBJECT IDENTIFIER ::=  { id-ce 15 }

  KeyUsage ::= BIT STRING {
       digitalSignature        (0),
       nonRepudiation          (1), -- recent editions of X.509 have
                            -- renamed this bit to contentCommitment
       keyEncipherment         (2),
       dataEncipherment        (3),
       keyAgreement            (4),
       keyCertSign             (5),
       cRLSign                 (6),
       encipherOnly            (7),
       decipherOnly            (8) }

RFC 5280 4.2.1.4:
  certificatePolicies ::= SEQUENCE SIZE (1..MAX) OF PolicyInformation

  PolicyInformation ::= SEQUENCE {
       policyIdentifier   CertPolicyId,
       policyQualifiers   SEQUENCE SIZE (1..MAX) OF
                               PolicyQualifierInfo OPTIONAL }

  CertPolicyId ::= OBJECT IDENTIFIER

RFC 5280 4.2.1.5:
  id-ce-policyMappings OBJECT IDENTIFIER ::=  { id-ce 33 }

  PolicyMappings ::= SEQUENCE SIZE (1..MAX) OF SEQUENCE {
       issuerDomainPolicy      CertPolicyId,
       subjectDomainPolicy     CertPolicyId }

RFC 5280 4.2.1.8:
  id-ce-subjectDirectoryAttributes OBJECT IDENTIFIER ::=  { id-ce 9 }

  SubjectDirectoryAttributes ::= SEQUENCE SIZE (1..MAX) OF Attribute

RFC 5280 4.2.1.9:
  id-ce-basicConstraints OBJECT IDENTIFIER ::=  { id-ce 19 }

  BasicConstraints ::= SEQUENCE {
       cA                      BOOLEAN DEFAULT FALSE,
       pathLenConstraint       INTEGER (0..MAX) OPTIONAL }

RFC 5280 4.2.1.10:
  id-ce-nameConstraints OBJECT IDENTIFIER ::=  { id-ce 30 }

  NameConstraints ::= SEQUENCE {
       permittedSubtrees       [0]     GeneralSubtrees OPTIONAL,
       excludedSubtrees        [1]     GeneralSubtrees OPTIONAL }

  GeneralSubtrees ::= SEQUENCE SIZE (1..MAX) OF GeneralSubtree
  GeneralSubtree ::= SEQUENCE {
       base                    GeneralName,
       minimum         [0]     BaseDistance DEFAULT 0,
       maximum         [1]     BaseDistance OPTIONAL }

  BaseDistance ::= INTEGER (0..MAX)

RFC 5280 4.2.1.11:
  id-ce-policyConstraints OBJECT IDENTIFIER ::=  { id-ce 36 }

  PolicyConstraints ::= SEQUENCE {
       requireExplicitPolicy           [0] SkipCerts OPTIONAL,
       inhibitPolicyMapping            [1] SkipCerts OPTIONAL }

  SkipCerts ::= INTEGER (0..MAX)

RFC 5280 4.2.1.12:
  id-ce-extKeyUsage OBJECT IDENTIFIER ::= { id-ce 37 }

  ExtKeyUsageSyntax ::= SEQUENCE SIZE (1..MAX) OF KeyPurposeId

  KeyPurposeId ::= OBJECT IDENTIFIER

RFC 5280 4.2.1.13:
  id-ce-cRLDistributionPoints OBJECT IDENTIFIER ::=  { id-ce 31 }

  CRLDistributionPoints ::= SEQUENCE SIZE (1..MAX) OF DistributionPoint

  DistributionPoint ::= SEQUENCE {
       distributionPoint       [0]     DistributionPointName OPTIONAL,
       reasons                 [1]     ReasonFlags OPTIONAL,
       cRLIssuer               [2]     GeneralNames OPTIONAL }

  DistributionPointName ::= CHOICE {
       fullName                [0]     GeneralNames,
       nameRelativeToCRLIssuer [1]     RelativeDistinguishedName }

RFC 5280 4.2.1.14:
  id-ce-inhibitAnyPolicy OBJECT IDENTIFIER ::=  { id-ce 54 }

  InhibitAnyPolicy ::= SkipCerts

  SkipCerts ::= INTEGER (0..MAX)

RFC 5280 4.2.2.1:
  id-pe-authorityInfoAccess OBJECT IDENTIFIER ::= { id-pe 1 }

  AuthorityInfoAccessSyntax  ::=
          SEQUENCE SIZE (1..MAX) OF AccessDescription

  AccessDescription  ::=  SEQUENCE {
          accessMethod          OBJECT IDENTIFIER,
          accessLocation        GeneralName  }

  id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }

  id-ad-caIssuers OBJECT IDENTIFIER ::= { id-ad 2 }

  id-ad-ocsp OBJECT IDENTIFIER ::= { id-ad 1 }
-/
-- Also ITU-T X.690 clause 11.5 (not an RFC; its text is not quoted here).
def ExtValue.der : ExtValue → Node
  | .authorityKeyIdentifier k i s =>
    seqDer (optDer k (fun k => .prim (Tag.ctx 0) k) ++ optDer i (fun g => .cons (Tag.ctx 1) (generalNamesChildren g)) ++
      optDer s (fun s => .prim (Tag.ctx 2) (intContent s)))
  | .subjectKeyIdentifier k => octetsDer k
  | .keyUsage bs => bitsDer bs
  | .certificatePolicies ps => seqDer (ps.map PolicyInformation.der)
  | .policyMappings ms => seqDer (ms.map (fun m => seqDer [oidDer m.1, oidDer m.2]))
  | .subjectAltName gs => seqDer (generalNamesChildren gs)
  | .issuerAltName gs => seqDer (generalNamesChildren gs)
  | .subjectDirectoryAttributes as => seqDer (as.map (fun a => seqDer [oidDer a.type, setDer a.values]))
  | .basicConstraints ca pl => seqDer ((if ca then [boolDer true] else []) ++ optDer pl (fun n => intDer n))
  | .nameConstraints p e =>
    seqDer (optDer p (fun ts => .cons (Tag.ctx 0) (ts.map GeneralSubtree.der)) ++
      optDer e (fun ts => .cons (Tag.ctx 1) (ts.map GeneralSubtree.der)))
  | .policyConstraints r i =>
    seqDer (optDer r (fun n => .prim (Tag.ctx 0) (intContent n)) ++ optDer i (fun n => .prim (Tag.ctx 1) (intContent n)))
  | .extKeyUsage ps => seqDer (ps.map oidDer)
  | .cRLDistributionPoints ds => seqDer (ds.map DistributionPoint.der)
  | .inhibitAnyPolicy n => intDer n
  | .freshestCRL ds => seqDer (ds.map DistributionPoint.der)
  | .authorityInfoAccess as => seqDer (as.map AccessDescription.der)
  | .subjectInfoAccess as => seqDer (as.map AccessDescription.der)

/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  PolicyQualifierInfo ::= SEQUENCE {
       policyQualifierId  PolicyQualifierId,
       qualifier          ANY DEFINED BY policyQualifierId }

  -- policyQualifierIds for Internet policy qualifiers

  id-qt          OBJECT IDENTIFIER ::=  { id-pkix 2 }
  id-qt-cps      OBJECT IDENTIFIER ::=  { id-qt 1 }
  id-qt-unotice  OBJECT IDENTIFIER ::=  { id-qt 2 }

  PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )

RFC 5280 4.2.1.4:
  Qualifier ::= CHOICE {
       cPSuri           CPSuri,
       userNotice       UserNotice }

  CPSuri ::= IA5String

  UserNotice ::= SEQUENCE {
       noticeRef        NoticeReference OPTIONAL,
       explicitText     DisplayText OPTIONAL }

  NoticeReference ::= SEQUENCE {
       organization     DisplayText,
       noticeNumbers    SEQUENCE OF INTEGER }

RFC 5280 4.2.1.4:
  DisplayText ::= CHOICE {
       ia5String        IA5String      (SIZE (1..200)),
       visibleString    VisibleString  (SIZE (1..200)),
       bmpString        BMPString      (SIZE (1..200)),
       utf8String       UTF8String     (SIZE (1..200)) }

RFC 5280 4.2.1.4:
  Note: While the explicitText has a maximum size of 200 characters,
  some non-conforming CAs exceed this limit.  Therefore, certificate
  users SHOULD gracefully handle explicitText with more than 200
  characters.

RFC 5280 Appendix A.2:
  PolicyQualifierInfo ::= SEQUENCE {
       policyQualifierId  PolicyQualifierId,
       qualifier          ANY DEFINED BY policyQualifierId }

  -- Implementations that recognize additional policy qualifiers MUST
  -- augment the following definition for PolicyQualifierId

  PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )
-/
def PolicyQualifier.Syntax : PolicyQualifier → Prop
  | .cps _ => True
  | .userNotice r t =>
    (∀ n, r = some n → isDisplayText n.organization.kind ∧ n.organization.SizeIn 1 (some 200)) ∧
    (∀ s, t = some s → isDisplayText s.kind ∧ s.SizeIn 1 none)
  | .other o _ => o.valid ∧ o ≠ oidQtCps ∧ o ≠ oidQtUnotice

/- RFC text (verbatim):
RFC 5280 4.2.1.13:
  id-ce-cRLDistributionPoints OBJECT IDENTIFIER ::=  { id-ce 31 }

  CRLDistributionPoints ::= SEQUENCE SIZE (1..MAX) OF DistributionPoint

  DistributionPoint ::= SEQUENCE {
       distributionPoint       [0]     DistributionPointName OPTIONAL,
       reasons                 [1]     ReasonFlags OPTIONAL,
       cRLIssuer               [2]     GeneralNames OPTIONAL }

  DistributionPointName ::= CHOICE {
       fullName                [0]     GeneralNames,
       nameRelativeToCRLIssuer [1]     RelativeDistinguishedName }

RFC 5280 4.2.1.13:
  ReasonFlags ::= BIT STRING {
       unused                  (0),
       keyCompromise           (1),
       cACompromise            (2),
       affiliationChanged      (3),
       superseded              (4),
       cessationOfOperation    (5),
       certificateHold         (6),
       privilegeWithdrawn      (7),
       aACompromise            (8) }

RFC 5280 4.2.1.6:
  GeneralNames ::= SEQUENCE SIZE (1..MAX) OF GeneralName

RFC 5280 4.1.2.4:
  RelativeDistinguishedName ::=
    SET SIZE (1..MAX) OF AttributeTypeAndValue
-/
-- Also ITU-T X.690 clause 11.2.2 and clause 11.6 (not an RFC; its text is not quoted here).
def DistributionPoint.Syntax (d : DistributionPoint) : Prop :=
  (∀ n, d.distributionPoint = some n →
    match n with
    | .fullName gs => GeneralNamesSyntax gs
    | .nameRelativeToCRLIssuer r => RDN.Syntax r) ∧
  (∀ r, d.reasons = some r → Asn1Spec.BitStringContent true (bitContent r) r) ∧
  (∀ gs, d.cRLIssuer = some gs → GeneralNamesSyntax gs)

/- RFC text (verbatim):
RFC 5280 4.2.2.1:
  id-pe-authorityInfoAccess OBJECT IDENTIFIER ::= { id-pe 1 }

  AuthorityInfoAccessSyntax  ::=
          SEQUENCE SIZE (1..MAX) OF AccessDescription

  AccessDescription  ::=  SEQUENCE {
          accessMethod          OBJECT IDENTIFIER,
          accessLocation        GeneralName  }

  id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }

  id-ad-caIssuers OBJECT IDENTIFIER ::= { id-ad 2 }

  id-ad-ocsp OBJECT IDENTIFIER ::= { id-ad 1 }
-/
def AccessDescription.Syntax (a : AccessDescription) : Prop := a.accessMethod.valid ∧ a.accessLocation.Syntax

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
  id-ce-nameConstraints OBJECT IDENTIFIER ::=  { id-ce 30 }

  NameConstraints ::= SEQUENCE {
       permittedSubtrees       [0]     GeneralSubtrees OPTIONAL,
       excludedSubtrees        [1]     GeneralSubtrees OPTIONAL }

  GeneralSubtrees ::= SEQUENCE SIZE (1..MAX) OF GeneralSubtree
  GeneralSubtree ::= SEQUENCE {
       base                    GeneralName,
       minimum         [0]     BaseDistance DEFAULT 0,
       maximum         [1]     BaseDistance OPTIONAL }

  BaseDistance ::= INTEGER (0..MAX)
-/
def GeneralSubtreesSyntax (ts : List GeneralSubtree) : Prop := ts ≠ [] ∧ ∀ t ∈ ts, t.base.Syntax

/- RFC text (verbatim):
RFC 5280 4.2.1.1:
  id-ce-authorityKeyIdentifier OBJECT IDENTIFIER ::=  { id-ce 35 }

  AuthorityKeyIdentifier ::= SEQUENCE {
     keyIdentifier             [0] KeyIdentifier           OPTIONAL,
     authorityCertIssuer       [1] GeneralNames            OPTIONAL,
     authorityCertSerialNumber [2] CertificateSerialNumber OPTIONAL  }

  KeyIdentifier ::= OCTET STRING

RFC 5280 4.2.1.3:
  id-ce-keyUsage OBJECT IDENTIFIER ::=  { id-ce 15 }

  KeyUsage ::= BIT STRING {
       digitalSignature        (0),
       nonRepudiation          (1), -- recent editions of X.509 have
                            -- renamed this bit to contentCommitment
       keyEncipherment         (2),
       dataEncipherment        (3),
       keyAgreement            (4),
       keyCertSign             (5),
       cRLSign                 (6),
       encipherOnly            (7),
       decipherOnly            (8) }

RFC 5280 4.2.1.4:
  certificatePolicies ::= SEQUENCE SIZE (1..MAX) OF PolicyInformation

  PolicyInformation ::= SEQUENCE {
       policyIdentifier   CertPolicyId,
       policyQualifiers   SEQUENCE SIZE (1..MAX) OF
                               PolicyQualifierInfo OPTIONAL }

  CertPolicyId ::= OBJECT IDENTIFIER

RFC 5280 4.2.1.4:
  Note: While the explicitText has a maximum size of 200 characters,
  some non-conforming CAs exceed this limit.  Therefore, certificate
  users SHOULD gracefully handle explicitText with more than 200
  characters.

RFC 5280 4.2.1.5:
  id-ce-policyMappings OBJECT IDENTIFIER ::=  { id-ce 33 }

  PolicyMappings ::= SEQUENCE SIZE (1..MAX) OF SEQUENCE {
       issuerDomainPolicy      CertPolicyId,
       subjectDomainPolicy     CertPolicyId }

RFC 5280 4.2.1.8:
  id-ce-subjectDirectoryAttributes OBJECT IDENTIFIER ::=  { id-ce 9 }

  SubjectDirectoryAttributes ::= SEQUENCE SIZE (1..MAX) OF Attribute

RFC 5280 Appendix A.1:
  Attribute               ::= SEQUENCE {
        type             AttributeType,
        values    SET OF AttributeValue }
              -- at least one value is required

  AttributeType           ::= OBJECT IDENTIFIER

  AttributeValue          ::= ANY -- DEFINED BY AttributeType

RFC 5280 4.2.1.10:
  id-ce-nameConstraints OBJECT IDENTIFIER ::=  { id-ce 30 }

  NameConstraints ::= SEQUENCE {
       permittedSubtrees       [0]     GeneralSubtrees OPTIONAL,
       excludedSubtrees        [1]     GeneralSubtrees OPTIONAL }

  GeneralSubtrees ::= SEQUENCE SIZE (1..MAX) OF GeneralSubtree
  GeneralSubtree ::= SEQUENCE {
       base                    GeneralName,
       minimum         [0]     BaseDistance DEFAULT 0,
       maximum         [1]     BaseDistance OPTIONAL }

  BaseDistance ::= INTEGER (0..MAX)

RFC 5280 4.2.1.12:
  id-ce-extKeyUsage OBJECT IDENTIFIER ::= { id-ce 37 }

  ExtKeyUsageSyntax ::= SEQUENCE SIZE (1..MAX) OF KeyPurposeId

  KeyPurposeId ::= OBJECT IDENTIFIER

RFC 5280 4.2.1.13:
  id-ce-cRLDistributionPoints OBJECT IDENTIFIER ::=  { id-ce 31 }

  CRLDistributionPoints ::= SEQUENCE SIZE (1..MAX) OF DistributionPoint

  DistributionPoint ::= SEQUENCE {
       distributionPoint       [0]     DistributionPointName OPTIONAL,
       reasons                 [1]     ReasonFlags OPTIONAL,
       cRLIssuer               [2]     GeneralNames OPTIONAL }

  DistributionPointName ::= CHOICE {
       fullName                [0]     GeneralNames,
       nameRelativeToCRLIssuer [1]     RelativeDistinguishedName }

RFC 5280 4.2.2.1:
  id-pe-authorityInfoAccess OBJECT IDENTIFIER ::= { id-pe 1 }

  AuthorityInfoAccessSyntax  ::=
          SEQUENCE SIZE (1..MAX) OF AccessDescription

  AccessDescription  ::=  SEQUENCE {
          accessMethod          OBJECT IDENTIFIER,
          accessLocation        GeneralName  }

  id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }

  id-ad-caIssuers OBJECT IDENTIFIER ::= { id-ad 2 }

  id-ad-ocsp OBJECT IDENTIFIER ::= { id-ad 1 }

RFC 5280 4.2.2.2:
  id-pe-subjectInfoAccess OBJECT IDENTIFIER ::= { id-pe 11 }

  SubjectInfoAccessSyntax  ::=
          SEQUENCE SIZE (1..MAX) OF AccessDescription

  AccessDescription  ::=  SEQUENCE {
          accessMethod          OBJECT IDENTIFIER,
          accessLocation        GeneralName  }
-/
-- Also ITU-T X.690 clause 11.2.2 and clause 11.6 (not an RFC; its text is not quoted here).
/-- Value constraints of each extension type: SIZE (1..MAX), valid OIDs,
named-bit trailing zeros, the SET OF order of attribute values, the
DirectoryString lower bound, and DisplayText SIZE (1..200) (Appendix A.2).
Only explicitText has its upper bound relaxed: "certificate users SHOULD
gracefully handle explicitText with more than 200 characters" (4.2.1.4), so
its 200-character bound is a profile rule (`CertRule.displayTextTooLong`).
NoticeReference.organization is also DisplayText and nothing relaxes its
bound, so an organization over 200 characters is not of the type. -/
def ExtValue.Syntax : ExtValue → Prop
  | .authorityKeyIdentifier _ i _ => ∀ gs, i = some gs → GeneralNamesSyntax gs
  | .subjectKeyIdentifier _ => True
  | .keyUsage bs => Asn1Spec.BitStringContent true (bitContent bs) bs
  | .certificatePolicies ps =>
    ps ≠ [] ∧ ∀ p ∈ ps, p.policyIdentifier.valid ∧
      ∀ qs, p.policyQualifiers = some qs → qs ≠ [] ∧ ∀ q ∈ qs, q.Syntax
  | .policyMappings ms => ms ≠ [] ∧ ∀ m ∈ ms, m.1.valid ∧ m.2.valid
  | .subjectAltName gs => GeneralNamesSyntax gs
  | .issuerAltName gs => GeneralNamesSyntax gs
  | .subjectDirectoryAttributes as =>
    as ≠ [] ∧ ∀ a ∈ as, a.type.valid ∧ a.values ≠ [] ∧ SetOfOrder .der a.values
  | .basicConstraints _ _ => True
  | .nameConstraints p e =>
    (∀ ts, p = some ts → GeneralSubtreesSyntax ts) ∧ (∀ ts, e = some ts → GeneralSubtreesSyntax ts)
  | .policyConstraints _ _ => True
  | .extKeyUsage ps => ps ≠ [] ∧ ∀ p ∈ ps, p.valid
  | .cRLDistributionPoints ds => ds ≠ [] ∧ ∀ d ∈ ds, d.Syntax
  | .inhibitAnyPolicy _ => True
  | .freshestCRL ds => ds ≠ [] ∧ ∀ d ∈ ds, d.Syntax
  | .authorityInfoAccess as => as ≠ [] ∧ ∀ a ∈ as, a.Syntax
  | .subjectInfoAccess as => as ≠ [] ∧ ∀ a ∈ as, a.Syntax

/- RFC text (verbatim):
RFC 5280 4.2:
  Each extension includes an OID and an ASN.1 structure.  When an
  extension appears in a certificate, the OID appears as the field
  extnID and the corresponding ASN.1 DER encoded structure is the value
  of the octet string extnValue.  A certificate MUST NOT include more
  than one instance of a particular extension.  For example, a
  certificate may contain only one authority key identifier extension
  (Section 4.2.1.1).  An extension includes the boolean critical, with
  a default value of FALSE.  The text for each extension specifies the
  acceptable values for the critical field for CAs conforming to this
  profile.

RFC 5280 4.1:
  Extension  ::=  SEQUENCE  {
       extnID      OBJECT IDENTIFIER,
       critical    BOOLEAN DEFAULT FALSE,
       extnValue   OCTET STRING
                   -- contains the DER encoding of an ASN.1 value
                   -- corresponding to the extension type identified
                   -- by extnID
       }
-/
-- Also ITU-T X.690 clause 10 and clause 11 (not an RFC; its text is not quoted here).
/-- `bytes` is the extnValue of extension `oid` carrying `v`. -/
def ExtDecodes (oid : Oid) (bytes : Bytes) (v : ExtValue) : Prop :=
  v.oid = oid ∧ v.Syntax ∧ v.der.IsDer held ∧ v.der.encode = bytes

/-! ### The decoded certificate -/

/- RFC text (verbatim):
RFC 5280 4.2:
  The extensions defined for X.509 v3 certificates provide methods for
  associating additional attributes with users or public keys and for
  managing relationships between CAs.  The X.509 v3 certificate format
  also allows communities to define private extensions to carry
  information unique to those communities.  Each extension in a
  certificate is designated as either critical or non-critical.  A
  certificate-using system MUST reject the certificate if it encounters
  a critical extension it does not recognize or a critical extension
  that contains information that it cannot process.  A non-critical
  extension MAY be ignored if it is not recognized, but MUST be
  processed if it is recognized.  The following sections present
  recommended extensions used within Internet certificates and standard
  locations for information.  Communities may elect to use additional
  extensions; however, caution ought to be exercised in adopting any
  critical extensions in certificates that might prevent use in a
  general context.
-/
/-- The meaning of an extension's value: decoded when recognized, otherwise
opaque (only its octets, in `Extension.extnValue`). -/
inductive ExtnContent where
  /- RFC text (verbatim):
  RFC 5280 4.2:
    The extensions defined for X.509 v3 certificates provide methods for
    associating additional attributes with users or public keys and for
    managing relationships between CAs.  The X.509 v3 certificate format
    also allows communities to define private extensions to carry
    information unique to those communities.  Each extension in a
    certificate is designated as either critical or non-critical.  A
    certificate-using system MUST reject the certificate if it encounters
    a critical extension it does not recognize or a critical extension
    that contains information that it cannot process.  A non-critical
    extension MAY be ignored if it is not recognized, but MUST be
    processed if it is recognized.  The following sections present
    recommended extensions used within Internet certificates and standard
    locations for information.  Communities may elect to use additional
    extensions; however, caution ought to be exercised in adopting any
    critical extensions in certificates that might prevent use in a
    general context.

  RFC 5280 4.2:
    Each extension includes an OID and an ASN.1 structure.  When an
    extension appears in a certificate, the OID appears as the field
    extnID and the corresponding ASN.1 DER encoded structure is the value
    of the octet string extnValue.  A certificate MUST NOT include more
    than one instance of a particular extension.  For example, a
    certificate may contain only one authority key identifier extension
    (Section 4.2.1.1).  An extension includes the boolean critical, with
    a default value of FALSE.  The text for each extension specifies the
    acceptable values for the critical field for CAs conforming to this
    profile.
  -/
  | known (v : ExtValue)
  /- RFC text (verbatim):
  RFC 5280 4.2:
    The extensions defined for X.509 v3 certificates provide methods for
    associating additional attributes with users or public keys and for
    managing relationships between CAs.  The X.509 v3 certificate format
    also allows communities to define private extensions to carry
    information unique to those communities.  Each extension in a
    certificate is designated as either critical or non-critical.  A
    certificate-using system MUST reject the certificate if it encounters
    a critical extension it does not recognize or a critical extension
    that contains information that it cannot process.  A non-critical
    extension MAY be ignored if it is not recognized, but MUST be
    processed if it is recognized.  The following sections present
    recommended extensions used within Internet certificates and standard
    locations for information.  Communities may elect to use additional
    extensions; however, caution ought to be exercised in adopting any
    critical extensions in certificates that might prevent use in a
    general context.
  -/
  | opaque
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.2:
  The extensions defined for X.509 v3 certificates provide methods for
  associating additional attributes with users or public keys and for
  managing relationships between CAs.  The X.509 v3 certificate format
  also allows communities to define private extensions to carry
  information unique to those communities.  Each extension in a
  certificate is designated as either critical or non-critical.  A
  certificate-using system MUST reject the certificate if it encounters
  a critical extension it does not recognize or a critical extension
  that contains information that it cannot process.  A non-critical
  extension MAY be ignored if it is not recognized, but MUST be
  processed if it is recognized.  The following sections present
  recommended extensions used within Internet certificates and standard
  locations for information.  Communities may elect to use additional
  extensions; however, caution ought to be exercised in adopting any
  critical extensions in certificates that might prevent use in a
  general context.

RFC 5280 4.2:
  Each extension includes an OID and an ASN.1 structure.  When an
  extension appears in a certificate, the OID appears as the field
  extnID and the corresponding ASN.1 DER encoded structure is the value
  of the octet string extnValue.  A certificate MUST NOT include more
  than one instance of a particular extension.  For example, a
  certificate may contain only one authority key identifier extension
  (Section 4.2.1.1).  An extension includes the boolean critical, with
  a default value of FALSE.  The text for each extension specifies the
  acceptable values for the critical field for CAs conforming to this
  profile.
-/
/-- A decoded certificate: every field, plus one content per extension, in
order. -/
structure Parsed where
  /- RFC text (verbatim):
  RFC 5280 4.1:
    Certificate  ::=  SEQUENCE  {
         tbsCertificate       TBSCertificate,
         signatureAlgorithm   AlgorithmIdentifier,
         signatureValue       BIT STRING  }
  -/
  cert : Certificate
  /- RFC text (verbatim):
  RFC 5280 4.2:
    The extensions defined for X.509 v3 certificates provide methods for
    associating additional attributes with users or public keys and for
    managing relationships between CAs.  The X.509 v3 certificate format
    also allows communities to define private extensions to carry
    information unique to those communities.  Each extension in a
    certificate is designated as either critical or non-critical.  A
    certificate-using system MUST reject the certificate if it encounters
    a critical extension it does not recognize or a critical extension
    that contains information that it cannot process.  A non-critical
    extension MAY be ignored if it is not recognized, but MUST be
    processed if it is recognized.  The following sections present
    recommended extensions used within Internet certificates and standard
    locations for information.  Communities may elect to use additional
    extensions; however, caution ought to be exercised in adopting any
    critical extensions in certificates that might prevent use in a
    general context.

  RFC 5280 4.2:
    Each extension includes an OID and an ASN.1 structure.  When an
    extension appears in a certificate, the OID appears as the field
    extnID and the corresponding ASN.1 DER encoded structure is the value
    of the octet string extnValue.  A certificate MUST NOT include more
    than one instance of a particular extension.  For example, a
    certificate may contain only one authority key identifier extension
    (Section 4.2.1.1).  An extension includes the boolean critical, with
    a default value of FALSE.  The text for each extension specifies the
    acceptable values for the critical field for CAs conforming to this
    profile.
  -/
  contents : List ExtnContent
  deriving Repr

/- No RFC rule: accessor for the tbsCertificate -/
def Parsed.tbs (p : Parsed) : TBSCertificate := p.cert.tbsCertificate

/- No RFC rule: accessor for the extensions, empty when the field is absent -/
def Parsed.extensions (p : Parsed) : List Extension := p.tbs.extensions.getD []

/- No RFC rule: pairs each extension with its decoded content -/
def Parsed.pairs (p : Parsed) : List (Extension × ExtnContent) := p.extensions.zip p.contents

/- RFC text (verbatim):
RFC 5280 4.2:
  The extensions defined for X.509 v3 certificates provide methods for
  associating additional attributes with users or public keys and for
  managing relationships between CAs.  The X.509 v3 certificate format
  also allows communities to define private extensions to carry
  information unique to those communities.  Each extension in a
  certificate is designated as either critical or non-critical.  A
  certificate-using system MUST reject the certificate if it encounters
  a critical extension it does not recognize or a critical extension
  that contains information that it cannot process.  A non-critical
  extension MAY be ignored if it is not recognized, but MUST be
  processed if it is recognized.  The following sections present
  recommended extensions used within Internet certificates and standard
  locations for information.  Communities may elect to use additional
  extensions; however, caution ought to be exercised in adopting any
  critical extensions in certificates that might prevent use in a
  general context.

RFC 5280 4.2:
  Each extension includes an OID and an ASN.1 structure.  When an
  extension appears in a certificate, the OID appears as the field
  extnID and the corresponding ASN.1 DER encoded structure is the value
  of the octet string extnValue.  A certificate MUST NOT include more
  than one instance of a particular extension.  For example, a
  certificate may contain only one authority key identifier extension
  (Section 4.2.1.1).  An extension includes the boolean critical, with
  a default value of FALSE.  The text for each extension specifies the
  acceptable values for the critical field for CAs conforming to this
  profile.
-/
/-- Contents line up with the extensions: recognized ones decode, the rest
are opaque. -/
def ContentsMatch (R : Recognition) : List Extension → List ExtnContent → Prop
  | [], [] => True
  | e :: es, k :: ks =>
    (if e.extnID ∈ R.oids then ∃ v, k = .known v ∧ ExtDecodes e.extnID e.extnValue v else k = .opaque) ∧
    ContentsMatch R es ks
  | _, _ => False

/- RFC text (verbatim):
RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.

RFC 5280 4.2:
  The extensions defined for X.509 v3 certificates provide methods for
  associating additional attributes with users or public keys and for
  managing relationships between CAs.  The X.509 v3 certificate format
  also allows communities to define private extensions to carry
  information unique to those communities.  Each extension in a
  certificate is designated as either critical or non-critical.  A
  certificate-using system MUST reject the certificate if it encounters
  a critical extension it does not recognize or a critical extension
  that contains information that it cannot process.  A non-critical
  extension MAY be ignored if it is not recognized, but MUST be
  processed if it is recognized.  The following sections present
  recommended extensions used within Internet certificates and standard
  locations for information.  Communities may elect to use additional
  extensions; however, caution ought to be exercised in adopting any
  critical extensions in certificates that might prevent use in a
  general context.

RFC 5280 4.2:
  Each extension includes an OID and an ASN.1 structure.  When an
  extension appears in a certificate, the OID appears as the field
  extnID and the corresponding ASN.1 DER encoded structure is the value
  of the octet string extnValue.  A certificate MUST NOT include more
  than one instance of a particular extension.  For example, a
  certificate may contain only one authority key identifier extension
  (Section 4.2.1.1).  An extension includes the boolean critical, with
  a default value of FALSE.  The text for each extension specifies the
  acceptable values for the critical field for CAs conforming to this
  profile.
-/
/-- A decoded certificate that a DER certificate denotes under `R`. -/
def Parsed.Valid (R : Recognition) (p : Parsed) : Prop :=
  p.cert.Syntax ∧ ContentsMatch R p.extensions p.contents

/- RFC text (verbatim):
RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.

RFC 5280 4.1.1.3:
  The signatureValue field contains a digital signature computed upon
  the ASN.1 DER encoded tbsCertificate.  The ASN.1 DER encoded
  tbsCertificate is used as the input to the signature function.  This
  signature value is encoded as a BIT STRING and included in the
  signature field.  The details of this process are specified for each
  of the algorithms listed in [RFC3279], [RFC4055], and [RFC4491].
-/
def Parsed.encode (p : Parsed) : Bytes := p.cert.der.encode

/-! ### Lookups used by the rules -/

/- No RFC rule: lookup of a decoded extension value and its criticality -/
/-- The certificate carries extension value `v` with criticality `crit`. -/
def Parsed.Has (p : Parsed) (crit : Bool) (v : ExtValue) : Prop :=
  ∃ e, (e, ExtnContent.known v) ∈ p.pairs ∧ e.critical = crit

/- No RFC rule: lookup of a decoded extension value, any criticality -/
def Parsed.HasV (p : Parsed) (v : ExtValue) : Prop := ∃ crit, p.Has crit v

/- No RFC rule: lookup of an extension by OID -/
def Parsed.HasOid (p : Parsed) (o : Oid) : Prop := ∃ e ∈ p.extensions, e.extnID = o

/- No RFC rule: lookup of a critical extension by OID -/
/-- Some extension with this OID is marked critical. -/
def Parsed.CriticalOid (p : Parsed) (o : Oid) : Prop := ∃ e ∈ p.extensions, e.extnID = o ∧ e.critical = true

/- RFC text (verbatim):
RFC 5280 4.2.1.2:
  To facilitate certification path construction, this extension MUST
  appear in all conforming CA certificates, that is, all certificates
  including the basic constraints extension (Section 4.2.1.9) where the
  value of cA is TRUE.  In conforming CA certificates, the value of the
  subject key identifier MUST be the value placed in the key identifier
  field of the authority key identifier extension (Section 4.2.1.1) of
  certificates issued by the subject of this certificate.  Applications
  are not required to verify that key identifiers match when performing
  certification path validation.

RFC 5280 4.2.1.9:
  The cA boolean indicates whether the certified public key may be used
  to verify certificate signatures.  If the cA boolean is not asserted,
  then the keyCertSign bit in the key usage extension MUST NOT be
  asserted.  If the basic constraints extension is not present in a
  version 3 certificate, or the extension is present but the cA boolean
  is not asserted, then the certified public key MUST NOT be used to
  verify certificate signatures.
-/
def Parsed.isCA (p : Parsed) : Prop := ∃ pl, p.HasV (.basicConstraints true pl)

/- No RFC rule: lookup of the key usage extension -/
def Parsed.keyUsagePresent (p : Parsed) : Prop := ∃ bs, p.HasV (.keyUsage bs)

/- No RFC rule: lookup of one key usage bit -/
/-- Key usage bit `i` is asserted. -/
def Parsed.keyUsageBit (p : Parsed) (i : Nat) : Prop := ∃ bs, p.HasV (.keyUsage bs) ∧ bs.getD i false = true

/- RFC text (verbatim):
RFC 5280 4.2.1.3:
  id-ce-keyUsage OBJECT IDENTIFIER ::=  { id-ce 15 }

  KeyUsage ::= BIT STRING {
       digitalSignature        (0),
       nonRepudiation          (1), -- recent editions of X.509 have
                            -- renamed this bit to contentCommitment
       keyEncipherment         (2),
       dataEncipherment        (3),
       keyAgreement            (4),
       keyCertSign             (5),
       cRLSign                 (6),
       encipherOnly            (7),
       decipherOnly            (8) }

RFC 5280 4.2.1.3:
  The keyCertSign bit is asserted when the subject public key is
  used for verifying signatures on public key certificates.  If the
  keyCertSign bit is asserted, then the cA bit in the basic
  constraints extension (Section 4.2.1.9) MUST also be asserted.
-/
def bitKeyCertSign : Nat := 5
/- RFC text (verbatim):
RFC 5280 4.2.1.3:
  id-ce-keyUsage OBJECT IDENTIFIER ::=  { id-ce 15 }

  KeyUsage ::= BIT STRING {
       digitalSignature        (0),
       nonRepudiation          (1), -- recent editions of X.509 have
                            -- renamed this bit to contentCommitment
       keyEncipherment         (2),
       dataEncipherment        (3),
       keyAgreement            (4),
       keyCertSign             (5),
       cRLSign                 (6),
       encipherOnly            (7),
       decipherOnly            (8) }

RFC 5280 4.2.1.3:
  The cRLSign bit is asserted when the subject public key is used
  for verifying signatures on certificate revocation lists (e.g.,
  CRLs, delta CRLs, or ARLs).
-/
def bitCrlSign : Nat := 6

/- RFC text (verbatim):
RFC 5280 4.2.1.7:
  As with Section 4.2.1.6, this extension is used to associate Internet
  style identities with the certificate issuer.  Issuer alternative
  name MUST be encoded as in 4.2.1.6.  Issuer alternative names are not
  processed as part of the certification path validation algorithm in
  Section 6.  (That is, issuer alternative names are not used in name
  chaining and name constraints are not enforced.)

RFC 5280 4.2.1.6:
  The subject alternative name extension allows identities to be bound
  to the subject of the certificate.  These identities may be included
  in addition to or in place of the identity in the subject field of
  the certificate.  Defined options include an Internet electronic mail
  address, a DNS name, an IP address, and a Uniform Resource Identifier
  (URI).  Other options exist, including completely local definitions.
  Multiple name forms, and multiple instances of each name form, MAY be
  included.  Whenever such identities are to be bound into a
  certificate, the subject alternative name (or issuer alternative
  name) extension MUST be used; however, a DNS name MAY also be
  represented in the subject field using the domainComponent attribute
  as described in Section 4.1.2.4.  Note that where such names are
  represented in the subject field implementations are not required to
  convert them into DNS names.
-/
/-- The general names of the subjectAltName and issuerAltName extensions,
the two whose names section 4.2.1.6 constrains ("Issuer alternative name
MUST be encoded as in 4.2.1.6", 4.2.1.7). -/
def Parsed.AltName (p : Parsed) (g : GeneralName) : Prop :=
  ∃ gs, (p.HasV (.subjectAltName gs) ∨ p.HasV (.issuerAltName gs)) ∧ g ∈ gs

/- No RFC rule: lookup of the subjectAltName general names -/
def Parsed.SubjectAltName (p : Parsed) (g : GeneralName) : Prop :=
  ∃ gs, p.HasV (.subjectAltName gs) ∧ g ∈ gs

/- No RFC rule: lookup of the permitted and excluded subtrees -/
def Parsed.Subtree (p : Parsed) (t : GeneralSubtree) : Prop :=
  ∃ pe ex, p.HasV (.nameConstraints pe ex) ∧ ((∃ ts, pe = some ts ∧ t ∈ ts) ∨ (∃ ts, ex = some ts ∧ t ∈ ts))

/- No RFC rule: lookup of the policy information terms -/
def Parsed.Policy (p : Parsed) (pi : PolicyInformation) : Prop :=
  ∃ ps, p.HasV (.certificatePolicies ps) ∧ pi ∈ ps

/- RFC text (verbatim):
RFC 5280 4.2.1.15:
  The same syntax is used for this extension and the
  cRLDistributionPoints extension, and is described in Section
  4.2.1.13.  The same conventions apply to both extensions.
-/
def Parsed.DistPoints (p : Parsed) (ds : List DistributionPoint) : Prop :=
  p.HasV (.cRLDistributionPoints ds) ∨ p.HasV (.freshestCRL ds)

/- No RFC rule: lookup of the general names at each place an extension carries them -/
/-- General name `g` appears at `site` in an extension with criticality
`crit`. -/
def Parsed.NameAt (p : Parsed) (crit : Bool) : NameSite → GeneralName → Prop
  | .altName, g => ∃ gs, (p.Has crit (.subjectAltName gs) ∨ p.Has crit (.issuerAltName gs)) ∧ g ∈ gs
  | .constraint, g =>
    ∃ pe ex t, p.Has crit (.nameConstraints pe ex) ∧
      ((∃ ts, pe = some ts ∧ t ∈ ts) ∨ (∃ ts, ex = some ts ∧ t ∈ ts)) ∧ t.base = g
  | .distributionPoint, g =>
    ∃ ds d gs, (p.Has crit (.cRLDistributionPoints ds) ∨ p.Has crit (.freshestCRL ds)) ∧ d ∈ ds ∧
      d.distributionPoint = some (.fullName gs) ∧ g ∈ gs
  | .crlIssuer, g =>
    ∃ ds d gs, (p.Has crit (.cRLDistributionPoints ds) ∨ p.Has crit (.freshestCRL ds)) ∧ d ∈ ds ∧
      d.cRLIssuer = some gs ∧ g ∈ gs
  | .authorityCertIssuer, g => ∃ k gs s, p.Has crit (.authorityKeyIdentifier k (some gs) s) ∧ g ∈ gs
  | .accessLocation, g =>
    ∃ ads a, (p.Has crit (.authorityInfoAccess ads) ∨ p.Has crit (.subjectInfoAccess ads)) ∧ a ∈ ads ∧
      a.accessLocation = g

/- No RFC rule: lookup of the attributes of the issuer and subject names -/
def Parsed.ATVs (p : Parsed) (a : ATV) : Prop :=
  (∃ r ∈ p.tbs.issuer, a ∈ r) ∨ (∃ r ∈ p.tbs.subject, a ∈ r)

/-! ### Naming attributes (4.1.2.4, Appendix A.1) -/

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  id-at OBJECT IDENTIFIER ::= { joint-iso-ccitt(2) ds(5) 4 }
-/
def idAt (n : Nat) : Oid := ⟨[2, 5, 4, n]⟩
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520name

  id-at-name                AttributeType ::= { id-at 41 }
  id-at-surname             AttributeType ::= { id-at  4 }
  id-at-givenName           AttributeType ::= { id-at 42 }
  id-at-initials            AttributeType ::= { id-at 43 }
  id-at-generationQualifier AttributeType ::= { id-at 44 }

  -- Naming attributes of type X520Name:
  --   X520name ::= DirectoryString (SIZE (1..ub-name))
  --
  -- Expanded to avoid parameterized type:
  X520name ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-name)),
        printableString   PrintableString (SIZE (1..ub-name)),
        universalString   UniversalString (SIZE (1..ub-name)),
        utf8String        UTF8String      (SIZE (1..ub-name)),
        bmpString         BMPString       (SIZE (1..ub-name)) }
-/
def oidAtName : Oid := idAt 41
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520name

  id-at-name                AttributeType ::= { id-at 41 }
  id-at-surname             AttributeType ::= { id-at  4 }
  id-at-givenName           AttributeType ::= { id-at 42 }
  id-at-initials            AttributeType ::= { id-at 43 }
  id-at-generationQualifier AttributeType ::= { id-at 44 }

  -- Naming attributes of type X520Name:
  --   X520name ::= DirectoryString (SIZE (1..ub-name))
  --
  -- Expanded to avoid parameterized type:
  X520name ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-name)),
        printableString   PrintableString (SIZE (1..ub-name)),
        universalString   UniversalString (SIZE (1..ub-name)),
        utf8String        UTF8String      (SIZE (1..ub-name)),
        bmpString         BMPString       (SIZE (1..ub-name)) }
-/
def oidAtSurname : Oid := idAt 4
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520name

  id-at-name                AttributeType ::= { id-at 41 }
  id-at-surname             AttributeType ::= { id-at  4 }
  id-at-givenName           AttributeType ::= { id-at 42 }
  id-at-initials            AttributeType ::= { id-at 43 }
  id-at-generationQualifier AttributeType ::= { id-at 44 }

  -- Naming attributes of type X520Name:
  --   X520name ::= DirectoryString (SIZE (1..ub-name))
  --
  -- Expanded to avoid parameterized type:
  X520name ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-name)),
        printableString   PrintableString (SIZE (1..ub-name)),
        universalString   UniversalString (SIZE (1..ub-name)),
        utf8String        UTF8String      (SIZE (1..ub-name)),
        bmpString         BMPString       (SIZE (1..ub-name)) }
-/
def oidAtGivenName : Oid := idAt 42
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520name

  id-at-name                AttributeType ::= { id-at 41 }
  id-at-surname             AttributeType ::= { id-at  4 }
  id-at-givenName           AttributeType ::= { id-at 42 }
  id-at-initials            AttributeType ::= { id-at 43 }
  id-at-generationQualifier AttributeType ::= { id-at 44 }

  -- Naming attributes of type X520Name:
  --   X520name ::= DirectoryString (SIZE (1..ub-name))
  --
  -- Expanded to avoid parameterized type:
  X520name ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-name)),
        printableString   PrintableString (SIZE (1..ub-name)),
        universalString   UniversalString (SIZE (1..ub-name)),
        utf8String        UTF8String      (SIZE (1..ub-name)),
        bmpString         BMPString       (SIZE (1..ub-name)) }
-/
def oidAtInitials : Oid := idAt 43
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520name

  id-at-name                AttributeType ::= { id-at 41 }
  id-at-surname             AttributeType ::= { id-at  4 }
  id-at-givenName           AttributeType ::= { id-at 42 }
  id-at-initials            AttributeType ::= { id-at 43 }
  id-at-generationQualifier AttributeType ::= { id-at 44 }

  -- Naming attributes of type X520Name:
  --   X520name ::= DirectoryString (SIZE (1..ub-name))
  --
  -- Expanded to avoid parameterized type:
  X520name ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-name)),
        printableString   PrintableString (SIZE (1..ub-name)),
        universalString   UniversalString (SIZE (1..ub-name)),
        utf8String        UTF8String      (SIZE (1..ub-name)),
        bmpString         BMPString       (SIZE (1..ub-name)) }
-/
def oidAtGenerationQualifier : Oid := idAt 44
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520CommonName

  id-at-commonName        AttributeType ::= { id-at 3 }

  -- Naming attributes of type X520CommonName:
  --   X520CommonName ::= DirectoryName (SIZE (1..ub-common-name))
  --
  -- Expanded to avoid parameterized type:
  X520CommonName ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-common-name)),
        printableString   PrintableString (SIZE (1..ub-common-name)),
        universalString   UniversalString (SIZE (1..ub-common-name)),
        utf8String        UTF8String      (SIZE (1..ub-common-name)),
        bmpString         BMPString       (SIZE (1..ub-common-name)) }
-/
def oidAtCommonName : Oid := idAt 3
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520LocalityName

  id-at-localityName      AttributeType ::= { id-at 7 }

  -- Naming attributes of type X520LocalityName:
  --   X520LocalityName ::= DirectoryName (SIZE (1..ub-locality-name))
  --
  -- Expanded to avoid parameterized type:
  X520LocalityName ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-locality-name)),
        printableString   PrintableString (SIZE (1..ub-locality-name)),
        universalString   UniversalString (SIZE (1..ub-locality-name)),
        utf8String        UTF8String      (SIZE (1..ub-locality-name)),
        bmpString         BMPString       (SIZE (1..ub-locality-name)) }
-/
def oidAtLocalityName : Oid := idAt 7
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520StateOrProvinceName

  id-at-stateOrProvinceName AttributeType ::= { id-at 8 }

  -- Naming attributes of type X520StateOrProvinceName:
  --   X520StateOrProvinceName ::= DirectoryName (SIZE (1..ub-state-name))
  --
  -- Expanded to avoid parameterized type:
  X520StateOrProvinceName ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-state-name)),
        printableString   PrintableString (SIZE (1..ub-state-name)),
        universalString   UniversalString (SIZE (1..ub-state-name)),
        utf8String        UTF8String      (SIZE (1..ub-state-name)),
        bmpString         BMPString       (SIZE (1..ub-state-name)) }
-/
def oidAtStateOrProvinceName : Oid := idAt 8
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520OrganizationName

  id-at-organizationName  AttributeType ::= { id-at 10 }

  -- Naming attributes of type X520OrganizationName:
  --   X520OrganizationName ::=
  --          DirectoryName (SIZE (1..ub-organization-name))
  --
  -- Expanded to avoid parameterized type:
  X520OrganizationName ::= CHOICE {
        teletexString     TeletexString
                            (SIZE (1..ub-organization-name)),
        printableString   PrintableString
                            (SIZE (1..ub-organization-name)),
        universalString   UniversalString
                            (SIZE (1..ub-organization-name)),
        utf8String        UTF8String
                            (SIZE (1..ub-organization-name)),
        bmpString         BMPString
                            (SIZE (1..ub-organization-name))  }
-/
def oidAtOrganizationName : Oid := idAt 10
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520OrganizationalUnitName

  id-at-organizationalUnitName AttributeType ::= { id-at 11 }

  -- Naming attributes of type X520OrganizationalUnitName:
  --   X520OrganizationalUnitName ::=
  --          DirectoryName (SIZE (1..ub-organizational-unit-name))
  --
  -- Expanded to avoid parameterized type:
  X520OrganizationalUnitName ::= CHOICE {
        teletexString     TeletexString
                            (SIZE (1..ub-organizational-unit-name)),
        printableString   PrintableString
                            (SIZE (1..ub-organizational-unit-name)),
        universalString   UniversalString
                            (SIZE (1..ub-organizational-unit-name)),
        utf8String        UTF8String
                            (SIZE (1..ub-organizational-unit-name)),
        bmpString         BMPString
                            (SIZE (1..ub-organizational-unit-name)) }
-/
def oidAtOrganizationalUnitName : Oid := idAt 11
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520Title

  id-at-title             AttributeType ::= { id-at 12 }

  -- Naming attributes of type X520Title:
  --   X520Title ::= DirectoryName (SIZE (1..ub-title))
  --
  -- Expanded to avoid parameterized type:
  X520Title ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-title)),
        printableString   PrintableString (SIZE (1..ub-title)),
        universalString   UniversalString (SIZE (1..ub-title)),
        utf8String        UTF8String      (SIZE (1..ub-title)),
        bmpString         BMPString       (SIZE (1..ub-title)) }
-/
def oidAtTitle : Oid := idAt 12
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520dnQualifier

  id-at-dnQualifier       AttributeType ::= { id-at 46 }

  X520dnQualifier ::=     PrintableString
-/
def oidAtDnQualifier : Oid := idAt 46
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520countryName (digraph from IS 3166)

  id-at-countryName       AttributeType ::= { id-at 6 }

  X520countryName ::=     PrintableString (SIZE (2))
-/
def oidAtCountryName : Oid := idAt 6
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520SerialNumber

  id-at-serialNumber      AttributeType ::= { id-at 5 }

  X520SerialNumber ::=    PrintableString (SIZE (1..ub-serial-number))
-/
def oidAtSerialNumber : Oid := idAt 5
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520Pseudonym

  id-at-pseudonym         AttributeType ::= { id-at 65 }

  -- Naming attributes of type X520Pseudonym:
  --   X520Pseudonym ::= DirectoryName (SIZE (1..ub-pseudonym))
  --
  -- Expanded to avoid parameterized type:
  X520Pseudonym ::= CHOICE {
     teletexString     TeletexString   (SIZE (1..ub-pseudonym)),
     printableString   PrintableString (SIZE (1..ub-pseudonym)),
     universalString   UniversalString (SIZE (1..ub-pseudonym)),
     utf8String        UTF8String      (SIZE (1..ub-pseudonym)),
     bmpString         BMPString       (SIZE (1..ub-pseudonym)) }
-/
def oidAtPseudonym : Oid := idAt 65
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type DomainComponent (from RFC 4519)

  id-domainComponent   AttributeType ::= { 0 9 2342 19200300 100 1 25 }

  DomainComponent ::=  IA5String
-/
def oidDomainComponent : Oid := ⟨[0, 9, 2342, 19200300, 100, 1, 25]⟩
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Legacy attributes

  pkcs-9 OBJECT IDENTIFIER ::=
         { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) 9 }

  id-emailAddress      AttributeType ::= { pkcs-9 1 }

  EmailAddress ::=     IA5String (SIZE (1..ub-emailaddress-length))
-/
def oidEmailAddress : Oid := ⟨[1, 2, 840, 113549, 1, 9, 1]⟩

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520name

  id-at-name                AttributeType ::= { id-at 41 }
  id-at-surname             AttributeType ::= { id-at  4 }
  id-at-givenName           AttributeType ::= { id-at 42 }
  id-at-initials            AttributeType ::= { id-at 43 }
  id-at-generationQualifier AttributeType ::= { id-at 44 }

  -- Naming attributes of type X520Name:
  --   X520name ::= DirectoryString (SIZE (1..ub-name))
  --
  -- Expanded to avoid parameterized type:
  X520name ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-name)),
        printableString   PrintableString (SIZE (1..ub-name)),
        universalString   UniversalString (SIZE (1..ub-name)),
        utf8String        UTF8String      (SIZE (1..ub-name)),
        bmpString         BMPString       (SIZE (1..ub-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520CommonName

  id-at-commonName        AttributeType ::= { id-at 3 }

  -- Naming attributes of type X520CommonName:
  --   X520CommonName ::= DirectoryName (SIZE (1..ub-common-name))
  --
  -- Expanded to avoid parameterized type:
  X520CommonName ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-common-name)),
        printableString   PrintableString (SIZE (1..ub-common-name)),
        universalString   UniversalString (SIZE (1..ub-common-name)),
        utf8String        UTF8String      (SIZE (1..ub-common-name)),
        bmpString         BMPString       (SIZE (1..ub-common-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520LocalityName

  id-at-localityName      AttributeType ::= { id-at 7 }

  -- Naming attributes of type X520LocalityName:
  --   X520LocalityName ::= DirectoryName (SIZE (1..ub-locality-name))
  --
  -- Expanded to avoid parameterized type:
  X520LocalityName ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-locality-name)),
        printableString   PrintableString (SIZE (1..ub-locality-name)),
        universalString   UniversalString (SIZE (1..ub-locality-name)),
        utf8String        UTF8String      (SIZE (1..ub-locality-name)),
        bmpString         BMPString       (SIZE (1..ub-locality-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520StateOrProvinceName

  id-at-stateOrProvinceName AttributeType ::= { id-at 8 }

  -- Naming attributes of type X520StateOrProvinceName:
  --   X520StateOrProvinceName ::= DirectoryName (SIZE (1..ub-state-name))
  --
  -- Expanded to avoid parameterized type:
  X520StateOrProvinceName ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-state-name)),
        printableString   PrintableString (SIZE (1..ub-state-name)),
        universalString   UniversalString (SIZE (1..ub-state-name)),
        utf8String        UTF8String      (SIZE (1..ub-state-name)),
        bmpString         BMPString       (SIZE (1..ub-state-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520OrganizationName

  id-at-organizationName  AttributeType ::= { id-at 10 }

  -- Naming attributes of type X520OrganizationName:
  --   X520OrganizationName ::=
  --          DirectoryName (SIZE (1..ub-organization-name))
  --
  -- Expanded to avoid parameterized type:
  X520OrganizationName ::= CHOICE {
        teletexString     TeletexString
                            (SIZE (1..ub-organization-name)),
        printableString   PrintableString
                            (SIZE (1..ub-organization-name)),
        universalString   UniversalString
                            (SIZE (1..ub-organization-name)),
        utf8String        UTF8String
                            (SIZE (1..ub-organization-name)),
        bmpString         BMPString
                            (SIZE (1..ub-organization-name))  }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520OrganizationalUnitName

  id-at-organizationalUnitName AttributeType ::= { id-at 11 }

  -- Naming attributes of type X520OrganizationalUnitName:
  --   X520OrganizationalUnitName ::=
  --          DirectoryName (SIZE (1..ub-organizational-unit-name))
  --
  -- Expanded to avoid parameterized type:
  X520OrganizationalUnitName ::= CHOICE {
        teletexString     TeletexString
                            (SIZE (1..ub-organizational-unit-name)),
        printableString   PrintableString
                            (SIZE (1..ub-organizational-unit-name)),
        universalString   UniversalString
                            (SIZE (1..ub-organizational-unit-name)),
        utf8String        UTF8String
                            (SIZE (1..ub-organizational-unit-name)),
        bmpString         BMPString
                            (SIZE (1..ub-organizational-unit-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520Title

  id-at-title             AttributeType ::= { id-at 12 }

  -- Naming attributes of type X520Title:
  --   X520Title ::= DirectoryName (SIZE (1..ub-title))
  --
  -- Expanded to avoid parameterized type:
  X520Title ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-title)),
        printableString   PrintableString (SIZE (1..ub-title)),
        universalString   UniversalString (SIZE (1..ub-title)),
        utf8String        UTF8String      (SIZE (1..ub-title)),
        bmpString         BMPString       (SIZE (1..ub-title)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520Pseudonym

  id-at-pseudonym         AttributeType ::= { id-at 65 }

  -- Naming attributes of type X520Pseudonym:
  --   X520Pseudonym ::= DirectoryName (SIZE (1..ub-pseudonym))
  --
  -- Expanded to avoid parameterized type:
  X520Pseudonym ::= CHOICE {
     teletexString     TeletexString   (SIZE (1..ub-pseudonym)),
     printableString   PrintableString (SIZE (1..ub-pseudonym)),
     universalString   UniversalString (SIZE (1..ub-pseudonym)),
     utf8String        UTF8String      (SIZE (1..ub-pseudonym)),
     bmpString         BMPString       (SIZE (1..ub-pseudonym)) }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds
  ub-name INTEGER ::= 32768
  ub-common-name INTEGER ::= 64
  ub-locality-name INTEGER ::= 128
  ub-state-name INTEGER ::= 128
  ub-organization-name INTEGER ::= 64
  ub-organizational-unit-name INTEGER ::= 64
  ub-title INTEGER ::= 64

  ub-pseudonym INTEGER ::= 128
-/
/-- Upper bounds (Appendix A.1) of the attributes whose value is a
DirectoryString. -/
def directoryStringBound (o : Oid) : Option Nat :=
  if o = oidAtName ∨ o = oidAtSurname ∨ o = oidAtGivenName ∨ o = oidAtInitials ∨
     o = oidAtGenerationQualifier then some 32768          -- ub-name
  else if o = oidAtCommonName then some 64                 -- ub-common-name
  else if o = oidAtLocalityName then some 128              -- ub-locality-name
  else if o = oidAtStateOrProvinceName then some 128       -- ub-state-name
  else if o = oidAtOrganizationName then some 64           -- ub-organization-name
  else if o = oidAtOrganizationalUnitName then some 64     -- ub-organizational-unit-name
  else if o = oidAtTitle then some 64                      -- ub-title
  else if o = oidAtPseudonym then some 128                 -- ub-pseudonym
  else none

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  Standard sets of attributes have been defined in the X.500 series of
  specifications [X.520].  Implementations of this specification MUST
  be prepared to receive the following standard attribute types in
  issuer and subject (Section 4.1.2.6) names:

     * country,
     * organization,
     * organizational unit,
     * distinguished name qualifier,
     * state or province name,
     * common name (e.g., "Susan Housley"), and
     * serial number.

RFC 5280 4.1.2.4:
  In addition, implementations of this specification SHOULD be prepared
  to receive the following standard attribute types in issuer and
  subject names:

     * locality,
     * title,
     * surname,
     * given name,
     * initials,
     * pseudonym, and
     * generation qualifier (e.g., "Jr.", "3rd", or "IV").

RFC 5280 4.1.2.4:
  The syntax and associated object identifiers (OIDs) for these
  attribute types are provided in the ASN.1 modules in Appendix A.

RFC 5280 4.1.2.4:
  In addition, implementations of this specification MUST be prepared
  to receive the domainComponent attribute, as defined in [RFC4519].
  The Domain Name System (DNS) provides a hierarchical resource
  labeling system.  This attribute provides a convenient mechanism for
  organizations that wish to use DNs that parallel their DNS names.
  This is not a replacement for the dNSName component of the
  alternative name extensions.  Implementations are not required to
  convert such names into DNS names.  The syntax and associated OID for
  this attribute type are provided in the ASN.1 modules in Appendix A.
  Rules for encoding internationalized domain names for use with the
  domainComponent attribute type are specified in Section 7.3.

RFC 5280 Appendix A.1:
  -- suggested naming attributes: Definition of the following
  --   information object set may be augmented to meet local
  --   requirements.  Note that deleting members of the set may
  --   prevent interoperability with conforming implementations.
  -- presented in pairs: the AttributeType followed by the
  --   type definition for the corresponding AttributeValue

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520name

  id-at-name                AttributeType ::= { id-at 41 }
  id-at-surname             AttributeType ::= { id-at  4 }
  id-at-givenName           AttributeType ::= { id-at 42 }
  id-at-initials            AttributeType ::= { id-at 43 }
  id-at-generationQualifier AttributeType ::= { id-at 44 }

  -- Naming attributes of type X520Name:
  --   X520name ::= DirectoryString (SIZE (1..ub-name))
  --
  -- Expanded to avoid parameterized type:
  X520name ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-name)),
        printableString   PrintableString (SIZE (1..ub-name)),
        universalString   UniversalString (SIZE (1..ub-name)),
        utf8String        UTF8String      (SIZE (1..ub-name)),
        bmpString         BMPString       (SIZE (1..ub-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520CommonName

  id-at-commonName        AttributeType ::= { id-at 3 }

  -- Naming attributes of type X520CommonName:
  --   X520CommonName ::= DirectoryName (SIZE (1..ub-common-name))
  --
  -- Expanded to avoid parameterized type:
  X520CommonName ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-common-name)),
        printableString   PrintableString (SIZE (1..ub-common-name)),
        universalString   UniversalString (SIZE (1..ub-common-name)),
        utf8String        UTF8String      (SIZE (1..ub-common-name)),
        bmpString         BMPString       (SIZE (1..ub-common-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520LocalityName

  id-at-localityName      AttributeType ::= { id-at 7 }

  -- Naming attributes of type X520LocalityName:
  --   X520LocalityName ::= DirectoryName (SIZE (1..ub-locality-name))
  --
  -- Expanded to avoid parameterized type:
  X520LocalityName ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-locality-name)),
        printableString   PrintableString (SIZE (1..ub-locality-name)),
        universalString   UniversalString (SIZE (1..ub-locality-name)),
        utf8String        UTF8String      (SIZE (1..ub-locality-name)),
        bmpString         BMPString       (SIZE (1..ub-locality-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520StateOrProvinceName

  id-at-stateOrProvinceName AttributeType ::= { id-at 8 }

  -- Naming attributes of type X520StateOrProvinceName:
  --   X520StateOrProvinceName ::= DirectoryName (SIZE (1..ub-state-name))
  --
  -- Expanded to avoid parameterized type:
  X520StateOrProvinceName ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-state-name)),
        printableString   PrintableString (SIZE (1..ub-state-name)),
        universalString   UniversalString (SIZE (1..ub-state-name)),
        utf8String        UTF8String      (SIZE (1..ub-state-name)),
        bmpString         BMPString       (SIZE (1..ub-state-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520OrganizationName

  id-at-organizationName  AttributeType ::= { id-at 10 }

  -- Naming attributes of type X520OrganizationName:
  --   X520OrganizationName ::=
  --          DirectoryName (SIZE (1..ub-organization-name))
  --
  -- Expanded to avoid parameterized type:
  X520OrganizationName ::= CHOICE {
        teletexString     TeletexString
                            (SIZE (1..ub-organization-name)),
        printableString   PrintableString
                            (SIZE (1..ub-organization-name)),
        universalString   UniversalString
                            (SIZE (1..ub-organization-name)),
        utf8String        UTF8String
                            (SIZE (1..ub-organization-name)),
        bmpString         BMPString
                            (SIZE (1..ub-organization-name))  }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520OrganizationalUnitName

  id-at-organizationalUnitName AttributeType ::= { id-at 11 }

  -- Naming attributes of type X520OrganizationalUnitName:
  --   X520OrganizationalUnitName ::=
  --          DirectoryName (SIZE (1..ub-organizational-unit-name))
  --
  -- Expanded to avoid parameterized type:
  X520OrganizationalUnitName ::= CHOICE {
        teletexString     TeletexString
                            (SIZE (1..ub-organizational-unit-name)),
        printableString   PrintableString
                            (SIZE (1..ub-organizational-unit-name)),
        universalString   UniversalString
                            (SIZE (1..ub-organizational-unit-name)),
        utf8String        UTF8String
                            (SIZE (1..ub-organizational-unit-name)),
        bmpString         BMPString
                            (SIZE (1..ub-organizational-unit-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520Title

  id-at-title             AttributeType ::= { id-at 12 }

  -- Naming attributes of type X520Title:
  --   X520Title ::= DirectoryName (SIZE (1..ub-title))
  --
  -- Expanded to avoid parameterized type:
  X520Title ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-title)),
        printableString   PrintableString (SIZE (1..ub-title)),
        universalString   UniversalString (SIZE (1..ub-title)),
        utf8String        UTF8String      (SIZE (1..ub-title)),
        bmpString         BMPString       (SIZE (1..ub-title)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520dnQualifier

  id-at-dnQualifier       AttributeType ::= { id-at 46 }

  X520dnQualifier ::=     PrintableString

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520countryName (digraph from IS 3166)

  id-at-countryName       AttributeType ::= { id-at 6 }

  X520countryName ::=     PrintableString (SIZE (2))

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520SerialNumber

  id-at-serialNumber      AttributeType ::= { id-at 5 }

  X520SerialNumber ::=    PrintableString (SIZE (1..ub-serial-number))

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520Pseudonym

  id-at-pseudonym         AttributeType ::= { id-at 65 }

  -- Naming attributes of type X520Pseudonym:
  --   X520Pseudonym ::= DirectoryName (SIZE (1..ub-pseudonym))
  --
  -- Expanded to avoid parameterized type:
  X520Pseudonym ::= CHOICE {
     teletexString     TeletexString   (SIZE (1..ub-pseudonym)),
     printableString   PrintableString (SIZE (1..ub-pseudonym)),
     universalString   UniversalString (SIZE (1..ub-pseudonym)),
     utf8String        UTF8String      (SIZE (1..ub-pseudonym)),
     bmpString         BMPString       (SIZE (1..ub-pseudonym)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type DomainComponent (from RFC 4519)

  id-domainComponent   AttributeType ::= { 0 9 2342 19200300 100 1 25 }

  DomainComponent ::=  IA5String

RFC 5280 Appendix A.1:
  -- Legacy attributes

  pkcs-9 OBJECT IDENTIFIER ::=
         { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) 9 }

  id-emailAddress      AttributeType ::= { pkcs-9 1 }

  EmailAddress ::=     IA5String (SIZE (1..ub-emailaddress-length))

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds
  ub-name INTEGER ::= 32768
  ub-common-name INTEGER ::= 64
  ub-locality-name INTEGER ::= 128
  ub-state-name INTEGER ::= 128
  ub-organization-name INTEGER ::= 64
  ub-organizational-unit-name INTEGER ::= 64
  ub-title INTEGER ::= 64
  ub-serial-number INTEGER ::= 64

  ub-emailaddress-length INTEGER ::= 255

  ub-pseudonym INTEGER ::= 128
-/
/-- The value has the syntax Appendix A.1 gives its attribute type. Types
outside the list are unconstrained (ANY). -/
def AttributeValueOk (type : Oid) (v : Node) : Prop :=
  (∀ ub, directoryStringBound type = some ub →
    ∃ s : Str, v = s.der ∧ isDirectoryString s.kind ∧ s.SizeIn 1 (some ub)) ∧
  (type = oidAtCountryName → ∃ c, v = Str.der ⟨.printable, c⟩ ∧ Str.SizeIn ⟨.printable, c⟩ 2 (some 2)) ∧
  (type = oidAtSerialNumber → ∃ c, v = Str.der ⟨.printable, c⟩ ∧ Str.SizeIn ⟨.printable, c⟩ 1 (some 64)) ∧
  (type = oidAtDnQualifier → ∃ c, v = Str.der ⟨.printable, c⟩) ∧
  (type = oidDomainComponent → ∃ c, v = Str.der ⟨.ia5, c⟩) ∧
  (type = oidEmailAddress → ∃ c, v = Str.der ⟨.ia5, c⟩ ∧ Str.SizeIn ⟨.ia5, c⟩ 1 (some 255))

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
   As noted above, distinguished names are composed of attributes.  This
   specification does not restrict the set of attribute types that may
   appear in names.  However, conforming implementations MUST be
   prepared to receive certificates with issuer names containing the set
   of attribute types defined below.  This specification RECOMMENDS
   support for additional attribute types.

RFC 5280 4.1.2.4:
   Standard sets of attributes have been defined in the X.500 series of
   specifications [X.520].  Implementations of this specification MUST
   be prepared to receive the following standard attribute types in
   issuer and subject (Section 4.1.2.6) names:

RFC 5280 4.1.2.4:
      * country,
      * organization,
      * organizational unit,
      * distinguished name qualifier,
      * state or province name,
      * common name (e.g., "Susan Housley"), and
      * serial number.

RFC 5280 4.1.2.4:
   In addition, implementations of this specification MUST be prepared
   to receive the domainComponent attribute, as defined in [RFC4519].
   The Domain Name System (DNS) provides a hierarchical resource
   labeling system.  This attribute provides a convenient mechanism for
   organizations that wish to use DNs that parallel their DNS names.
   This is not a replacement for the dNSName component of the
   alternative name extensions.  Implementations are not required to
   convert such names into DNS names.  The syntax and associated OID for
   this attribute type are provided in the ASN.1 modules in Appendix A.
   Rules for encoding internationalized domain names for use with the
   domainComponent attribute type are specified in Section 7.3.

RFC 5280 4.1.2.6:
   The subject field is defined as the X.501 type Name.  Implementation
   requirements for this field are those defined for the issuer field
   (Section 4.1.2.4).  Implementations of this specification MUST be
   prepared to receive subject names containing the attribute types
   required for the issuer field.  Implementations of this specification
   SHOULD be prepared to receive subject names containing the
   recommended attribute types for the issuer field.  The syntax and
   associated object identifiers (OIDs) for these attribute types are
   provided in the ASN.1 modules in Appendix A.  Implementations of this
   specification MAY use the comparison rules in Section 7.1 to process
   unfamiliar attribute types (i.e., for name chaining) whose attribute
   values use one of the encoding options from DirectoryString.  Binary
   comparison should be used when unfamiliar attribute types include
   attribute values with encoding options other than those found in
   DirectoryString.  This allows implementations to process certificates
   with unfamiliar attributes in the subject name.
-/
/-- The attribute types every implementation "MUST be prepared to receive"
in issuer and subject names (4.1.2.4, 4.1.2.6): country, organization,
organizational unit, distinguished name qualifier, state or province name,
common name, serial number, and domainComponent. -/
def mustReceiveAttributeTypes : List Oid :=
  [oidAtCountryName, oidAtOrganizationName, oidAtOrganizationalUnitName, oidAtDnQualifier,
   oidAtStateOrProvinceName, oidAtCommonName, oidAtSerialNumber, oidDomainComponent]

/-! ### IP address constraint shape (4.2.1.10) -/

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
  The syntax of iPAddress MUST be as described in Section 4.2.1.6 with
  the following additions specifically for name constraints.  For IPv4
  addresses, the iPAddress field of GeneralName MUST contain eight (8)
  octets, encoded in the style of RFC 4632 (CIDR) to represent an
  address range [RFC4632].  For IPv6 addresses, the iPAddress field
  MUST contain 32 octets similarly encoded.  For example, a name
  constraint for "class C" subnet 192.0.2.0 is represented as the
  octets C0 00 02 00 FF FF FF 00, representing the CIDR notation
  192.0.2.0/24 (mask 255.255.255.0).
-/
/-- A CIDR mask: ones, then zeros (RFC 4632). -/
def PrefixMask (m : Bytes) : Prop :=
  ∃ k, m.flatMap Asn1Spec.octetBits = List.replicate k true ++ List.replicate (8 * m.length - k) false

/-! ### The SmtpUTF8Mailbox name form (RFC 9598 3) -/

/- RFC text (verbatim):
RFC 9598 3:
   id-on-SmtpUTF8Mailbox OBJECT IDENTIFIER ::= { id-on 9 }

   SmtpUTF8Mailbox ::= UTF8String (SIZE (1..MAX))
   -- SmtpUTF8Mailbox conforms to Mailbox as specified
   -- in Section 3.3 of RFC 6531. Additionally, all domain
   -- labels included in the SmtpUTF8Mailbox value are
   -- encoded as LDH labels. In particular, domain labels
   -- are not encoded as U-labels and instead are encoded
   -- using their A-label representation.

RFC 9598 Appendix A:
   id-on OBJECT IDENTIFIER ::= { id-pkix 8 }
-/
/-- id-on-SmtpUTF8Mailbox: "{ id-on 9 }" (RFC 9598 3), id-on being
id-pkix 8. -/
def oidSmtpUTF8Mailbox : Oid := idPkix [8, 9]

/- RFC text (verbatim):
RFC 9598 3:
   id-on-SmtpUTF8Mailbox OBJECT IDENTIFIER ::= { id-on 9 }

   SmtpUTF8Mailbox ::= UTF8String (SIZE (1..MAX))
   -- SmtpUTF8Mailbox conforms to Mailbox as specified
   -- in Section 3.3 of RFC 6531. Additionally, all domain
   -- labels included in the SmtpUTF8Mailbox value are
   -- encoded as LDH labels. In particular, domain labels
   -- are not encoded as U-labels and instead are encoded
   -- using their A-label representation.

RFC 9598 3:
   When the subjectAltName (or issuerAltName) extension contains an
   internationalized email address with a non-ASCII Local-part, the
   address MUST be stored in the SmtpUTF8Mailbox name form of otherName.
   The format of SmtpUTF8Mailbox is a modified version of the
   internationalized Mailbox that was defined in Section 3.3 of
   [RFC6531], which was derived from Mailbox as defined in Section 4.1.2
   of [RFC5321].  [RFC6531] defines the following ABNF rules for Mailbox
   whose parts are modified for internationalization: Local-part, Dot-
   string, Quoted-string, QcontentSMTP, Domain, and Atom.  In
   particular, Local-part was updated to also support UTF8-non-ascii.
   UTF8-non-ascii was described by Section 3.1 of [RFC6532].  Also,
   domain was extended to support U-labels, as defined in [RFC5890].

RFC 9598 3:
   SmtpUTF8Mailbox is encoded as UTF8String.  The UTF8String encoding
   MUST NOT contain a Byte Order Mark (BOM) [RFC3629] to aid consistency
   across implementations, particularly for comparison.
-/
/-- The address an SmtpUTF8Mailbox otherName carries: "SmtpUTF8Mailbox ::=
UTF8String" (RFC 9598 3), its octets. -/
def GeneralName.smtpUtf8Mailbox? : GeneralName → Option Bytes
  | .otherName o (.prim t c) =>
    if o = oidSmtpUTF8Mailbox ∧ t = Tag.univ Asn1Spec.StringKind.utf8.tagNumber then some c else none
  | _ => none

/-! ## Part 5. The rules of sections 4.1 and 4.2 -/

/- RFC text (verbatim):
RFC 5280 4.2:
   Each extension includes an OID and an ASN.1 structure.  When an
   extension appears in a certificate, the OID appears as the field
   extnID and the corresponding ASN.1 DER encoded structure is the value
   of the octet string extnValue.  A certificate MUST NOT include more
   than one instance of a particular extension.  For example, a
   certificate may contain only one authority key identifier extension
   (Section 4.2.1.1).  An extension includes the boolean critical, with
   a default value of FALSE.  The text for each extension specifies the
   acceptable values for the critical field for CAs conforming to this
   profile.
-/
/-- Each MUST or MUST NOT of sections 4.1 and 4.2 that can be checked from
the certificate alone and that the RFC does not require relying parties
to accept when broken. A conforming CA never issues a certificate that
breaks one; a parser may reject one that does. -/
inductive CertRule where
  /- RFC text (verbatim):
  RFC 5280 4.1.1.2:
     This field MUST contain the same algorithm identifier as the
     signature field in the sequence tbsCertificate (Section 4.1.2.3).

  RFC 5280 4.1.2.3:
     This field MUST contain the same algorithm identifier as the
     signatureAlgorithm field in the sequence Certificate (Section
     4.1.1.2).  The contents of the optional parameters field will vary
     according to the algorithm identified.  [RFC3279], [RFC4055], and
     [RFC4491] list supported signature algorithms, but other signature
     algorithms MAY also be supported.
  -/
  /-- 4.1.1.2, 4.1.2.3: signatureAlgorithm MUST equal tbsCertificate.signature. -/
  | signatureAlgorithmMismatch
  /- RFC text (verbatim):
  RFC 5280 4.1.2.2:
     The serial number MUST be a positive integer assigned by the CA to
     each certificate.  It MUST be unique for each certificate issued by a
     given CA (i.e., the issuer name and serial number identify a unique
     certificate).  CAs MUST force the serialNumber to be a non-negative
     integer.

  RFC 5280 4.1.2.2:
     Note: Non-conforming CAs may issue certificates with serial numbers
     that are negative or zero.  Certificate users SHOULD be prepared to
     gracefully handle such certificates.
  -/
  /-- 4.1.2.2: the serial number MUST be a positive integer. -/
  | serialNotPositive
  /- RFC text (verbatim):
  RFC 5280 4.1.2.2:
     Given the uniqueness requirements above, serial numbers can be
     expected to contain long integers.  Certificate users MUST be able to
     handle serialNumber values up to 20 octets.  Conforming CAs MUST NOT
     use serialNumber values longer than 20 octets.
  -/
  /-- 4.1.2.2: CAs MUST NOT use serialNumber values longer than 20 octets. -/
  | serialTooLong
  /- RFC text (verbatim):
  RFC 5280 4.1.2.4:
     The issuer field identifies the entity that has signed and issued the
     certificate.  The issuer field MUST contain a non-empty distinguished
     name (DN).  The issuer field is defined as the X.501 type Name
     [X.501].  Name is defined by the following ASN.1 structures:
  -/
  /-- 4.1.2.4: the issuer field MUST contain a non-empty DN. -/
  | issuerEmpty
  /- RFC text (verbatim):
  RFC 5280 4.1.2.5.2:
     For the purposes of this profile, GeneralizedTime values MUST be
     expressed in Greenwich Mean Time (Zulu) and MUST include seconds
     (i.e., times are YYYYMMDDHHMMSSZ), even where the number of seconds
     is zero.  GeneralizedTime values MUST NOT include fractional seconds.
  -/
  /-- 4.1.2.5.2: GeneralizedTime MUST NOT include fractional seconds. -/
  | fractionalSeconds
  /- RFC text (verbatim):
  RFC 5280 4.1.2.6:
     The subject field identifies the entity associated with the public
     key stored in the subject public key field.  The subject name MAY be
     carried in the subject field and/or the subjectAltName extension.  If
     the subject is a CA (e.g., the basic constraints extension, as
     discussed in Section 4.2.1.9, is present and the value of cA is
     TRUE), then the subject field MUST be populated with a non-empty
     distinguished name matching the contents of the issuer field (Section
     4.1.2.4) in all certificates issued by the subject CA.  If the
     subject is a CRL issuer (e.g., the key usage extension, as discussed
     in Section 4.2.1.3, is present and the value of cRLSign is TRUE),
     then the subject field MUST be populated with a non-empty
     distinguished name matching the contents of the issuer field (Section
     5.1.2.3) in all CRLs issued by the subject CRL issuer.  If subject
     naming information is present only in the subjectAltName extension
     (e.g., a key bound only to an email address or URI), then the subject
     name MUST be an empty sequence and the subjectAltName extension MUST
     be critical.

  RFC 5280 4.2.1.6:
     Further, if the only subject identity included in the certificate is
     an alternative name form (e.g., an electronic mail address), then the
     subject distinguished name MUST be empty (an empty sequence), and the
     subjectAltName extension MUST be present.  If the subject field
     contains an empty sequence, then the issuing CA MUST include a
     subjectAltName extension that is marked as critical.  When including
     the subjectAltName extension in a certificate that has a non-empty
     subject distinguished name, conforming CAs SHOULD mark the
     subjectAltName extension as non-critical.
  -/
  /-- 4.1.2.6, 4.2.1.6: an empty subject requires a critical subjectAltName. -/
  | emptySubjectWithoutCriticalSan
  /- RFC text (verbatim):
  RFC 5280 4.1.2.6:
     The subject field identifies the entity associated with the public
     key stored in the subject public key field.  The subject name MAY be
     carried in the subject field and/or the subjectAltName extension.  If
     the subject is a CA (e.g., the basic constraints extension, as
     discussed in Section 4.2.1.9, is present and the value of cA is
     TRUE), then the subject field MUST be populated with a non-empty
     distinguished name matching the contents of the issuer field (Section
     4.1.2.4) in all certificates issued by the subject CA.  If the
     subject is a CRL issuer (e.g., the key usage extension, as discussed
     in Section 4.2.1.3, is present and the value of cRLSign is TRUE),
     then the subject field MUST be populated with a non-empty
     distinguished name matching the contents of the issuer field (Section
     5.1.2.3) in all CRLs issued by the subject CRL issuer.  If subject
     naming information is present only in the subjectAltName extension
     (e.g., a key bound only to an email address or URI), then the subject
     name MUST be an empty sequence and the subjectAltName extension MUST
     be critical.
  -/
  /-- 4.1.2.6: a CA (basic constraints cA TRUE) has a non-empty subject. -/
  | caSubjectEmpty
  /- RFC text (verbatim):
  RFC 5280 4.1.2.6:
     The subject field identifies the entity associated with the public
     key stored in the subject public key field.  The subject name MAY be
     carried in the subject field and/or the subjectAltName extension.  If
     the subject is a CA (e.g., the basic constraints extension, as
     discussed in Section 4.2.1.9, is present and the value of cA is
     TRUE), then the subject field MUST be populated with a non-empty
     distinguished name matching the contents of the issuer field (Section
     4.1.2.4) in all certificates issued by the subject CA.  If the
     subject is a CRL issuer (e.g., the key usage extension, as discussed
     in Section 4.2.1.3, is present and the value of cRLSign is TRUE),
     then the subject field MUST be populated with a non-empty
     distinguished name matching the contents of the issuer field (Section
     5.1.2.3) in all CRLs issued by the subject CRL issuer.  If subject
     naming information is present only in the subjectAltName extension
     (e.g., a key bound only to an email address or URI), then the subject
     name MUST be an empty sequence and the subjectAltName extension MUST
     be critical.
  -/
  /-- 4.1.2.6: a CRL issuer (key usage cRLSign) has a non-empty subject. -/
  | crlIssuerSubjectEmpty
  /- RFC text (verbatim):
  RFC 5280 4.1:
     TBSCertificate  ::=  SEQUENCE  {
          version         [0]  EXPLICIT Version DEFAULT v1,
          serialNumber         CertificateSerialNumber,
          signature            AlgorithmIdentifier,
          issuer               Name,
          validity             Validity,
          subject              Name,
          subjectPublicKeyInfo SubjectPublicKeyInfo,
          issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,
                               -- If present, version MUST be v2 or v3
          subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL,
                               -- If present, version MUST be v2 or v3
          extensions      [3]  EXPLICIT Extensions OPTIONAL
                               -- If present, version MUST be v3
          }

  RFC 5280 4.1.2.8:
     These fields MUST only appear if the version is 2 or 3 (Section
     4.1.2.1).  These fields MUST NOT appear if the version is 1.  The
     subject and issuer unique identifiers are present in the certificate
     to handle the possibility of reuse of subject and/or issuer names
     over time.  This profile RECOMMENDS that names not be reused for
     different entities and that Internet certificates not make use of
     unique identifiers.  CAs conforming to this profile MUST NOT generate
     certificates with unique identifiers.  Applications conforming to
     this profile SHOULD be capable of parsing certificates that include
     unique identifiers, but there are no processing requirements
     associated with the unique identifiers.
  -/
  /-- 4.1.2.8, 4.1 (ASN.1 comments): unique identifiers MUST NOT appear in v1. -/
  | uniqueIdentifierInV1
  /- RFC text (verbatim):
  RFC 5280 4.1:
     TBSCertificate  ::=  SEQUENCE  {
          version         [0]  EXPLICIT Version DEFAULT v1,
          serialNumber         CertificateSerialNumber,
          signature            AlgorithmIdentifier,
          issuer               Name,
          validity             Validity,
          subject              Name,
          subjectPublicKeyInfo SubjectPublicKeyInfo,
          issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,
                               -- If present, version MUST be v2 or v3
          subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL,
                               -- If present, version MUST be v2 or v3
          extensions      [3]  EXPLICIT Extensions OPTIONAL
                               -- If present, version MUST be v3
          }

  RFC 5280 4.1:
     Version  ::=  INTEGER  {  v1(0), v2(1), v3(2)  }

  RFC 5280 4.1.2.8:
     These fields MUST only appear if the version is 2 or 3 (Section
     4.1.2.1).  These fields MUST NOT appear if the version is 1.  The
     subject and issuer unique identifiers are present in the certificate
     to handle the possibility of reuse of subject and/or issuer names
     over time.  This profile RECOMMENDS that names not be reused for
     different entities and that Internet certificates not make use of
     unique identifiers.  CAs conforming to this profile MUST NOT generate
     certificates with unique identifiers.  Applications conforming to
     this profile SHOULD be capable of parsing certificates that include
     unique identifiers, but there are no processing requirements
     associated with the unique identifiers.
  -/
  /-- 4.1 ASN.1 and 4.1.2.8: unique identifiers appear only in v2 or v3,
  including when the INTEGER version is an otherwise unknown value. -/
  | uniqueIdentifierOutsideV2V3
  /- RFC text (verbatim):
  RFC 5280 4.1.2.8:
     These fields MUST only appear if the version is 2 or 3 (Section
     4.1.2.1).  These fields MUST NOT appear if the version is 1.  The
     subject and issuer unique identifiers are present in the certificate
     to handle the possibility of reuse of subject and/or issuer names
     over time.  This profile RECOMMENDS that names not be reused for
     different entities and that Internet certificates not make use of
     unique identifiers.  CAs conforming to this profile MUST NOT generate
     certificates with unique identifiers.  Applications conforming to
     this profile SHOULD be capable of parsing certificates that include
     unique identifiers, but there are no processing requirements
     associated with the unique identifiers.
  -/
  /-- 4.1.2.8: CAs MUST NOT generate certificates with unique identifiers. -/
  | uniqueIdentifierPresent
  /- RFC text (verbatim):
  RFC 5280 4.1:
     TBSCertificate  ::=  SEQUENCE  {
          version         [0]  EXPLICIT Version DEFAULT v1,
          serialNumber         CertificateSerialNumber,
          signature            AlgorithmIdentifier,
          issuer               Name,
          validity             Validity,
          subject              Name,
          subjectPublicKeyInfo SubjectPublicKeyInfo,
          issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,
                               -- If present, version MUST be v2 or v3
          subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL,
                               -- If present, version MUST be v2 or v3
          extensions      [3]  EXPLICIT Extensions OPTIONAL
                               -- If present, version MUST be v3
          }

  RFC 5280 4.1.2.1:
     This field describes the version of the encoded certificate.  When
     extensions are used, as expected in this profile, version MUST be 3
     (value is 2).  If no extensions are present, but a UniqueIdentifier
     is present, the version SHOULD be 2 (value is 1); however, the
     version MAY be 3.  If only basic fields are present, the version
     SHOULD be 1 (the value is omitted from the certificate as the default
     value); however, the version MAY be 2 or 3.

  RFC 5280 4.1.2.9:
     This field MUST only appear if the version is 3 (Section 4.1.2.1).
     If present, this field is a SEQUENCE of one or more certificate
     extensions.  The format and content of certificate extensions in the
     Internet PKI are defined in Section 4.2.
  -/
  /-- 4.1.2.1, 4.1.2.9: extensions appear only in v3. -/
  | extensionsNotV3
  /- RFC text (verbatim):
  RFC 5280 4.2:
     Each extension includes an OID and an ASN.1 structure.  When an
     extension appears in a certificate, the OID appears as the field
     extnID and the corresponding ASN.1 DER encoded structure is the value
     of the octet string extnValue.  A certificate MUST NOT include more
     than one instance of a particular extension.  For example, a
     certificate may contain only one authority key identifier extension
     (Section 4.2.1.1).  An extension includes the boolean critical, with
     a default value of FALSE.  The text for each extension specifies the
     acceptable values for the critical field for CAs conforming to this
     profile.
  -/
  /-- 4.2: a certificate MUST NOT include more than one instance of an extension. -/
  | duplicateExtension
  /- RFC text (verbatim):
  RFC 5280 4.2.1.1:
     Conforming CAs MUST mark this extension as non-critical.
  -/
  /-- 4.2.1.1: authority key identifier MUST be non-critical. -/
  | authorityKeyIdentifierCritical
  /- RFC text (verbatim):
  RFC 5280 Appendix A.2:
  AuthorityKeyIdentifier ::= SEQUENCE {
      keyIdentifier             [0] KeyIdentifier            OPTIONAL,
      authorityCertIssuer       [1] GeneralNames             OPTIONAL,
      authorityCertSerialNumber [2] CertificateSerialNumber  OPTIONAL }
      -- authorityCertIssuer and authorityCertSerialNumber MUST both
      -- be present or both be absent
  -/
  /-- Appendix A.2: authorityCertIssuer and authorityCertSerialNumber MUST both
  be present or both be absent. -/
  | authorityCertIssuerSerialUnpaired
  /- RFC text (verbatim):
  RFC 5280 4.2.1.2:
     Conforming CAs MUST mark this extension as non-critical.
  -/
  /-- 4.2.1.2: subject key identifier MUST be non-critical. -/
  | subjectKeyIdentifierCritical
  /- RFC text (verbatim):
  RFC 5280 4.2.1.2:
     To facilitate certification path construction, this extension MUST
     appear in all conforming CA certificates, that is, all certificates
     including the basic constraints extension (Section 4.2.1.9) where the
     value of cA is TRUE.  In conforming CA certificates, the value of the
     subject key identifier MUST be the value placed in the key identifier
     field of the authority key identifier extension (Section 4.2.1.1) of
     certificates issued by the subject of this certificate.  Applications
     are not required to verify that key identifiers match when performing
     certification path validation.
  -/
  /-- 4.2.1.2: it MUST appear in all CA certificates (cA TRUE). -/
  | caWithoutSubjectKeyIdentifier
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
     This profile does not restrict the combinations of bits that may be
     set in an instantiation of the keyUsage extension.  However,
     appropriate values for keyUsage extensions for particular algorithms
     are specified in [RFC3279], [RFC4055], and [RFC4491].  When the
     keyUsage extension appears in a certificate, at least one of the bits
     MUST be set to 1.
  -/
  /-- 4.2.1.3: at least one key usage bit MUST be set. -/
  | keyUsageEmpty
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The keyCertSign bit is asserted when the subject public key is
        used for verifying signatures on public key certificates.  If the
        keyCertSign bit is asserted, then the cA bit in the basic
        constraints extension (Section 4.2.1.9) MUST also be asserted.

  RFC 5280 4.2.1.9:
     The cA boolean indicates whether the certified public key may be used
     to verify certificate signatures.  If the cA boolean is not asserted,
     then the keyCertSign bit in the key usage extension MUST NOT be
     asserted.  If the basic constraints extension is not present in a
     version 3 certificate, or the extension is present but the cA boolean
     is not asserted, then the certified public key MUST NOT be used to
     verify certificate signatures.
  -/
  /-- 4.2.1.3, 4.2.1.9: keyCertSign requires basic constraints cA TRUE. -/
  | keyCertSignWithoutCA
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The keyCertSign bit is asserted when the subject public key is
        used for verifying signatures on public key certificates.  If the
        keyCertSign bit is asserted, then the cA bit in the basic
        constraints extension (Section 4.2.1.9) MUST also be asserted.

  RFC 5280 4.2.1.9:
     Conforming CAs MUST include this extension in all CA certificates
     that contain public keys used to validate digital signatures on
     certificates and MUST mark the extension as critical in such
     certificates.  This extension MAY appear as a critical or non-
     critical extension in CA certificates that contain public keys used
     exclusively for purposes other than validating digital signatures on
     certificates.  Such CA certificates include ones that contain public
     keys used exclusively for validating digital signatures on CRLs and
     ones that contain key management public keys used with certificate
     enrollment protocols.  This extension MAY appear as a critical or
     non-critical extension in end entity certificates.
  -/
  /-- 4.2.1.9: a certificate whose key verifies certificate signatures
  (keyCertSign asserted) MUST mark basic constraints critical. -/
  | certSignerBasicConstraintsNotCritical
  /- RFC text (verbatim):
  RFC 5280 4.2.1.9:
     CAs MUST NOT include the pathLenConstraint field unless the cA
     boolean is asserted and the key usage extension asserts the
     keyCertSign bit.
  -/
  /-- 4.2.1.9: pathLenConstraint only with cA TRUE and keyCertSign asserted. -/
  | pathLenWithoutCertSign
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
     The certificate policies extension contains a sequence of one or more
     policy information terms, each of which consists of an object
     identifier (OID) and optional qualifiers.  Optional qualifiers, which
     MAY be present, are not expected to change the definition of the
     policy.  A certificate policy OID MUST NOT appear more than once in a
     certificate policies extension.
  -/
  /-- 4.2.1.4: a policy OID MUST NOT appear more than once. -/
  | duplicatePolicy
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
     To promote interoperability, this profile RECOMMENDS that policy
     information terms consist of only an OID.  Where an OID alone is
     insufficient, this profile strongly recommends that the use of
     qualifiers be limited to those identified in this section.  When
     qualifiers are used with the special policy anyPolicy, they MUST be
     limited to the qualifiers identified in this section.  Only those
     qualifiers returned as a result of path validation are considered.

  RFC 5280 Appendix A.2:
  -- Implementations that recognize additional policy qualifiers MUST
  -- augment the following definition for PolicyQualifierId

  PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )
  -/
  /-- 4.2.1.4: qualifiers on anyPolicy are limited to CPS pointer and user notice. -/
  | anyPolicyOtherQualifier
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
     The CPS Pointer qualifier contains a pointer to a Certification
     Practice Statement (CPS) published by the CA.  The pointer is in the
     form of a URI.  Processing requirements for this qualifier are a
     local matter.  No action is mandated by this specification regardless
     of the criticality value asserted for the extension.
  -/
  /-- 4.2.1.4: a CPS pointer is a URI, with RFC 3986 syntax. -/
  | cpsPointerNotUri
  /- RFC text (verbatim):
RFC 6818 3 (replacing the tenth paragraph of RFC 5280 4.2.1.4):
  An explicitText field includes the textual statement directly in
  the certificate.  The explicitText field is a string with a
  maximum size of 200 characters.  Conforming CAs SHOULD use the
| UTF8String encoding for explicitText.  VisibleString or BMPString
| are acceptable but less preferred alternatives.  Conforming CAs
| MUST NOT encode explicitText as IA5String.  The explicitText string
| SHOULD NOT include any control characters (e.g., U+0000 to U+001F
| and U+007F to U+009F).  When the UTF8String or BMPString encoding
  is used, all character sequences SHOULD be normalized according
  to Unicode normalization form C (NFC) [NFC].
-/
  /-- 4.2.1.4 as replaced by RFC 6818 section 3 (RFC 6818 "Updates: 5280"),
  quoted below: conforming CAs must not encode explicitText as IA5String.
  The RFC 5280 text it replaces forbade VisibleString and BMPString instead;
  RFC 6818 makes both "acceptable but less preferred alternatives". -/
  | explicitTextEncoding
  /- RFC text (verbatim):
  RFC 6818 3:
    An explicitText field includes the textual statement directly in
    the certificate.  The explicitText field is a string with a
    maximum size of 200 characters.  Conforming CAs SHOULD use the
  | UTF8String encoding for explicitText.  VisibleString or BMPString
  | are acceptable but less preferred alternatives.  Conforming CAs
  | MUST NOT encode explicitText as IA5String.  The explicitText string
  | SHOULD NOT include any control characters (e.g., U+0000 to U+001F
  | and U+007F to U+009F).  When the UTF8String or BMPString encoding
    is used, all character sequences SHOULD be normalized according
    to Unicode normalization form C (NFC) [NFC].

  RFC 5280 4.2.1.4:
     Note: While the explicitText has a maximum size of 200 characters,
     some non-conforming CAs exceed this limit.  Therefore, certificate
     users SHOULD gracefully handle explicitText with more than 200
     characters.

  RFC 5280 4.2.1.4:
     DisplayText ::= CHOICE {
          ia5String        IA5String      (SIZE (1..200)),
          visibleString    VisibleString  (SIZE (1..200)),
          bmpString        BMPString      (SIZE (1..200)),
          utf8String       UTF8String     (SIZE (1..200)) }
  -/
  /-- 4.2.1.4: "The explicitText field is a string with a maximum size of
  200 characters"; certificate users "SHOULD gracefully handle explicitText
  with more than 200 characters", so a longer one is a MAY-reject. -/
  | displayTextTooLong
  /- RFC text (verbatim):
  RFC 5280 4.2.1.5:
     Each issuerDomainPolicy named in the policy mappings extension SHOULD
     also be asserted in a certificate policies extension in the same
     certificate.  Policies MUST NOT be mapped either to or from the
     special value anyPolicy (Section 4.2.1.4).
  -/
  /-- 4.2.1.5: policies MUST NOT be mapped to or from anyPolicy. -/
  | policyMappingAnyPolicy
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
     If the subjectAltName extension is present, the sequence MUST contain
     at least one entry.  Unlike the subject field, conforming CAs MUST
     NOT issue certificates with subjectAltNames containing empty
     GeneralName fields.  For example, an rfc822Name is represented as an
     IA5String.  While an empty string is a valid IA5String, such an
     rfc822Name is not permitted by this profile.  The behavior of clients
     that encounter such a certificate when processing a certification
     path is not defined by this profile.

  RFC 5280 4.2.1.7:
     As with Section 4.2.1.6, this extension is used to associate Internet
     style identities with the certificate issuer.  Issuer alternative
     name MUST be encoded as in 4.2.1.6.  Issuer alternative names are not
     processed as part of the certification path validation algorithm in
     Section 6.  (That is, issuer alternative names are not used in name
     chaining and name constraints are not enforced.)
  -/
  /-- 4.2.1.6, 4.2.1.7: alternative names MUST NOT contain empty GeneralName fields. -/
  | altNameEmpty
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
     When the subjectAltName extension contains an iPAddress, the address
     MUST be stored in the octet string in "network byte order", as
     specified in [RFC791].  The least significant bit (LSB) of each octet
     is the LSB of the corresponding byte in the network address.  For IP
     version 4, as specified in [RFC791], the octet string MUST contain
     exactly four octets.  For IP version 6, as specified in
     [RFC2460], the octet string MUST contain exactly sixteen octets.
  -/
  /-- 4.2.1.6: iPAddress is exactly 4 (IPv4) or 16 (IPv6) octets. -/
  | altNameIPAddressLength
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
     When the subjectAltName extension contains a domain name system
     label, the domain name MUST be stored in the dNSName (an IA5String).
     The name MUST be in the "preferred name syntax", as specified by
     Section 3.5 of [RFC1034] and as modified by Section 2.1 of
     [RFC1123].  Note that while uppercase and lowercase letters are
     allowed in domain names, no significance is attached to the case.  In
     addition, while the string " " is a legal domain name, subjectAltName
     extensions with a dNSName of " " MUST NOT be used.  Finally, the use
     of the DNS representation for Internet mail addresses
     (subscriber.example.com instead of subscriber@example.com) MUST NOT
     be used; such identities are to be encoded as rfc822Name.  Rules for
     encoding internationalized domain names are specified in Section 7.2.

  RFC 5280 4.2.1.6:
     Finally, the semantics of subject alternative names that include
     wildcard characters (e.g., as a placeholder for a set of names) are
     not addressed by this specification.  Applications with specific
     requirements MAY use such names, but they must define the semantics.
  -/
  /-- 4.2.1.6: dNSName in preferred name syntax, and not " ". -/
  | altNameDnsSyntax
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
     When the subjectAltName extension contains an Internet mail address,
     the address MUST be stored in the rfc822Name.  The format of an
     rfc822Name is a "Mailbox" as defined in Section 4.1.2 of [RFC2821].
     A Mailbox has the form "Local-part@Domain".  Note that a Mailbox has
     no phrase (such as a common name) before it, has no comment (text
     surrounded in parentheses) after it, and is not surrounded by "<" and
     ">".  Rules for encoding Internet mail addresses that include
     internationalized domain names are specified in Section 7.5.
  -/
  /-- 4.2.1.6: rfc822Name is a Mailbox (RFC 2821 4.1.2). -/
  | altNameRfc822Syntax
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
     When the subjectAltName extension contains a URI, the name MUST be
     stored in the uniformResourceIdentifier (an IA5String).  The name
     MUST NOT be a relative URI, and it MUST follow the URI syntax and
     encoding rules specified in [RFC3986].  The name MUST include both a
     scheme (e.g., "http" or "ftp") and a scheme-specific-part.  URIs that
     include an authority ([RFC3986], Section 3.2) MUST include a fully
     qualified domain name or IP address as the host.  Rules for encoding
     Internationalized Resource Identifiers (IRIs) are specified in
     Section 7.4.
  -/
  /-- 4.2.1.6: URI is an absolute RFC 3986 URI, scheme and scheme-specific part,
  FQDN or IP host when there is an authority. -/
  | altNameUriSyntax
  /- RFC text (verbatim):
  RFC 5280 4.1.2.4:
     Name ::= CHOICE { -- only one possibility for now --
       rdnSequence  RDNSequence }

     RDNSequence ::= SEQUENCE OF RelativeDistinguishedName

     RelativeDistinguishedName ::=
       SET SIZE (1..MAX) OF AttributeTypeAndValue

     AttributeTypeAndValue ::= SEQUENCE {
       type     AttributeType,
       value    AttributeValue }

     AttributeType ::= OBJECT IDENTIFIER

     AttributeValue ::= ANY -- DEFINED BY AttributeType

     DirectoryString ::= CHOICE {
           teletexString           TeletexString (SIZE (1..MAX)),
           printableString         PrintableString (SIZE (1..MAX)),
           universalString         UniversalString (SIZE (1..MAX)),
           utf8String              UTF8String (SIZE (1..MAX)),
           bmpString               BMPString (SIZE (1..MAX)) }

  RFC 5280 4.1.2.4:
     The Name describes a hierarchical name composed of attributes, such
     as country name, and corresponding values, such as US.  The type of
     the component AttributeValue is determined by the AttributeType; in
     general it will be a DirectoryString.

  RFC 5280 4.1.2.4:
     The syntax and associated object identifiers (OIDs) for these
     attribute types are provided in the ASN.1 modules in Appendix A.

  RFC 5280 4.2.1.6:
     When the subjectAltName extension contains a DN in the directoryName,
     the encoding rules are the same as those specified for the issuer
     field in Section 4.1.2.4.  The DN MUST be unique for each subject
     entity certified by the one CA as defined by the issuer field.  A CA
     MAY issue more than one certificate with the same DN to the same
     subject entity.
  -/
  /-- 4.2.1.6 (via 4.1.2.4 and Appendix A.1): attribute values have their
  type's syntax; also in issuer and subject. -/
  | attributeValueSyntax
  /- RFC text (verbatim):
  RFC 5280 4.2.1.8:
     The subject directory attributes extension is used to convey
     identification attributes (e.g., nationality) of the subject.  The
     extension is defined as a sequence of one or more attributes.
     Conforming CAs MUST mark this extension as non-critical.

  RFC 5280 4.1.2.4:
     The Name describes a hierarchical name composed of attributes, such
     as country name, and corresponding values, such as US.  The type of
     the component AttributeValue is determined by the AttributeType; in
     general it will be a DirectoryString.

  RFC 5280 4.1.2.4:
     The syntax and associated object identifiers (OIDs) for these
     attribute types are provided in the ASN.1 modules in Appendix A.
  -/
  /-- 4.2.1.8 and Appendix A.1: AttributeValue is defined by its type,
  including values in the subjectDirectoryAttributes extension. -/
  | directoryAttributeValueSyntax
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     If the DistributionPointName contains a general name of type URI, the
     following semantics MUST be assumed: the URI is a pointer to the
     current CRL for the associated reasons and will be issued by the
     associated cRLIssuer.  When the HTTP or FTP URI scheme is used, the
     URI MUST point to a single DER encoded CRL as specified in
     [RFC2585].  HTTP server implementations accessed via the URI SHOULD
     specify the media type application/pkix-crl in the content-type
     header field of the response.  When the LDAP URI scheme [RFC4516] is
     used, the URI MUST include a <dn> field containing the distinguished
     name of the entry holding the CRL, MUST include a single <attrdesc>
     that contains an appropriate attribute description for the attribute
     that holds the CRL [RFC4523], and SHOULD include a <host>
     (e.g., <ldap://ldap.example.com/cn=example%20CA,dc=example,dc=com?
     certificateRevocationList;binary>).  Omitting the <host> (e.g.,
     <ldap:///cn=CA,dc=example,dc=com?authorityRevocationList;binary>) has
     the effect of relying on whatever a priori knowledge the client might
     have to contact an appropriate server.  When present,
     DistributionPointName SHOULD include at least one LDAP or HTTP URI.

  RFC 5280 4.2.2.1:
     Where the information is available via HTTP or FTP, accessLocation
     MUST be a uniformResourceIdentifier and the URI MUST point to either
     a single DER encoded certificate as specified in [RFC2585] or a
     collection of certificates in a BER or DER encoded "certs-only" CMS
     message as specified in [RFC2797].

  RFC 5280 7.4:
     Internationalized Resource Identifiers (IRIs) are the
     internationalized complement to the Uniform Resource Identifier
     (URI).  IRIs are sequences of characters from Unicode, while URIs are
     sequences of characters from the ASCII character set.  [RFC3987]
     defines a mapping from IRIs to URIs.  While IRIs are not encoded
     directly in any certificate fields or extensions, their mapped URIs
     may be included in certificates and CRLs.  URIs may appear in the
     subjectAltName and issuerAltName extensions, name constraints
     extension, authority information access extension, subject
     information access extension, issuing distribution point extension,
     and CRL distribution points extension.  Each of these extensions uses
     the GeneralName type; URIs are encoded in the
     uniformResourceIdentifier field in GeneralName, which is defined as
     type IA5String.
  -/
  /-- 4.2.1.13 and 4.2.2: a URI distribution point or access location
  contains a URI. LDAP locations may omit the host, unlike SAN URIs. -/
  | locationUriSyntax
  /- RFC text (verbatim):
  RFC 5280 4.2.1.8:
     The subject directory attributes extension is used to convey
     identification attributes (e.g., nationality) of the subject.  The
     extension is defined as a sequence of one or more attributes.
     Conforming CAs MUST mark this extension as non-critical.
  -/
  /-- 4.2.1.8: subject directory attributes MUST be non-critical. -/
  | subjectDirectoryAttributesCritical
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
     The name constraints extension, which MUST be used only in a CA
     certificate, indicates a name space within which all subject names in
     subsequent certificates in a certification path MUST be located.
     Restrictions apply to the subject distinguished name and apply to
     subject alternative names.  Restrictions apply only when the
     specified name form is present.  If no name of the type is in the
     certificate, the certificate is acceptable.
  -/
  /-- 4.2.1.10: name constraints only in a CA certificate. -/
  | nameConstraintsNotCA
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
     Restrictions are defined in terms of permitted or excluded name
     subtrees.  Any name matching a restriction in the excludedSubtrees
     field is invalid regardless of information appearing in the
     permittedSubtrees.  Conforming CAs MUST mark this extension as
     critical and SHOULD NOT impose name constraints on the x400Address,
     ediPartyName, or registeredID name forms.  Conforming CAs MUST NOT
     issue certificates where name constraints is an empty sequence.  That
     is, either the permittedSubtrees field or the excludedSubtrees MUST
     be present.
  -/
  /-- 4.2.1.10: name constraints MUST be critical. -/
  | nameConstraintsNotCritical
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
     Restrictions are defined in terms of permitted or excluded name
     subtrees.  Any name matching a restriction in the excludedSubtrees
     field is invalid regardless of information appearing in the
     permittedSubtrees.  Conforming CAs MUST mark this extension as
     critical and SHOULD NOT impose name constraints on the x400Address,
     ediPartyName, or registeredID name forms.  Conforming CAs MUST NOT
     issue certificates where name constraints is an empty sequence.  That
     is, either the permittedSubtrees field or the excludedSubtrees MUST
     be present.
  -/
  /-- 4.2.1.10: permittedSubtrees or excludedSubtrees MUST be present. -/
  | nameConstraintsEmpty
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
     Within this profile, the minimum and maximum fields are not used with
     any name forms, thus, the minimum MUST be zero, and maximum MUST be
     absent.  However, if an application encounters a critical name
     constraints extension that specifies other values for minimum or
     maximum for a name form that appears in a subsequent certificate, the
     application MUST either process these fields or reject the
     certificate.

  RFC 5280 4.2.1.10:
        GeneralSubtree ::= SEQUENCE {
             base                    GeneralName,
             minimum         [0]     BaseDistance DEFAULT 0,
             maximum         [1]     BaseDistance OPTIONAL }

        BaseDistance ::= INTEGER (0..MAX)
  -/
  /-- 4.2.1.10: minimum MUST be zero. -/
  | subtreeMinimumNonZero
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
     Within this profile, the minimum and maximum fields are not used with
     any name forms, thus, the minimum MUST be zero, and maximum MUST be
     absent.  However, if an application encounters a critical name
     constraints extension that specifies other values for minimum or
     maximum for a name form that appears in a subsequent certificate, the
     application MUST either process these fields or reject the
     certificate.

  RFC 5280 4.2.1.10:
        GeneralSubtree ::= SEQUENCE {
             base                    GeneralName,
             minimum         [0]     BaseDistance DEFAULT 0,
             maximum         [1]     BaseDistance OPTIONAL }

        BaseDistance ::= INTEGER (0..MAX)
  -/
  /-- 4.2.1.10: maximum MUST be absent. -/
  | subtreeMaximumPresent
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
     The syntax of iPAddress MUST be as described in Section 4.2.1.6 with
     the following additions specifically for name constraints.  For IPv4
     addresses, the iPAddress field of GeneralName MUST contain eight (8)
     octets, encoded in the style of RFC 4632 (CIDR) to represent an
     address range [RFC4632].  For IPv6 addresses, the iPAddress field
     MUST contain 32 octets similarly encoded.  For example, a name
     constraint for "class C" subnet 192.0.2.0 is represented as the
     octets C0 00 02 00 FF FF FF 00, representing the CIDR notation
     192.0.2.0/24 (mask 255.255.255.0).
  -/
  /-- 4.2.1.10: an iPAddress constraint is 8 (IPv4) or 32 (IPv6) octets, CIDR style. -/
  | subtreeIPAddressForm
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
     For URIs, the constraint applies to the host part of the name.  The
     constraint MUST be specified as a fully qualified domain name and MAY
     specify a host or a domain.  Examples would be "host.example.com" and
     ".example.com".  When the constraint begins with a period, it MAY be
     expanded with one or more labels.  That is, the constraint
     ".example.com" is satisfied by both host.example.com and
     my.host.example.com.  However, the constraint ".example.com" is not
     satisfied by "example.com".  When the constraint does not begin with
     a period, it specifies a host.  If a constraint is applied to the
     uniformResourceIdentifier name form and a subsequent certificate
     includes a subjectAltName extension with a uniformResourceIdentifier
     that does not include an authority component with a host name
     specified as a fully qualified domain name (e.g., if the URI either
     does not include an authority component or includes an authority
     component in which the host name is specified as an IP address), then
     the application MUST reject the certificate.
  -/
  /-- 4.2.1.10: a URI constraint MUST be a fully qualified domain name (host) or
  a domain (leading period). -/
  | subtreeUriForm
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
     A name constraint for Internet mail addresses MAY specify a
     particular mailbox, all addresses at a particular host, or all
     mailboxes in a domain.  To indicate a particular mailbox, the
     constraint is the complete mail address.  For example,
     "root@example.com" indicates the root mailbox on the host
     "example.com".  To indicate all Internet mail addresses on a
     particular host, the constraint is specified as the host name.  For
     example, the constraint "example.com" is satisfied by any mail
     address at the host "example.com".  To specify any address within a
     domain, the constraint is specified with a leading period (as with
     URIs).  For example, ".example.com" indicates all the Internet mail
     addresses in the domain "example.com", but not Internet mail
     addresses on the host "example.com".

  RFC 9549 2.2:
     This update removes the ability to include constraints for a
     particular mailbox.  This capability was not used, and removing it
     allows name constraints to apply to email addresses in rfc822Name and
     SmtpUTF8Mailbox [RFC8398] within otherName.

  RFC 9549 2.2:
     NEW

     |  A name constraint for Internet mail addresses MAY specify all
     |  addresses at a particular host or all mailboxes in a domain.  To
     |  indicate all Internet mail addresses on a particular host, the
     |  constraint is specified as the host name.  For example, the
     |  constraint "example.com" is satisfied by any mail address at the
     |  host "example.com".  To specify any address within a domain, the
     |  constraint is specified with a leading period (as with URIs).  For
     |  example, ".example.com" indicates all the Internet mail addresses
     |  in the domain "example.com" but not Internet mail addresses on the
     |  host "example.com".

  RFC 5280 4.2.1.10:
     DNS name restrictions are expressed as host.example.com.  Any DNS
     name that can be constructed by simply adding zero or more labels to
     the left-hand side of the name satisfies the name constraint.  For
     example, www.host.example.com would satisfy the constraint but
     host1.example.com would not.

  RFC 9598 6:
     Both rfc822Name and SmtpUTF8Mailbox subject alternative names
     represent the same underlying email address namespace.  Since legacy
     Certification Authorities (CAs) constrained to issue certificates for
     a specific set of domains would lack corresponding UTF-8 constraints,
     [RFC9549] updates, modifies, and extends rfc822Name name constraints
     defined in [RFC5280] to cover SmtpUTF8Mailbox subject alternative
     names.  This ensures that the introduction of SmtpUTF8Mailbox does
     not violate existing name constraints.  Since it is not valid to
     include non-ASCII UTF-8 characters in the Local-part of rfc822Name
     name constraints, and since name constraints that include a Local-
     part are rarely, if at all, used in practice, name constraints
     updated in [RFC9549] allow the forms that represent all addresses at
     a host, or all mailboxes in a domain and deprecates rfc822Name name
     constraints that represent a particular mailbox.  That is, rfc822Name
     constraints with a Local-part SHOULD NOT be used.
  -/
  /-- 4.2.1.10: DNS constraints are DNS names, and mail constraints are
  a complete mailbox, a host, or a domain with a leading period. -/
  | subtreeDnsOrMailForm
  /- RFC text (verbatim):
  RFC 5280 4.2.1.11:
     Conforming CAs MUST NOT issue certificates where policy constraints
     is an empty sequence.  That is, either the inhibitPolicyMapping field
     or the requireExplicitPolicy field MUST be present.  The behavior of
     clients that encounter an empty policy constraints field is not
     addressed in this profile.
  -/
  /-- 4.2.1.11: requireExplicitPolicy or inhibitPolicyMapping MUST be present. -/
  | policyConstraintsEmpty
  /- RFC text (verbatim):
  RFC 5280 4.2.1.11:
     Conforming CAs MUST mark this extension as critical.
  -/
  /-- 4.2.1.11: policy constraints MUST be critical. -/
  | policyConstraintsNotCritical
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     The cRLDistributionPoints extension is a SEQUENCE of
     DistributionPoint.  A DistributionPoint consists of three fields,
     each of which is optional: distributionPoint, reasons, and cRLIssuer.
     While each of these fields is optional, a DistributionPoint MUST NOT
     consist of only the reasons field; either distributionPoint or
     cRLIssuer MUST be present.  If the certificate issuer is not the CRL
     issuer, then the cRLIssuer field MUST be present and contain the Name
     of the CRL issuer.  If the certificate issuer is also the CRL issuer,
     then conforming CAs MUST omit the cRLIssuer field and MUST include
     the distributionPoint field.

  RFC 5280 4.2.1.15:
     The same syntax is used for this extension and the
     cRLDistributionPoints extension, and is described in Section
     4.2.1.13.  The same conventions apply to both extensions.
  -/
  /-- 4.2.1.13, 4.2.1.15: a distribution point MUST NOT consist of only reasons. -/
  | distributionPointOnlyReasons
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     The cRLIssuer identifies the entity that signs and issues the CRL.
     If present, the cRLIssuer MUST only contain the distinguished name
     (DN) from the issuer field of the CRL to which the DistributionPoint
     is pointing.  The encoding of the name in the cRLIssuer field MUST be
     exactly the same as the encoding in issuer field of the CRL.  If the
     cRLIssuer field is included and the DN in that field does not
     correspond to an X.500 or LDAP directory entry where CRL is located,
     then conforming CAs MUST include the distributionPoint field.
  -/
  /-- 4.2.1.13: cRLIssuer MUST only contain a distinguished name. -/
  | crlIssuerNotDirectoryName
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     If the DistributionPointName contains the single value
     nameRelativeToCRLIssuer, the value provides a distinguished name
     fragment.  The fragment is appended to the X.500 distinguished name
     of the CRL issuer to obtain the distribution point name.  If the
     cRLIssuer field in the DistributionPoint is present, then the name
     fragment is appended to the distinguished name that it contains;
     otherwise, the name fragment is appended to the certificate issuer
     distinguished name.  Conforming CAs SHOULD NOT use
     nameRelativeToCRLIssuer to specify distribution point names.  The
     DistributionPointName MUST NOT use the nameRelativeToCRLIssuer
     alternative when cRLIssuer contains more than one distinguished name.
  -/
  /-- 4.2.1.13: nameRelativeToCRLIssuer MUST NOT be used when cRLIssuer holds
  more than one distinguished name. -/
  | relativeNameWithSeveralCrlIssuers
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     If the DistributionPointName contains a general name of type URI, the
     following semantics MUST be assumed: the URI is a pointer to the
     current CRL for the associated reasons and will be issued by the
     associated cRLIssuer.  When the HTTP or FTP URI scheme is used, the
     URI MUST point to a single DER encoded CRL as specified in
     [RFC2585].  HTTP server implementations accessed via the URI SHOULD
     specify the media type application/pkix-crl in the content-type
     header field of the response.  When the LDAP URI scheme [RFC4516] is
     used, the URI MUST include a <dn> field containing the distinguished
     name of the entry holding the CRL, MUST include a single <attrdesc>
     that contains an appropriate attribute description for the attribute
     that holds the CRL [RFC4523], and SHOULD include a <host>
     (e.g., <ldap://ldap.example.com/cn=example%20CA,dc=example,dc=com?
     certificateRevocationList;binary>).  Omitting the <host> (e.g.,
     <ldap:///cn=CA,dc=example,dc=com?authorityRevocationList;binary>) has
     the effect of relying on whatever a priori knowledge the client might
     have to contact an appropriate server.  When present,
     DistributionPointName SHOULD include at least one LDAP or HTTP URI.

  RFC 5280 4.2.1.15:
     The same syntax is used for this extension and the
     cRLDistributionPoints extension, and is described in Section
     4.2.1.13.  The same conventions apply to both extensions.

  RFC 4516 2:
        ldapurl     = scheme COLON SLASH SLASH [host [COLON port]]
                         [SLASH dn [QUESTION [attributes]
                         [QUESTION [scope] [QUESTION [filter]
                         [QUESTION extensions]]]]]
                                        ; <host> and <port> are defined
                                        ;   in Sections 3.2.2 and 3.2.3
                                        ;   of [RFC3986].
                                        ; <filter> is from Section 3 of
                                        ;   [RFC4515], subject to the
                                        ;   provisions of the
                                        ;   "Percent-Encoding" section
                                        ;   below.

        scheme      = "ldap"
  -/
  /-- 4.2.1.13, 4.2.1.15: an LDAP URI (an RFC 4516 URL) in a
  DistributionPointName, by RFC 5280 4.2.1.13, "MUST include a <dn> field
  containing the distinguished name of the entry holding the CRL, MUST
  include a single <attrdesc>". The
  entry holding a CRL is a directory entry, so its DN is not the empty
  string (RFC 4516 3: the empty DN is the default when no <dn> is given;
  RFC 4512 5.1: it names the root DSE, which is not an entry). A single
  attrdesc that contains "an appropriate attribute description for the
  attribute that holds the CRL" (RFC 5280 4.2.1.13) is one
  <attributedescription>: RFC 4516
  lets an attrdesc hold several comma-separated selectors, so only a field
  holding exactly one selector can be read as single, and "1.1" and "*"
  are not attribute descriptions. -/
  | crlLdapUrl
  /- RFC text (verbatim):
  RFC 5280 4.2.2.1:
     Where the information is available via LDAP, the accessLocation
     SHOULD be a uniformResourceIdentifier.  The LDAP URI [RFC4516] MUST
     include a <dn> field containing the distinguished name of the entry
     holding the certificates, MUST include an <attributes> field that
     lists appropriate attribute descriptions for the attributes that hold
     the DER encoded certificates or cross-certificate pairs [RFC4523],
     and SHOULD include a <host> (e.g., <ldap://ldap.example.com/cn=CA,
     dc=example,dc=com?cACertificate;binary,crossCertificatePair;binary>).
     Omitting the <host> (e.g., <ldap:///cn=exampleCA,dc=example,dc=com?
     cACertificate;binary>) has the effect of relying on whatever a priori
     knowledge the client might have to contact an appropriate server.

  RFC 5280 4.2.2.2:
     Where the information is available via LDAP, the accessLocation
     SHOULD be a uniformResourceIdentifier.  The LDAP URI [RFC4516] MUST
     include a <dn> field containing the distinguished name of the entry
     holding the certificates, MUST include an <attributes> field that
     lists appropriate attribute descriptions for the attributes that hold
     the DER encoded certificates or cross-certificate pairs [RFC4523],
     and SHOULD include a <host> (e.g., <ldap://ldap.example.com/cn=CA,
     dc=example,dc=com?cACertificate;binary,crossCertificatePair;binary>).

     Omitting the <host> (e.g., <ldap:///cn=exampleCA,dc=example,dc=com?
     cACertificate;binary>) has the effect of relying on whatever a priori
     knowledge the client might have to contact an appropriate server.

  RFC 4516 2:
        ldapurl     = scheme COLON SLASH SLASH [host [COLON port]]
                         [SLASH dn [QUESTION [attributes]
                         [QUESTION [scope] [QUESTION [filter]
                         [QUESTION extensions]]]]]
                                        ; <host> and <port> are defined
                                        ;   in Sections 3.2.2 and 3.2.3
                                        ;   of [RFC3986].
                                        ; <filter> is from Section 3 of
                                        ;   [RFC4515], subject to the
                                        ;   provisions of the
                                        ;   "Percent-Encoding" section
                                        ;   below.

        scheme      = "ldap"
  -/
  /-- 4.2.2.1, 4.2.2.2: for id-ad-caIssuers and id-ad-caRepository, an LDAP
  URI accessLocation (an RFC 4516 URL), by RFC 5280 4.2.2.1, "MUST include a <dn> field
  containing the distinguished name of the entry holding the certificates,
  MUST include an <attributes> field that lists appropriate attribute
  descriptions"; the DN is not empty (as for `crlLdapUrl`) and every
  listed selector is an <attributedescription> ("1.1" and "*" are not). -/
  | accessLdapUrl
  /- RFC text (verbatim):
  RFC 5280 4.2.1.14:
     Conforming CAs MUST mark this extension as critical.
  -/
  /-- 4.2.1.14: inhibit anyPolicy MUST be critical. -/
  | inhibitAnyPolicyNotCritical
  /- RFC text (verbatim):
  RFC 5280 4.2.1.15:
     The freshest CRL extension identifies how delta CRL information is
     obtained.  The extension MUST be marked as non-critical by conforming
     CAs.  Further discussion of CRL management is contained in Section 5.
  -/
  /-- 4.2.1.15: freshest CRL MUST be non-critical. -/
  | freshestCrlCritical
  /- RFC text (verbatim):
  RFC 5280 4.2.2.1:
     The authority information access extension indicates how to access
     information and services for the issuer of the certificate in which
     the extension appears.  Information and services may include on-line
     validation services and CA policy data.  (The location of CRLs is not
     specified in this extension; that information is provided by the
     cRLDistributionPoints extension.)  This extension may be included in
     end entity or CA certificates.  Conforming CAs MUST mark this
     extension as non-critical.
  -/
  /-- 4.2.2.1: authority information access MUST be non-critical. -/
  | authorityInfoAccessCritical
  /- RFC text (verbatim):
  RFC 5280 4.2.2.2:
     The subject information access extension indicates how to access
     information and services for the subject of the certificate in which
     the extension appears.  When the subject is a CA, information and
     services may include certificate validation services and CA policy
     data.  When the subject is an end entity, the information describes
     the type of services offered and how to access them.  In this case,
     the contents of this extension are defined in the protocol
     specifications for the supported services.  This extension may be
     included in end entity or CA certificates.  Conforming CAs MUST mark
     this extension as non-critical.
  -/
  /-- 4.2.2.2: subject information access MUST be non-critical. -/
  | subjectInfoAccessCritical
  /- RFC text (verbatim):
  RFC 9598 3:
     Due to name constraint compatibility reasons described in Section 6,
     SmtpUTF8Mailbox subjectAltName MUST NOT be used unless the Local-part
     of the email address contains non-ASCII characters.  When the Local-
     part is ASCII, rfc822Name subjectAltName MUST be used instead of
     SmtpUTF8Mailbox.  This is compatible with legacy software that
     supports only rfc822Name (and not SmtpUTF8Mailbox).  The appropriate
     usage of rfc822Name and SmtpUTF8Mailbox is summarized in Table 1
     below.

  RFC 9598 5:
     Comparison of an SmtpUTF8Mailbox and rfc822Name will always fail.
     SmtpUTF8Mailbox values SHALL contain a Local-part that includes one
     or more non-ASCII characters, while rfc822Names only includes ASCII
     characters (including the Local-part).  Thus, an SmtpUTF8Mailbox and
     rfc822Name will never match.
  -/
  /-- RFC 9598 3, 5: an SmtpUTF8Mailbox holds an address whose Local-part
  has a non-ASCII character; with an ASCII Local-part the address is an
  rfc822Name. -/
  | smtpUtf8MailboxAsciiLocalPart
  /- RFC text (verbatim):
  RFC 9598 3:
     SmtpUTF8Mailbox is encoded as UTF8String.  The UTF8String encoding
     MUST NOT contain a Byte Order Mark (BOM) [RFC3629] to aid consistency
     across implementations, particularly for comparison.
  -/
  /-- RFC 9598 3: the UTF8String of an SmtpUTF8Mailbox has no Byte Order
  Mark. -/
  | smtpUtf8MailboxByteOrderMark
  /- RFC text (verbatim):
  RFC 9598 3:
     id-on-SmtpUTF8Mailbox OBJECT IDENTIFIER ::= { id-on 9 }

     SmtpUTF8Mailbox ::= UTF8String (SIZE (1..MAX))
     -- SmtpUTF8Mailbox conforms to Mailbox as specified
     -- in Section 3.3 of RFC 6531. Additionally, all domain
     -- labels included in the SmtpUTF8Mailbox value are
     -- encoded as LDH labels. In particular, domain labels
     -- are not encoded as U-labels and instead are encoded
     -- using their A-label representation.

  RFC 9598 3:
     This document further refines internationalized Mailbox ABNF rules as
     described in [RFC6531] and calls this SmtpUTF8Mailbox.  In
     SmtpUTF8Mailbox, labels that include non-ASCII characters MUST be
     stored in A-label (rather than U-label) form [RFC5890].  This
     restriction reduces complexity for implementations of the
     certification path validation algorithm defined in Section 6 of
     [RFC5280].  In SmtpUTF8Mailbox, domain labels that solely use ASCII
     characters (meaning neither A- nor U-labels) SHALL use NR-LDH
     restrictions as specified by Section 2.3.1 of [RFC5890].  NR-LDH
     stands for "Non-Reserved Letters Digits Hyphen" and is the set of LDH
     labels that do not have "--" characters in the third and forth
     character positions, which excludes "tagged domain names" such as
     A-labels.  To facilitate octet-for-octet comparisons of
     SmtpUTF8Mailbox values, all NR-LDH and A-label labels that constitute
     the domain part SHALL only be encoded with lowercase letters.
     Consistent with the treatment of rfc822Name in [RFC5280],
     SmtpUTF8Mailbox is an envelope Mailbox and has no phrase (such as a
     common name) before it, has no comment (text surrounded in
     parentheses) after it, and is not surrounded by "<" and ">"
     characters.
  -/
  /-- RFC 9598 3: the domain labels of an SmtpUTF8Mailbox are A-labels or
  NR-LDH labels in lowercase letters, so its domain part is ASCII without
  uppercase letters. -/
  | smtpUtf8MailboxDomainForm
  /- RFC text (verbatim):
  RFC 9598 6:
     Certificate Authorities that wish to issue CA certificates with email
     address name constraints MUST use rfc822Name subject alternative
     names only.  These MUST be IDNA2008-conformant names with no mappings
     and with non-ASCII domains encoded in A-labels only.
  -/
  /-- RFC 9598 6: a CA certificate's email address name constraints use
  rfc822Name only, never an SmtpUTF8Mailbox. -/
  | smtpUtf8MailboxConstraint
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
   If the subjectAltName extension is present, the sequence MUST contain
   at least one entry.  Unlike the subject field, conforming CAs MUST
   NOT issue certificates with subjectAltNames containing empty
   GeneralName fields.  For example, an rfc822Name is represented as an
   IA5String.  While an empty string is a valid IA5String, such an
   rfc822Name is not permitted by this profile.  The behavior of clients
   that encounter such a certificate when processing a certification
   path is not defined by this profile.
-/
/-- The general names a rule about empty fields looks at. -/
def GeneralName.Empty : GeneralName → Prop
  | .rfc822Name s | .dNSName s | .uniformResourceIdentifier s | .iPAddress s => s = []
  | .directoryName n => n = []
  | _ => False

/- RFC text (verbatim):
RFC 5280 4.2.1.13:
   If the DistributionPoint omits the reasons field, the CRL MUST
   include revocation information for all reasons.  This profile
   RECOMMENDS against segmenting CRLs by reason code.  When a conforming
   CA includes a cRLDistributionPoints extension in a certificate, it
   MUST include at least one DistributionPoint that points to a CRL that
   covers the certificate for all reasons.

RFC 5280 4.2.1.13:
   ReasonFlags ::= BIT STRING {
        unused                  (0),
        keyCompromise           (1),
        cACompromise            (2),
        affiliationChanged      (3),
        superseded              (4),
        cessationOfOperation    (5),
        certificateHold         (6),
        privilegeWithdrawn      (7),
        aACompromise            (8) }
-/
/-- The reasons ReasonFlags names, bits 1..8 (4.2.1.13). -/
def CoversAllReasons (d : DistributionPoint) : Prop :=
  d.reasons = none ∨ ∃ r, d.reasons = some r ∧ ∀ i, 1 ≤ i → i ≤ 8 → r.getD i false = true

/- No RFC rule: the condition of each CertRule constructor; the RFC text of each rule is above its constructor -/
def Parsed.Violates (p : Parsed) : CertRule → Prop
  | .signatureAlgorithmMismatch =>
    p.cert.signatureAlgorithm.der.encode ≠ p.tbs.signature.der.encode
  | .serialNotPositive => p.tbs.serialNumber ≤ 0
  | .serialTooLong => (intContent p.tbs.serialNumber).length > 20
  | .issuerEmpty => p.tbs.issuer = []
  | .fractionalSeconds =>
    ∃ t ∈ [p.tbs.validity.notBefore, p.tbs.validity.notAfter], t.dateTime.frac ≠ []
  | .emptySubjectWithoutCriticalSan =>
    p.tbs.subject = [] ∧ ¬ ∃ gs, p.Has true (.subjectAltName gs)
  | .caSubjectEmpty => p.isCA ∧ p.tbs.subject = []
  | .crlIssuerSubjectEmpty => p.keyUsageBit bitCrlSign ∧ p.tbs.subject = []
  | .uniqueIdentifierInV1 =>
    (p.tbs.issuerUniqueID.isSome ∨ p.tbs.subjectUniqueID.isSome) ∧ p.tbs.version = 0
  | .uniqueIdentifierOutsideV2V3 =>
    (p.tbs.issuerUniqueID.isSome ∨ p.tbs.subjectUniqueID.isSome) ∧
      p.tbs.version ≠ 1 ∧ p.tbs.version ≠ 2
  | .uniqueIdentifierPresent => p.tbs.issuerUniqueID.isSome ∨ p.tbs.subjectUniqueID.isSome
  | .extensionsNotV3 => p.tbs.extensions.isSome ∧ p.tbs.version ≠ 2
  | .duplicateExtension =>
    ∃ i j : Nat, i < j ∧ ∃ a b : Extension, p.extensions[i]? = some a ∧ p.extensions[j]? = some b ∧ a.extnID = b.extnID
  | .authorityKeyIdentifierCritical => p.CriticalOid oidAuthorityKeyIdentifier
  | .authorityCertIssuerSerialUnpaired =>
    ∃ k i s, p.HasV (.authorityKeyIdentifier k i s) ∧ i.isSome ≠ s.isSome
  | .subjectKeyIdentifierCritical => p.CriticalOid oidSubjectKeyIdentifier
  | .caWithoutSubjectKeyIdentifier => p.isCA ∧ ¬ p.HasOid oidSubjectKeyIdentifier
  | .keyUsageEmpty => p.HasV (.keyUsage []) ∨ ∃ bs, p.HasV (.keyUsage bs) ∧ ∀ b ∈ bs, b = false
  | .keyCertSignWithoutCA => p.keyUsageBit bitKeyCertSign ∧ ¬ p.isCA
  | .certSignerBasicConstraintsNotCritical =>
    p.keyUsageBit bitKeyCertSign ∧ ¬ ∃ pl, p.Has true (.basicConstraints true pl)
  | .pathLenWithoutCertSign =>
    (∃ ca n, p.HasV (.basicConstraints ca (some n))) ∧ ¬ (p.isCA ∧ p.keyUsageBit bitKeyCertSign)
  | .duplicatePolicy =>
    ∃ ps, p.HasV (.certificatePolicies ps) ∧
      ∃ i j : Nat, i < j ∧ ∃ a b : PolicyInformation, ps[i]? = some a ∧ ps[j]? = some b ∧ a.policyIdentifier = b.policyIdentifier
  | .anyPolicyOtherQualifier =>
    ∃ pi qs o q, p.Policy pi ∧ pi.policyIdentifier = oidAnyPolicy ∧ pi.policyQualifiers = some qs ∧
      PolicyQualifier.other o q ∈ qs
  | .cpsPointerNotUri =>
    ∃ pi qs u, p.Policy pi ∧ pi.policyQualifiers = some qs ∧
      PolicyQualifier.cps u ∈ qs ∧ ¬ Uri3986 u.codes
  | .explicitTextEncoding =>
    ∃ pi qs r s, p.Policy pi ∧ pi.policyQualifiers = some qs ∧ PolicyQualifier.userNotice r (some s) ∈ qs ∧
      s.kind = .ia5
  | .displayTextTooLong =>
    ∃ pi qs r s, p.Policy pi ∧ pi.policyQualifiers = some qs ∧ PolicyQualifier.userNotice r (some s) ∈ qs ∧
      ¬ s.SizeIn 1 (some 200)
  | .policyMappingAnyPolicy =>
    ∃ ms, p.HasV (.policyMappings ms) ∧ ∃ m ∈ ms, m.1 = oidAnyPolicy ∨ m.2 = oidAnyPolicy
  | .altNameEmpty => ∃ g, p.AltName g ∧ g.Empty
  | .altNameIPAddressLength => ∃ b, p.AltName (.iPAddress b) ∧ b.length ≠ 4 ∧ b.length ≠ 16
  | .altNameDnsSyntax =>
    ∃ s, p.AltName (.dNSName s) ∧ ¬ ((DnsPreferred s.codes ∧ s.codes ≠ [32]) ∨ DnsWildcard s.codes)
  | .altNameRfc822Syntax => ∃ s, p.AltName (.rfc822Name s) ∧ ¬ Mailbox s.codes
  | .altNameUriSyntax => ∃ s, p.AltName (.uniformResourceIdentifier s) ∧ ¬ Uri5280 s.codes
  | .attributeValueSyntax =>
    (∃ a, p.ATVs a ∧ ¬ AttributeValueOk a.type a.value) ∨
    (∃ n r a, p.AltName (.directoryName n) ∧ r ∈ n ∧ a ∈ r ∧ ¬ AttributeValueOk a.type a.value)
  | .directoryAttributeValueSyntax =>
    ∃ attrs a v, p.HasV (.subjectDirectoryAttributes attrs) ∧ a ∈ attrs ∧
      v ∈ a.values ∧ ¬ AttributeValueOk a.type v
  | .locationUriSyntax =>
    ∃ crit site s, (site = NameSite.distributionPoint ∨ site = .accessLocation) ∧
      p.NameAt crit site (.uniformResourceIdentifier s) ∧ ¬ Uri3986 s.codes
  | .subjectDirectoryAttributesCritical => p.CriticalOid oidSubjectDirectoryAttributes
  | .nameConstraintsNotCA => p.HasOid oidNameConstraints ∧ ¬ p.isCA
  | .nameConstraintsNotCritical =>
    ∃ e ∈ p.extensions, e.extnID = oidNameConstraints ∧ e.critical = false
  | .nameConstraintsEmpty => p.HasV (.nameConstraints none none)
  | .subtreeMinimumNonZero => ∃ t, p.Subtree t ∧ t.minimum ≠ 0
  | .subtreeMaximumPresent => ∃ t, p.Subtree t ∧ t.maximum.isSome
  | .subtreeIPAddressForm =>
    ∃ t b, p.Subtree t ∧ t.base = .iPAddress b ∧
      ¬ ((b.length = 8 ∨ b.length = 32) ∧ PrefixMask (b.drop (b.length / 2)))
  | .subtreeUriForm =>
    ∃ t s, p.Subtree t ∧ t.base = .uniformResourceIdentifier s ∧
      ¬ (DnsSubdomain s.codes ∨ ∃ r, s.codes = 46 :: r ∧ DnsSubdomain r)
  -- A mail constraint is a mailbox, a host or a domain (4.2.1.10). RFC
  -- 9549 2.2 removes the particular mailbox and RFC 9598 6 says such a
  -- constraint "SHOULD NOT be used"; neither is a MUST, so it stays
  -- issuable here. An RFC 9598 application compares only its domain
  -- (`MailWithin9598`); an RFC 5280 one, the whole mailbox (`Rfc822Within`).
  | .subtreeDnsOrMailForm =>
    (∃ t s, p.Subtree t ∧ t.base = .dNSName s ∧ ¬ DnsSubdomain s.codes) ∨
    (∃ t s, p.Subtree t ∧ t.base = .rfc822Name s ∧
      ¬ (Mailbox s.codes ∨ DnsSubdomain s.codes ∨
        ∃ r, s.codes = 46 :: r ∧ DnsSubdomain r))
  | .policyConstraintsEmpty => p.HasV (.policyConstraints none none)
  | .policyConstraintsNotCritical =>
    ∃ e ∈ p.extensions, e.extnID = oidPolicyConstraints ∧ e.critical = false
  | .distributionPointOnlyReasons =>
    ∃ ds d, p.DistPoints ds ∧ d ∈ ds ∧ d.distributionPoint = none ∧ d.cRLIssuer = none
  | .crlIssuerNotDirectoryName =>
    ∃ ds d gs g, p.DistPoints ds ∧ d ∈ ds ∧ d.cRLIssuer = some gs ∧ g ∈ gs ∧
      ¬ ∃ n, g = .directoryName n
  | .relativeNameWithSeveralCrlIssuers =>
    ∃ ds d r gs, p.DistPoints ds ∧ d ∈ ds ∧ d.distributionPoint = some (.nameRelativeToCRLIssuer r) ∧
      d.cRLIssuer = some gs ∧ 1 < (gs.filter (fun g => match g with | .directoryName _ => true | _ => false)).length
  | .crlLdapUrl =>
    ∃ ds d gs s, p.DistPoints ds ∧ d ∈ ds ∧ d.distributionPoint = some (.fullName gs) ∧
      GeneralName.uniformResourceIdentifier s ∈ gs ∧ UsesLdapScheme s.codes ∧
      ¬ ∃ dn sel, LdapUrl s.codes (some dn) (some [sel]) ∧ dn ≠ [] ∧ AttributeDescription sel
  | .accessLdapUrl =>
    ∃ ads a s, (p.HasV (.authorityInfoAccess ads) ∨ p.HasV (.subjectInfoAccess ads)) ∧ a ∈ ads ∧
      (a.accessMethod = oidAdCaIssuers ∨ a.accessMethod = oidAdCaRepository) ∧
      a.accessLocation = .uniformResourceIdentifier s ∧ UsesLdapScheme s.codes ∧
      ¬ ∃ dn sels, LdapUrl s.codes (some dn) (some sels) ∧ dn ≠ [] ∧ ∀ x ∈ sels, AttributeDescription x
  | .inhibitAnyPolicyNotCritical =>
    ∃ e ∈ p.extensions, e.extnID = oidInhibitAnyPolicy ∧ e.critical = false
  | .freshestCrlCritical => p.CriticalOid oidFreshestCrl
  | .authorityInfoAccessCritical => p.CriticalOid oidAuthorityInfoAccess
  | .subjectInfoAccessCritical => p.CriticalOid oidSubjectInfoAccess
  | .smtpUtf8MailboxAsciiLocalPart =>
    ∃ g c lp d, p.AltName g ∧ g.smtpUtf8Mailbox? = some c ∧
      c.codes = lp ++ [64] ++ d ∧ 64 ∉ d ∧ ∀ x ∈ lp, x < 128
  | .smtpUtf8MailboxByteOrderMark =>
    ∃ g c, p.AltName g ∧ g.smtpUtf8Mailbox? = some c ∧ c.codes.take 3 = [0xEF, 0xBB, 0xBF]
  | .smtpUtf8MailboxDomainForm =>
    ∃ g c lp d, p.AltName g ∧ g.smtpUtf8Mailbox? = some c ∧
      c.codes = lp ++ [64] ++ d ∧ 64 ∉ d ∧ ∃ x ∈ d, 128 ≤ x ∨ isUpper x
  | .smtpUtf8MailboxConstraint => ∃ t c, p.Subtree t ∧ t.base.smtpUtf8Mailbox? = some c

/- RFC text (verbatim):
RFC 5280 4.1.2.5:
   CAs conforming to this profile MUST always encode certificate
   validity dates through the year 2049 as UTCTime; certificate validity
   dates in 2050 or later MUST be encoded as GeneralizedTime.
   Conforming applications MUST be able to process validity dates that
   are encoded in either UTCTime or GeneralizedTime.
-/
/-- MUSTs of sections 4.1 and 4.2 that bind only the CA, where the RFC
requires applications to process certificates that break them. A
conforming CA never issues such a certificate; a parser never rejects one
for it. -/
inductive CaOnlyRule where
  /- RFC text (verbatim):
  RFC 5280 4.1.2.5:
     CAs conforming to this profile MUST always encode certificate
     validity dates through the year 2049 as UTCTime; certificate validity
     dates in 2050 or later MUST be encoded as GeneralizedTime.
     Conforming applications MUST be able to process validity dates that
     are encoded in either UTCTime or GeneralizedTime.

  RFC 5280 4.1.2.5.1:
     For the purposes of this profile, UTCTime values MUST be expressed in
     Greenwich Mean Time (Zulu) and MUST include seconds (i.e., times are
     YYMMDDHHMMSSZ), even where the number of seconds is zero.  Conforming
     systems MUST interpret the year field (YY) as follows:

        Where YY is greater than or equal to 50, the year SHALL be
        interpreted as 19YY; and

        Where YY is less than 50, the year SHALL be interpreted as 20YY.
  -/
  /-- 4.1.2.5: "CAs conforming to this profile MUST always encode
  certificate validity dates through the year 2049 as UTCTime; certificate
  validity dates in 2050 or later MUST be encoded as GeneralizedTime.
  Conforming applications MUST be able to process validity dates that are
  encoded in either UTCTime or GeneralizedTime." UTCTime cannot express
  2050 or later (4.1.2.5.1), so only the first half needs a check. -/
  | validityNotUtcBefore2050
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 4.1.2.5:
   CAs conforming to this profile MUST always encode certificate
   validity dates through the year 2049 as UTCTime; certificate validity
   dates in 2050 or later MUST be encoded as GeneralizedTime.
   Conforming applications MUST be able to process validity dates that
   are encoded in either UTCTime or GeneralizedTime.
-/
def Parsed.ViolatesCaOnly (p : Parsed) : CaOnlyRule → Prop
  | .validityNotUtcBefore2050 =>
    ∃ t ∈ [p.tbs.validity.notBefore, p.tbs.validity.notAfter], ∃ d, t = .gen d ∧ d.year ≤ 2049

/- No RFC rule: groups the refusals the RFC allows; each constructor carries its RFC text -/
/-- Forms the RFC lets an application refuse although no MUST forbids them. -/
inductive Choice where
  /- RFC text (verbatim):
  RFC 5280 4.1.2.1:
     Implementations SHOULD be prepared to accept any version certificate.
     At a minimum, conforming implementations MUST recognize version 3
     certificates.

  RFC 5280 4.1.2.1:
     Generation of version 2 certificates is not expected by
     implementations based on this profile.
  -/
  /-- 4.1.2.1: accepting v1 and v2 is a SHOULD; only v3 recognition is
  mandatory. An application may decline these older certificate versions. -/
  | legacyVersion
  /- RFC text (verbatim):
  RFC 5280 4.1:
     Version  ::=  INTEGER  {  v1(0), v2(1), v3(2)  }

  RFC 5280 4.1.2.1:
     Implementations SHOULD be prepared to accept any version certificate.
     At a minimum, conforming implementations MUST recognize version 3
     certificates.
  -/
  /-- 4.1.2.1: "Implementations SHOULD be prepared to accept any version
  certificate"; only v3 MUST be recognized. A version other than v1, v2, v3. -/
  | unknownVersion
  /- RFC text (verbatim):
  RFC 5280 4.1.2.5:
     CAs conforming to this profile MUST always encode certificate
     validity dates through the year 2049 as UTCTime; certificate validity
     dates in 2050 or later MUST be encoded as GeneralizedTime.
     Conforming applications MUST be able to process validity dates that
     are encoded in either UTCTime or GeneralizedTime.

  RFC 5280 4.1.2.5.1:
     For the purposes of this profile, UTCTime values MUST be expressed in
     Greenwich Mean Time (Zulu) and MUST include seconds (i.e., times are
     YYMMDDHHMMSSZ), even where the number of seconds is zero.  Conforming
     systems MUST interpret the year field (YY) as follows:

        Where YY is greater than or equal to 50, the year SHALL be
        interpreted as 19YY; and

        Where YY is less than 50, the year SHALL be interpreted as 20YY.

  RFC 5280 4.1.2.5.2:
     For the purposes of this profile, GeneralizedTime values MUST be
     expressed in Greenwich Mean Time (Zulu) and MUST include seconds
     (i.e., times are YYYYMMDDHHMMSSZ), even where the number of seconds
     is zero.  GeneralizedTime values MUST NOT include fractional seconds.
  -/
  /-- A validity time with second 60 (ISO 8601 leap second). -/
  | leapSecond
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
     Finally, the semantics of subject alternative names that include
     wildcard characters (e.g., as a placeholder for a set of names) are
     not addressed by this specification.  Applications with specific
     requirements MAY use such names, but they must define the semantics.
  -/
  /-- 4.2.1.6: wildcard semantics are left to applications. -/
  | wildcardDnsName
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
     To promote interoperability, this profile RECOMMENDS that policy
     information terms consist of only an OID.  Where an OID alone is
     insufficient, this profile strongly recommends that the use of
     qualifiers be limited to those identified in this section.  When
     qualifiers are used with the special policy anyPolicy, they MUST be
     limited to the qualifiers identified in this section.  Only those
     qualifiers returned as a result of path validation are considered.

  RFC 5280 Appendix A.2:
  -- Implementations that recognize additional policy qualifiers MUST
  -- augment the following definition for PolicyQualifierId

  PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )
  -/
  /-- 4.2.1.4: an unrecognized additional policy qualifier may be refused;
  Appendix A.2 also allows implementations to recognize additional ones. -/
  | otherPolicyQualifier
  /- RFC text (verbatim):
  RFC 5280 4.1:
     Extension  ::=  SEQUENCE  {
          extnID      OBJECT IDENTIFIER,
          critical    BOOLEAN DEFAULT FALSE,
          extnValue   OCTET STRING
                      -- contains the DER encoding of an ASN.1 value
                      -- corresponding to the extension type identified
                      -- by extnID
          }

  RFC 5280 4.2:
     The extensions defined for X.509 v3 certificates provide methods for
     associating additional attributes with users or public keys and for
     managing relationships between CAs.  The X.509 v3 certificate format
     also allows communities to define private extensions to carry
     information unique to those communities.  Each extension in a
     certificate is designated as either critical or non-critical.  A
     certificate-using system MUST reject the certificate if it encounters
     a critical extension it does not recognize or a critical extension
     that contains information that it cannot process.  A non-critical
     extension MAY be ignored if it is not recognized, but MUST be
     processed if it is recognized.  The following sections present
     recommended extensions used within Internet certificates and standard
     locations for information.  Communities may elect to use additional
     extensions; however, caution ought to be exercised in adopting any
     critical extensions in certificates that might prevent use in a
     general context.
  -/
  /-- 4.2: extnValue "contains the DER encoding of an ASN.1 value"; an
  unrecognized extension whose octets are not one DER value. -/
  | opaqueNotDer
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
     Applications conforming to this profile MUST be able to process name
     constraints that are imposed on the directoryName name form and
     SHOULD be able to process name constraints that are imposed on the
     rfc822Name, uniformResourceIdentifier, dNSName, and iPAddress name
     forms.  If a name constraints extension that is marked as critical
     imposes constraints on a particular name form, and an instance of
     that name form appears in the subject field or subjectAltName
     extension of a subsequent certificate, then the application MUST
     either process the constraint or reject the certificate.

  RFC 5280 4.2:
     The extensions defined for X.509 v3 certificates provide methods for
     associating additional attributes with users or public keys and for
     managing relationships between CAs.  The X.509 v3 certificate format
     also allows communities to define private extensions to carry
     information unique to those communities.  Each extension in a
     certificate is designated as either critical or non-critical.  A
     certificate-using system MUST reject the certificate if it encounters
     a critical extension it does not recognize or a critical extension
     that contains information that it cannot process.  A non-critical
     extension MAY be ignored if it is not recognized, but MUST be
     processed if it is recognized.  The following sections present
     recommended extensions used within Internet certificates and standard
     locations for information.  Communities may elect to use additional
     extensions; however, caution ought to be exercised in adopting any
     critical extensions in certificates that might prevent use in a
     general context.
  -/
  /-- 4.2.1.10: a critical name constraints extension holding a constraint
  on a name form the application does not process. Section 4.2.1.10 makes
  rejection mandatory only "if ... an instance of that name form appears in
  the subject field or subjectAltName extension of a subsequent
  certificate" (`NameConstraintsMustReject`); the CA certificate itself may
  be refused, as the general rule of section 4.2 would have it. -/
  | unprocessedNameConstraint
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
     Within this profile, the minimum and maximum fields are not used with
     any name forms, thus, the minimum MUST be zero, and maximum MUST be
     absent.  However, if an application encounters a critical name
     constraints extension that specifies other values for minimum or
     maximum for a name form that appears in a subsequent certificate, the
     application MUST either process these fields or reject the
     certificate.
  -/
  /-- 4.2.1.10: a critical name constraints extension with a minimum other
  than zero or a maximum, which the application does not process. Rejection
  is mandatory only "for a name form that appears in a subsequent
  certificate" (`NameConstraintsMustReject`). -/
  | unprocessedSubtreeBounds
  /- RFC text (verbatim):
RFC 5280 4.1.2.4:
   As noted above, distinguished names are composed of attributes.  This
   specification does not restrict the set of attribute types that may
   appear in names.  However, conforming implementations MUST be
   prepared to receive certificates with issuer names containing the set
   of attribute types defined below.  This specification RECOMMENDS
   support for additional attribute types.

RFC 5280 4.1.2.4:
   Standard sets of attributes have been defined in the X.500 series of
   specifications [X.520].  Implementations of this specification MUST
   be prepared to receive the following standard attribute types in
   issuer and subject (Section 4.1.2.6) names:

RFC 5280 4.1.2.4:
      * country,
      * organization,
      * organizational unit,
      * distinguished name qualifier,
      * state or province name,
      * common name (e.g., "Susan Housley"), and
      * serial number.

RFC 5280 4.1.2.4:
   In addition, implementations of this specification SHOULD be prepared
   to receive the following standard attribute types in issuer and
   subject names:

RFC 5280 4.1.2.4:
      * locality,
      * title,
      * surname,
      * given name,
      * initials,
      * pseudonym, and
      * generation qualifier (e.g., "Jr.", "3rd", or "IV").

RFC 5280 4.1.2.4:
   In addition, implementations of this specification MUST be prepared
   to receive the domainComponent attribute, as defined in [RFC4519].
   The Domain Name System (DNS) provides a hierarchical resource
   labeling system.  This attribute provides a convenient mechanism for
   organizations that wish to use DNs that parallel their DNS names.
   This is not a replacement for the dNSName component of the
   alternative name extensions.  Implementations are not required to
   convert such names into DNS names.  The syntax and associated OID for
   this attribute type are provided in the ASN.1 modules in Appendix A.
   Rules for encoding internationalized domain names for use with the
   domainComponent attribute type are specified in Section 7.3.

RFC 5280 4.1.2.6:
   The subject field is defined as the X.501 type Name.  Implementation
   requirements for this field are those defined for the issuer field
   (Section 4.1.2.4).  Implementations of this specification MUST be
   prepared to receive subject names containing the attribute types
   required for the issuer field.  Implementations of this specification
   SHOULD be prepared to receive subject names containing the
   recommended attribute types for the issuer field.  The syntax and
   associated object identifiers (OIDs) for these attribute types are
   provided in the ASN.1 modules in Appendix A.  Implementations of this
   specification MAY use the comparison rules in Section 7.1 to process
   unfamiliar attribute types (i.e., for name chaining) whose attribute
   values use one of the encoding options from DirectoryString.  Binary
   comparison should be used when unfamiliar attribute types include
   attribute values with encoding options other than those found in
   DirectoryString.  This allows implementations to process certificates
   with unfamiliar attributes in the subject name.
-/
  /-- 4.1.2.4, 4.1.2.6: an issuer or subject attribute of a type outside
  `mustReceiveAttributeTypes`. Receiving the types of the SHOULD list is a
  SHOULD, and support for any other type is RECOMMENDED; neither is a MUST,
  so an application may refuse such a certificate. The recommendation is
  `Recommended.ParserRecommended`. -/
  | unlistedAttributeType
  /- RFC text (verbatim):
RFC 5280 4.1.2.6:
      (c)  TeletexString, BMPString, and UniversalString are included
           for backward compatibility, and SHOULD NOT be used for
           certificates for new subjects.  However, these types MAY be
           used in certificates where the name was previously
           established, including cases in which a new certificate is
           being issued to an existing subject or a certificate is being
           issued to a new subject where the attributes being encoded
           have been previously established in certificates issued to
           other subjects.  Certificate users SHOULD be prepared to
           receive certificates with these types.

RFC 5280 7.1:
   Representation of internationalized names in distinguished names is
   covered in Sections 4.1.2.4, Issuer Name, and 4.1.2.6, Subject Name.
   Standard naming attributes, such as common name, employ the
   DirectoryString type, which supports internationalized names through
   a variety of language encodings.  Conforming implementations MUST
   support UTF8String and PrintableString.  RFC 3280 required only
   binary comparison of attribute values encoded in UTF8String, however,
   this specification requires a more comprehensive handling of
   comparison.  Implementations may encounter certificates and CRLs with
   names encoded using TeletexString, BMPString, or UniversalString, but
   support for these is OPTIONAL.
-/
  /-- 4.1.2.6 (c): an issuer or subject attribute value encoded as
  TeletexString, BMPString or UniversalString. "Certificate users SHOULD be
  prepared to receive certificates with these types", a SHOULD, and
  section 7.1 makes support for them OPTIONAL. The recommendation is
  `Recommended.ParserRecommended`. -/
  | legacyDirectoryString
  deriving DecidableEq, Repr

/- No RFC rule: the condition of each Choice constructor; the RFC text is above each constructor -/
def Parsed.Uses (R : Recognition) (p : Parsed) : Choice → Prop
  | .legacyVersion => p.tbs.version = 0 ∨ p.tbs.version = 1
  | .unknownVersion => p.tbs.version ≠ 0 ∧ p.tbs.version ≠ 1 ∧ p.tbs.version ≠ 2
  | .leapSecond => ∃ t ∈ [p.tbs.validity.notBefore, p.tbs.validity.notAfter], t.dateTime.second = 60
  | .wildcardDnsName => ∃ s, p.AltName (.dNSName s) ∧ DnsWildcard s.codes
  | .otherPolicyQualifier =>
    ∃ pi qs o q, p.Policy pi ∧ pi.policyQualifiers = some qs ∧
      PolicyQualifier.other o q ∈ qs ∧ R.interpretsOtherQualifier o = false
  | .opaqueNotDer => ∃ e, (e, ExtnContent.opaque) ∈ p.pairs ∧ ¬ ∃ d : Node, d.IsDer held ∧ d.encode = e.extnValue
  | .unprocessedNameConstraint => ∃ g, p.NameAt true .constraint g ∧ ¬ R.ProcessesName .constraint g
  | .unprocessedSubtreeBounds =>
    R.processesSubtreeBounds = false ∧
    ∃ pe ex t, p.Has true (.nameConstraints pe ex) ∧
      ((∃ ts, pe = some ts ∧ t ∈ ts) ∨ (∃ ts, ex = some ts ∧ t ∈ ts)) ∧
      (t.minimum ≠ 0 ∨ t.maximum.isSome)
  | .unlistedAttributeType => ∃ a, p.ATVs a ∧ a.type ∉ mustReceiveAttributeTypes
  | .legacyDirectoryString =>
    ∃ (a : ATV) (s : Str), p.ATVs a ∧ a.value = s.der ∧
      (s.kind = .teletex ∨ s.kind = .bmp ∨ s.kind = .universal)

/- RFC text (verbatim):
RFC 5280 4.2:
   The extensions defined for X.509 v3 certificates provide methods for
   associating additional attributes with users or public keys and for
   managing relationships between CAs.  The X.509 v3 certificate format
   also allows communities to define private extensions to carry
   information unique to those communities.  Each extension in a
   certificate is designated as either critical or non-critical.  A
   certificate-using system MUST reject the certificate if it encounters
   a critical extension it does not recognize or a critical extension
   that contains information that it cannot process.  A non-critical
   extension MAY be ignored if it is not recognized, but MUST be
   processed if it is recognized.  The following sections present
   recommended extensions used within Internet certificates and standard
   locations for information.  Communities may elect to use additional
   extensions; however, caution ought to be exercised in adopting any
   critical extensions in certificates that might prevent use in a
   general context.
-/
/-- Section 4.2: "A certificate-using system MUST reject the certificate if
it encounters a critical extension it does not recognize or a critical
extension that contains information that it cannot process." -/
inductive MandatoryReject where
  /- RFC text (verbatim):
  RFC 5280 4.2:
     The extensions defined for X.509 v3 certificates provide methods for
     associating additional attributes with users or public keys and for
     managing relationships between CAs.  The X.509 v3 certificate format
     also allows communities to define private extensions to carry
     information unique to those communities.  Each extension in a
     certificate is designated as either critical or non-critical.  A
     certificate-using system MUST reject the certificate if it encounters
     a critical extension it does not recognize or a critical extension
     that contains information that it cannot process.  A non-critical
     extension MAY be ignored if it is not recognized, but MUST be
     processed if it is recognized.  The following sections present
     recommended extensions used within Internet certificates and standard
     locations for information.  Communities may elect to use additional
     extensions; however, caution ought to be exercised in adopting any
     critical extensions in certificates that might prevent use in a
     general context.
  -/
  /-- A critical extension that is not recognized. -/
  | unrecognizedCritical (oid : Oid)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
     Applications with specific policy requirements are expected to have a
     list of those policies that they will accept and to compare the
     policy OIDs in the certificate to that list.  If this extension is
     critical, the path validation software MUST be able to interpret this
     extension (including the optional qualifier), or MUST reject the
     certificate.

  RFC 5280 4.2.1.4:
     The CPS Pointer qualifier contains a pointer to a Certification
     Practice Statement (CPS) published by the CA.  The pointer is in the
     form of a URI.  Processing requirements for this qualifier are a
     local matter.  No action is mandated by this specification regardless
     of the criticality value asserted for the extension.

  RFC 5280 4.2.1.4:
     User notice is intended for display to a relying party when a
     certificate is used.  Only user notices returned as a result of path
     validation are intended for display to the user.  If a notice is
     duplicated, only one copy need be displayed.  To prevent such
     duplication, this qualifier SHOULD only be present in end entity
     certificates and CA certificates issued to other organizations.
  -/
  /-- A critical certificate policies extension carrying a User Notice or
  other qualifier the implementation does not interpret: "If this extension
  is critical, the path validation software MUST be able to interpret this
  extension (including the optional qualifier), or MUST reject the
  certificate" (4.2.1.4). A CPS Pointer qualifier never makes rejection
  mandatory: "Processing requirements for this qualifier are a local
  matter. No action is mandated by this specification regardless of the
  criticality value asserted for the extension." -/
  | uninterpretableCriticalPolicyQualifier
  /- RFC text (verbatim):
  RFC 5280 4.2:
     The extensions defined for X.509 v3 certificates provide methods for
     associating additional attributes with users or public keys and for
     managing relationships between CAs.  The X.509 v3 certificate format
     also allows communities to define private extensions to carry
     information unique to those communities.  Each extension in a
     certificate is designated as either critical or non-critical.  A
     certificate-using system MUST reject the certificate if it encounters
     a critical extension it does not recognize or a critical extension
     that contains information that it cannot process.  A non-critical
     extension MAY be ignored if it is not recognized, but MUST be
     processed if it is recognized.  The following sections present
     recommended extensions used within Internet certificates and standard
     locations for information.  Communities may elect to use additional
     extensions; however, caution ought to be exercised in adopting any
     critical extensions in certificates that might prevent use in a
     general context.

  RFC 5280 4.2.1.10:
     Applications conforming to this profile MUST be able to process name
     constraints that are imposed on the directoryName name form and
     SHOULD be able to process name constraints that are imposed on the
     rfc822Name, uniformResourceIdentifier, dNSName, and iPAddress name
     forms.  If a name constraints extension that is marked as critical
     imposes constraints on a particular name form, and an instance of
     that name form appears in the subject field or subjectAltName
     extension of a subsequent certificate, then the application MUST
     either process the constraint or reject the certificate.
  -/
  /-- A critical extension holding, at `site`, a general name the
  implementation cannot process (4.2): an alternative name, a distribution
  point fullName or cRLIssuer name (4.2.1.13, 4.2.1.15), an
  authorityCertIssuer name (4.2.1.1), or an access location (4.2.2.1,
  4.2.2.2). A name constraint base is not among them: section 4.2.1.10
  ties that rejection to a subsequent certificate that holds a name of the
  form (`Choice.unprocessedNameConstraint`, `NameConstraintsMustReject`). -/
  | unprocessableCriticalName (site : NameSite)
  /- RFC text (verbatim):
  RFC 5280 4.2:
     The extensions defined for X.509 v3 certificates provide methods for
     associating additional attributes with users or public keys and for
     managing relationships between CAs.  The X.509 v3 certificate format
     also allows communities to define private extensions to carry
     information unique to those communities.  Each extension in a
     certificate is designated as either critical or non-critical.  A
     certificate-using system MUST reject the certificate if it encounters
     a critical extension it does not recognize or a critical extension
     that contains information that it cannot process.  A non-critical
     extension MAY be ignored if it is not recognized, but MUST be
     processed if it is recognized.  The following sections present
     recommended extensions used within Internet certificates and standard
     locations for information.  Communities may elect to use additional
     extensions; however, caution ought to be exercised in adopting any
     critical extensions in certificates that might prevent use in a
     general context.

  RFC 5280 4.2.1.13:
     If the DistributionPointName contains the single value
     nameRelativeToCRLIssuer, the value provides a distinguished name
     fragment.  The fragment is appended to the X.500 distinguished name
     of the CRL issuer to obtain the distribution point name.  If the
     cRLIssuer field in the DistributionPoint is present, then the name
     fragment is appended to the distinguished name that it contains;
     otherwise, the name fragment is appended to the certificate issuer
     distinguished name.  Conforming CAs SHOULD NOT use
     nameRelativeToCRLIssuer to specify distribution point names.  The
     DistributionPointName MUST NOT use the nameRelativeToCRLIssuer
     alternative when cRLIssuer contains more than one distinguished name.
  -/
  /-- A critical cRLDistributionPoints or freshestCRL holding a
  nameRelativeToCRLIssuer the implementation cannot process (4.2). -/
  | unprocessableCriticalRelativeName
  /- RFC text (verbatim):
  RFC 5280 4.2:
     The extensions defined for X.509 v3 certificates provide methods for
     associating additional attributes with users or public keys and for
     managing relationships between CAs.  The X.509 v3 certificate format
     also allows communities to define private extensions to carry
     information unique to those communities.  Each extension in a
     certificate is designated as either critical or non-critical.  A
     certificate-using system MUST reject the certificate if it encounters
     a critical extension it does not recognize or a critical extension
     that contains information that it cannot process.  A non-critical
     extension MAY be ignored if it is not recognized, but MUST be
     processed if it is recognized.  The following sections present
     recommended extensions used within Internet certificates and standard
     locations for information.  Communities may elect to use additional
     extensions; however, caution ought to be exercised in adopting any
     critical extensions in certificates that might prevent use in a
     general context.

  RFC 5280 4.2.2.1:
     Each entry in the sequence AuthorityInfoAccessSyntax describes the
     format and location of additional information provided by the issuer
     of the certificate in which this extension appears.  The type and
     format of the information are specified by the accessMethod field;
     the accessLocation field specifies the location of the information.
     The retrieval mechanism may be implied by the accessMethod or
     specified by accessLocation.
  -/
  /-- A critical authorityInfoAccess or subjectInfoAccess holding an access
  method the implementation cannot process (4.2). -/
  | unprocessableCriticalAccessMethod
  /- RFC text (verbatim):
  RFC 5280 4.2:
     The extensions defined for X.509 v3 certificates provide methods for
     associating additional attributes with users or public keys and for
     managing relationships between CAs.  The X.509 v3 certificate format
     also allows communities to define private extensions to carry
     information unique to those communities.  Each extension in a
     certificate is designated as either critical or non-critical.  A
     certificate-using system MUST reject the certificate if it encounters
     a critical extension it does not recognize or a critical extension
     that contains information that it cannot process.  A non-critical
     extension MAY be ignored if it is not recognized, but MUST be
     processed if it is recognized.  The following sections present
     recommended extensions used within Internet certificates and standard
     locations for information.  Communities may elect to use additional
     extensions; however, caution ought to be exercised in adopting any
     critical extensions in certificates that might prevent use in a
     general context.

  RFC 5280 4.2.1.8:
     The subject directory attributes extension is used to convey
     identification attributes (e.g., nationality) of the subject.  The
     extension is defined as a sequence of one or more attributes.
     Conforming CAs MUST mark this extension as non-critical.
  -/
  /-- A critical subjectDirectoryAttributes holding an attribute type the
  implementation cannot process (4.2). -/
  | unprocessableCriticalDirectoryAttribute
  /- RFC text (verbatim):
  RFC 5280 4.2.1.11:
     Conforming applications MUST be able to process the
     requireExplicitPolicy field and SHOULD be able to process the
     inhibitPolicyMapping field.  Applications that support the
     inhibitPolicyMapping field MUST also implement support for the
     policyMappings extension.  If the policyConstraints extension is
     marked as critical and the inhibitPolicyMapping field is present,
     applications that do not implement support for the
     inhibitPolicyMapping field MUST reject the certificate.
  -/
  /-- "If the policyConstraints extension is marked as critical and the
  inhibitPolicyMapping field is present, applications that do not implement
  support for the inhibitPolicyMapping field MUST reject the certificate"
  (4.2.1.11). -/
  | unsupportedInhibitPolicyMapping
  deriving Repr

/- No RFC rule: the condition of each MandatoryReject constructor; the RFC text is above each constructor -/
def Parsed.Must (R : Recognition) (p : Parsed) : MandatoryReject → Prop
  | .unrecognizedCritical o => ∃ e, (e, ExtnContent.opaque) ∈ p.pairs ∧ e.extnID = o ∧ e.critical = true
  | .uninterpretableCriticalPolicyQualifier =>
    ∃ ps pi qs q, p.Has true (.certificatePolicies ps) ∧ pi ∈ ps ∧ pi.policyQualifiers = some qs ∧ q ∈ qs ∧
      match q with
      -- 4.2.1.4: for the CPS Pointer "No action is mandated by this
      -- specification regardless of the criticality value".
      | .cps _ => False
      | .userNotice _ _ => R.interpretsUserNotice = false
      | .other o _ => R.interpretsOtherQualifier o = false
  | .unprocessableCriticalName site =>
    site ≠ .constraint ∧ ∃ g, p.NameAt true site g ∧ ¬ R.ProcessesName site g
  | .unprocessableCriticalRelativeName =>
    R.processesRelativeCrlName = false ∧
    ∃ ds d r, (p.Has true (.cRLDistributionPoints ds) ∨ p.Has true (.freshestCRL ds)) ∧ d ∈ ds ∧
      d.distributionPoint = some (.nameRelativeToCRLIssuer r)
  | .unprocessableCriticalAccessMethod =>
    ∃ ads a, (p.Has true (.authorityInfoAccess ads) ∨ p.Has true (.subjectInfoAccess ads)) ∧ a ∈ ads ∧
      R.processesAccessMethod a.accessMethod = false
  | .unprocessableCriticalDirectoryAttribute =>
    ∃ as a, p.Has true (.subjectDirectoryAttributes as) ∧ a ∈ as ∧
      R.processesDirectoryAttribute a.type = false
  | .unsupportedInhibitPolicyMapping =>
    R.supportsInhibitPolicyMapping = false ∧ ∃ r n, p.Has true (.policyConstraints r (some n))

/- RFC text (verbatim):
RFC 5280 4.1.2.5.1:
   For the purposes of this profile, UTCTime values MUST be expressed in
   Greenwich Mean Time (Zulu) and MUST include seconds (i.e., times are
   YYMMDDHHMMSSZ), even where the number of seconds is zero.  Conforming
   systems MUST interpret the year field (YY) as follows:

      Where YY is greater than or equal to 50, the year SHALL be
      interpreted as 19YY; and

      Where YY is less than 50, the year SHALL be interpreted as 20YY.

RFC 5280 4.1.2.5.2:
   For the purposes of this profile, GeneralizedTime values MUST be
   expressed in Greenwich Mean Time (Zulu) and MUST include seconds
   (i.e., times are YYYYMMDDHHMMSSZ), even where the number of seconds
   is zero.  GeneralizedTime values MUST NOT include fractional seconds.
-/
/-- The fields of a time in order of significance, the fractional digits
padded with zeros to `n` digits. Both time types are in Greenwich Mean
Time ("Z", 4.1.2.5.1, 4.1.2.5.2), and the decoded year of a UTCTime is
already the year 4.1.2.5.1 assigns to YY (19YY for YY of 50 or more, 20YY
below 50; `utcContent`, `UtcOk`). -/
def DateTime.key (d : DateTime) (n : Nat) : List Nat :=
  [d.year, d.month, d.day, d.hour, d.minute, d.second] ++ d.frac ++ List.replicate (n - d.frac.length) 0

/- No RFC rule: orders two instants; the definitions that compare times carry the RFC text -/
/-- `a` is the same instant as `b` or earlier. -/
def DateTime.Le (a b : DateTime) : Prop :=
  let n := max a.frac.length b.frac.length
  lexLe (a.key n) (b.key n)

/- RFC text (verbatim):
RFC 5280 7.1:
   Conforming implementations MUST use the LDAP StringPrep profile
   (including insignificant space handling), as specified in [RFC4518],
   as the basis for comparison of distinguished name attributes encoded
   in either PrintableString or UTF8String.  Conforming implementations
   MUST support name comparisons using caseIgnoreMatch.  Support for
   attribute types that use other equality matching rules is optional.

RFC 5280 4.2.1.10:
   The syntax and semantics for name constraints for otherName,
   ediPartyName, and registeredID are not defined by this specification,
   however, syntax and semantics for name constraints for other name
   forms may be specified in other documents.
-/
/-- The comparisons that RFC 5280 makes optional, leaves to the
implementation, or does not define. -/
structure NameMatching where
  /- RFC text (verbatim):
  RFC 5280 7.1:
     Representation of internationalized names in distinguished names is
     covered in Sections 4.1.2.4, Issuer Name, and 4.1.2.6, Subject Name.
     Standard naming attributes, such as common name, employ the
     DirectoryString type, which supports internationalized names through
     a variety of language encodings.  Conforming implementations MUST
     support UTF8String and PrintableString.  RFC 3280 required only
     binary comparison of attribute values encoded in UTF8String, however,
     this specification requires a more comprehensive handling of
     comparison.  Implementations may encounter certificates and CRLs with
     names encoded using TeletexString, BMPString, or UniversalString, but
     support for these is OPTIONAL.
  -/
  /-- 7.1: "Implementations may encounter certificates and CRLs with names
  encoded using TeletexString, BMPString, or UniversalString, but support
  for these is OPTIONAL." Whether the implementation compares values of the
  kind. PrintableString and UTF8String are always compared: "Conforming
  implementations MUST support UTF8String and PrintableString." -/
  comparesLegacy : StringKind → Bool
  /- RFC text (verbatim):
  RFC 4518 2.1:
  2.1.  Transcode

     Each non-Unicode string value is transcoded to Unicode.

     PrintableString [X.680] values are transcoded directly to Unicode.

     UniversalString, UTF8String, and bmpString [X.680] values need not be
     transcoded as they are Unicode-based strings (in the case of
     bmpString, a subset of Unicode).

     TeletexString [X.680] values are transcoded to Unicode.  As there is
     no standard for mapping TeletexString values to Unicode, the mapping
     is left a local matter.

     For these and other reasons, use of TeletexString is NOT RECOMMENDED.

     The output is the transcoded string.
  -/
  /-- RFC 4518 2.1: "TeletexString [X.680] values are transcoded to Unicode.
  As there is no standard for mapping TeletexString values to Unicode, the
  mapping is left a local matter." The implementation's mapping, used when
  it compares TeletexString. -/
  teletexToUnicode : Bytes → Option (List Nat)
  /- RFC text (verbatim):
  RFC 5280 7.1:
     Conforming implementations MUST use the LDAP StringPrep profile
     (including insignificant space handling), as specified in [RFC4518],
     as the basis for comparison of distinguished name attributes encoded
     in either PrintableString or UTF8String.  Conforming implementations
     MUST support name comparisons using caseIgnoreMatch.  Support for
     attribute types that use other equality matching rules is optional.

  RFC 5280 4.1.2.6:
     The subject field is defined as the X.501 type Name.  Implementation
     requirements for this field are those defined for the issuer field
     (Section 4.1.2.4).  Implementations of this specification MUST be
     prepared to receive subject names containing the attribute types
     required for the issuer field.  Implementations of this specification
     SHOULD be prepared to receive subject names containing the
     recommended attribute types for the issuer field.  The syntax and
     associated object identifiers (OIDs) for these attribute types are
     provided in the ASN.1 modules in Appendix A.  Implementations of this
     specification MAY use the comparison rules in Section 7.1 to process
     unfamiliar attribute types (i.e., for name chaining) whose attribute
     values use one of the encoding options from DirectoryString.  Binary
     comparison should be used when unfamiliar attribute types include
     attribute values with encoding options other than those found in
     DirectoryString.  This allows implementations to process certificates
     with unfamiliar attributes in the subject name.
  -/
  /-- 7.1: "Support for attribute types that use other equality matching
  rules is optional." The comparison of two values neither of which is a
  DirectoryString kind of string, for attribute types other than
  domainComponent and emailAddress. It is symmetric and transitive. -/
  otherMatch : Oid → Node → Node → Prop
  /- No RFC rule: a property the comparison must have to be a matching rule; no RFC sentence states it -/
  otherSymm : ∀ o v w, otherMatch o v w → otherMatch o w v
  /- No RFC rule: a property the comparison must have to be a matching rule; no RFC sentence states it -/
  otherTrans : ∀ o u v w, otherMatch o u v → otherMatch o v w → otherMatch o u w
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
     The syntax and semantics for name constraints for otherName,
     ediPartyName, and registeredID are not defined by this specification,
     however, syntax and semantics for name constraints for other name
     forms may be specified in other documents.

  RFC 5280 4.2.1.10:
     Restrictions of the form directoryName MUST be applied to the subject
     field in the certificate (when the certificate includes a non-empty
     subject field) and to any names of type directoryName in the
     subjectAltName extension.  Restrictions of the form x400Address MUST
     be applied to any names of type x400Address in the subjectAltName
     extension.
  -/
  /-- Name `g` lies in the subtree of base `c` for the forms whose
  constraint semantics RFC 5280 does not define: "The syntax and semantics
  for name constraints for otherName, ediPartyName, and registeredID are
  not defined by this specification" (4.2.1.10); for x400Address the
  section requires the restrictions be applied but gives no matching rule. -/
  otherWithin : GeneralName → GeneralName → Prop
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
     Within this profile, the minimum and maximum fields are not used with
     any name forms, thus, the minimum MUST be zero, and maximum MUST be
     absent.  However, if an application encounters a critical name
     constraints extension that specifies other values for minimum or
     maximum for a name form that appears in a subsequent certificate, the
     application MUST either process these fields or reject the
     certificate.
  -/
  /-- Name `g` lies in subtree `t` whose minimum is not zero or whose
  maximum is present: "the minimum and maximum fields are not used with any
  name forms" in this profile (4.2.1.10), and their meaning is X.509's. -/
  boundedWithin : GeneralName → GeneralSubtree → Prop

/- RFC text (verbatim):
RFC 4518 2.1:
2.1.  Transcode

   Each non-Unicode string value is transcoded to Unicode.

   PrintableString [X.680] values are transcoded directly to Unicode.

   UniversalString, UTF8String, and bmpString [X.680] values need not be
   transcoded as they are Unicode-based strings (in the case of
   bmpString, a subset of Unicode).

   TeletexString [X.680] values are transcoded to Unicode.  As there is
   no standard for mapping TeletexString values to Unicode, the mapping
   is left a local matter.

   For these and other reasons, use of TeletexString is NOT RECOMMENDED.

   The output is the transcoded string.

RFC 5280 7.1:
   Representation of internationalized names in distinguished names is
   covered in Sections 4.1.2.4, Issuer Name, and 4.1.2.6, Subject Name.
   Standard naming attributes, such as common name, employ the
   DirectoryString type, which supports internationalized names through
   a variety of language encodings.  Conforming implementations MUST
   support UTF8String and PrintableString.  RFC 3280 required only
   binary comparison of attribute values encoded in UTF8String, however,
   this specification requires a more comprehensive handling of
   comparison.  Implementations may encounter certificates and CRLs with
   names encoded using TeletexString, BMPString, or UniversalString, but
   support for these is OPTIONAL.
-/
/-- RFC 4518 2.1, Transcode: the Unicode code points of a string value.
"PrintableString values are transcoded directly to Unicode. UniversalString,
UTF8String, and bmpString values need not be transcoded as they are
Unicode-based strings". `none` when the content is not in the type's
repertoire (`Asn1Spec.StringContent`), when the implementation does not
compare the kind (7.1), and for the kinds that are not DirectoryString. -/
def NameMatching.Transcodes (M : NameMatching) (s : Str) (a : List Nat) : Prop :=
  match s.kind with
  | .printable => Asn1Spec.StringContent .printable s.content a
  | .utf8 => Asn1Spec.StringContent .utf8 s.content a
  | .universal => M.comparesLegacy .universal = true ∧ Asn1Spec.StringContent .universal s.content a
  | .bmp => M.comparesLegacy .bmp = true ∧ Asn1Spec.StringContent .bmp s.content a
  | .teletex => M.comparesLegacy .teletex = true ∧ M.teletexToUnicode s.content = some a
  | _ => False

/- RFC text (verbatim):
RFC 5280 7.1:
   Before comparing names using the caseIgnoreMatch matching rule,
   conforming implementations MUST perform the six-step string
   preparation algorithm described in [RFC4518] for each attribute of
   type DirectoryString, with the following clarifications:

      *  In step 2, Map, the mapping shall include case folding as
         specified in Appendix B.2 of [RFC3454].

      *  In step 6, Insignificant Character Removal, perform white space
         compression as specified in Section 2.6.1, Insignificant Space
         Handling, of [RFC4518].

   When performing the string preparation algorithm, attributes MUST be
   treated as stored values.

RFC 4518 2:
   Failure in any step causes the assertion to evaluate to Undefined.
-/
/-- caseIgnoreMatch on two string values (7.1): "Before comparing names
using the caseIgnoreMatch matching rule, conforming implementations MUST
perform the six-step string preparation algorithm described in [RFC4518] for
each attribute of type DirectoryString, with the following clarifications:
In step 2, Map, the mapping shall include case folding as specified in
Appendix B.2 of [RFC3454]. In step 6, Insignificant Character Removal,
perform white space compression as specified in Section 2.6.1 ... When
performing the string preparation algorithm, attributes MUST be treated as
stored values." The preparation and its tables are `Charsets.prepare` with
`Charsets.Profile.caseIgnore`; the values match when both prepare, to the
same string (`Charsets.Match`). A value that fails a step matches nothing,
itself included: RFC 4518 2 makes such an assertion Undefined. -/
def NameMatching.stringMatch (M : NameMatching) (s t : Str) : Prop :=
  ∃ a b, M.Transcodes s a ∧ M.Transcodes t b ∧ Charsets.Match .caseIgnore a b

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
   Name ::= CHOICE { -- only one possibility for now --
     rdnSequence  RDNSequence }

   RDNSequence ::= SEQUENCE OF RelativeDistinguishedName

   RelativeDistinguishedName ::=
     SET SIZE (1..MAX) OF AttributeTypeAndValue

   AttributeTypeAndValue ::= SEQUENCE {
     type     AttributeType,
     value    AttributeValue }

   AttributeType ::= OBJECT IDENTIFIER

   AttributeValue ::= ANY -- DEFINED BY AttributeType

   DirectoryString ::= CHOICE {
         teletexString           TeletexString (SIZE (1..MAX)),
         printableString         PrintableString (SIZE (1..MAX)),
         universalString         UniversalString (SIZE (1..MAX)),
         utf8String              UTF8String (SIZE (1..MAX)),
         bmpString               BMPString (SIZE (1..MAX)) }
-/
/-- A DER value that is a string of one of the DirectoryString kinds. -/
def IsDirectoryStringValue (v : Node) : Prop := ∃ s : Str, v = s.der ∧ isDirectoryString s.kind

/- RFC text (verbatim):
RFC 5280 7.1:
   Conforming implementations MUST use the LDAP StringPrep profile
   (including insignificant space handling), as specified in [RFC4518],
   as the basis for comparison of distinguished name attributes encoded
   in either PrintableString or UTF8String.  Conforming implementations
   MUST support name comparisons using caseIgnoreMatch.  Support for
   attribute types that use other equality matching rules is optional.

RFC 5280 7.1:
   Comparisons of domainComponent attributes MUST be performed as
   specified in Section 7.3.

RFC 5280 7.3:
   Conforming implementations shall perform a case-insensitive exact
   match when comparing domainComponent attributes in distinguished
   names, as described in Section 7.2.

RFC 5280 4.1.2.6:
   Legacy implementations exist where an electronic mail address is
   embedded in the subject distinguished name as an emailAddress
   attribute [RFC2985].  The attribute value for emailAddress is of type
   IA5String to permit inclusion of the character '@', which is not part
   of the PrintableString character set.  emailAddress attribute values
   are not case-sensitive (e.g., "subscriber@example.com" is the same as
   "SUBSCRIBER@EXAMPLE.COM").

RFC 5280 4.1.2.6:
   The subject field is defined as the X.501 type Name.  Implementation
   requirements for this field are those defined for the issuer field
   (Section 4.1.2.4).  Implementations of this specification MUST be
   prepared to receive subject names containing the attribute types
   required for the issuer field.  Implementations of this specification
   SHOULD be prepared to receive subject names containing the
   recommended attribute types for the issuer field.  The syntax and
   associated object identifiers (OIDs) for these attribute types are
   provided in the ASN.1 modules in Appendix A.  Implementations of this
   specification MAY use the comparison rules in Section 7.1 to process
   unfamiliar attribute types (i.e., for name chaining) whose attribute
   values use one of the encoding options from DirectoryString.  Binary
   comparison should be used when unfamiliar attribute types include
   attribute values with encoding options other than those found in
   DirectoryString.  This allows implementations to process certificates
   with unfamiliar attributes in the subject name.
-/
/-- Two attribute values of type `o` match (7.1): "the values of the
attributes are an exact match after processing with the string preparation
algorithm."
* domainComponent: "Comparisons of domainComponent attributes MUST be
  performed as specified in Section 7.3" (7.1), "a case-insensitive exact
  match" (7.3). emailAddress: its values "are not case-sensitive" (4.1.2.6),
  local part included, unlike rfc822Name (7.5). Both are IA5String.
* A value encoded as PrintableString, UTF8String, TeletexString, BMPString
  or UniversalString: `stringMatch`. "Conforming implementations MUST use the
  LDAP StringPrep profile (including insignificant space handling), as
  specified in [RFC4518], as the basis for comparison of distinguished name
  attributes encoded in either PrintableString or UTF8String." The two
  values may use different kinds; they are compared after transcoding.
* Any other pair: the implementation's `otherMatch`. -/
def NameMatching.valueMatch (M : NameMatching) (o : Oid) (v w : Node) : Prop :=
  if o = oidDomainComponent ∨ o = oidEmailAddress then
    ∃ a b : Bytes, v = Str.der ⟨.ia5, a⟩ ∧ w = Str.der ⟨.ia5, b⟩ ∧ CiEq a.codes b.codes
  else if IsDirectoryStringValue v ∨ IsDirectoryStringValue w then
    ∃ s t : Str, v = s.der ∧ w = t.der ∧ M.stringMatch s t
  else M.otherMatch o v w

/-- Matching of attribute values is symmetric. -/
theorem NameMatching.valueMatch_symm (M : NameMatching) (o : Oid) (v w : Node)
    (h : M.valueMatch o v w) : M.valueMatch o w v := by
  unfold NameMatching.valueMatch at h ⊢
  by_cases ho : o = oidDomainComponent ∨ o = oidEmailAddress
  · simp only [ho, ↓reduceIte] at h ⊢
    obtain ⟨a, b, hv, hw, hab⟩ := h
    exact ⟨b, a, hw, hv, hab.symm⟩
  · have hswap : (IsDirectoryStringValue w ∨ IsDirectoryStringValue v) ↔
        (IsDirectoryStringValue v ∨ IsDirectoryStringValue w) := Or.comm
    simp only [ho, ↓reduceIte, hswap] at h ⊢
    by_cases hd : IsDirectoryStringValue v ∨ IsDirectoryStringValue w
    · simp only [hd, ↓reduceIte] at h ⊢
      obtain ⟨s, t, hv, hw, a, b, ha, hb, hm⟩ := h
      exact ⟨t, s, hw, hv, b, a, hb, ha, hm.symm⟩
    · simp only [hd, ↓reduceIte] at h ⊢
      exact M.otherSymm o v w h

/-- A string value has one kind and one content. -/
theorem Str.der_injective {s t : Str} (h : s.der = t.der) : s = t := by
  obtain ⟨k, c⟩ := s
  obtain ⟨k', c'⟩ := t
  unfold Str.der Tag.univ at h
  injection h with htag hcontent
  injection htag with _ hnum
  have hk : k = k' := by
    cases k <;> cases k' <;> first | rfl | (simp [Asn1Spec.StringKind.tagNumber] at hnum)
  subst hk
  subst hcontent
  rfl

/-- Only the DirectoryString kinds transcode. -/
theorem NameMatching.transcode_kind (M : NameMatching) {s : Str} {a : List Nat}
    (h : M.Transcodes s a) : isDirectoryString s.kind := by
  unfold NameMatching.Transcodes at h
  cases hk : s.kind <;> simp only [hk] at h <;> simp [isDirectoryString]

/-- A string value transcodes to one string. -/
theorem NameMatching.transcodes_unique (M : NameMatching) {s : Str} {a b : List Nat}
    (ha : M.Transcodes s a) (hb : M.Transcodes s b) : a = b := by
  unfold NameMatching.Transcodes at ha hb
  cases hk : s.kind <;> simp only [hk] at ha hb
  · exact Asn1Spec.stringContent_unique ha hb
  · exact Asn1Spec.stringContent_unique ha hb
  · exact Option.some.inj (ha.2.symm.trans hb.2)
  · exact Asn1Spec.stringContent_unique ha.2 hb.2
  · exact Asn1Spec.stringContent_unique ha.2 hb.2

/-- Matching of attribute values is transitive. -/
theorem NameMatching.valueMatch_trans (M : NameMatching) (o : Oid) (u v w : Node)
    (huv : M.valueMatch o u v) (hvw : M.valueMatch o v w) : M.valueMatch o u w := by
  unfold NameMatching.valueMatch at huv hvw ⊢
  by_cases ho : o = oidDomainComponent ∨ o = oidEmailAddress
  · simp only [ho, ↓reduceIte] at huv hvw ⊢
    obtain ⟨a, b, hu, hv, hab⟩ := huv
    obtain ⟨b', c, hv', hw, hbc⟩ := hvw
    have hb : b = b' := by
      have := Str.der_injective (hv.symm.trans hv')
      injection this
    subst hb
    exact ⟨a, c, hu, hw, hab.trans hbc⟩
  · simp only [ho, ↓reduceIte] at huv hvw ⊢
    have strings : ∀ {x y : Node}, (∃ s t : Str, x = s.der ∧ y = t.der ∧ M.stringMatch s t) →
        IsDirectoryStringValue x ∧ IsDirectoryStringValue y := by
      rintro x y ⟨s, t, hx, hy, a, b, ha, hb, _⟩
      exact ⟨⟨s, hx, M.transcode_kind ha⟩, ⟨t, hy, M.transcode_kind hb⟩⟩
    by_cases hd : IsDirectoryStringValue u ∨ IsDirectoryStringValue v
    · simp only [hd, ↓reduceIte] at huv
      have hdv := (strings huv).2
      have hdu := (strings huv).1
      simp only [hdv, true_or, ↓reduceIte] at hvw
      simp only [hdu, true_or, ↓reduceIte]
      obtain ⟨s, t, hu, hv, a, b, ha, hb, hab⟩ := huv
      obtain ⟨t', r, hv', hw, b', c, hb', hc, hbc⟩ := hvw
      have ht : t = t' := Str.der_injective (hv.symm.trans hv')
      subst ht
      have hbb := M.transcodes_unique hb hb'
      subst hbb
      exact ⟨s, r, hu, hw, a, c, ha, hc, hab.trans hbc⟩
    · simp only [hd, ↓reduceIte] at huv
      have hnu : ¬ IsDirectoryStringValue u := fun h => hd (.inl h)
      have hnv : ¬ IsDirectoryStringValue v := fun h => hd (.inr h)
      by_cases hdw : IsDirectoryStringValue w
      · simp only [hdw, or_true, ↓reduceIte] at hvw
        exact absurd (strings hvw).1 hnv
      · simp only [hnv, hdw, or_self, ↓reduceIte] at hvw
        simp only [hnu, hdw, or_self, ↓reduceIte]
        exact M.otherTrans o u v w huv hvw

/- RFC text (verbatim):
RFC 5280 7.1:
   Two naming attributes match if the attribute types are the same and
   the values of the attributes are an exact match after processing with
   the string preparation algorithm.  Two relative distinguished names
   RDN1 and RDN2 match if they have the same number of naming attributes
   and for each naming attribute in RDN1 there is a matching naming
   attribute in RDN2.  Two distinguished names DN1 and DN2 match if they
   have the same number of RDNs, for each RDN in DN1 there is a matching
   RDN in DN2, and the matching RDNs appear in the same order in both
   DNs.  A distinguished name DN1 is within the subtree defined by the
   distinguished name DN2 if DN1 contains at least as many RDNs as DN2,
   and DN1 and DN2 are a match when trailing RDNs in DN1 are ignored.
-/
/-- 7.1: "Two naming attributes match if the attribute types are the same
and the values of the attributes are an exact match after processing with
the string preparation algorithm." -/
def AtvMatch (M : NameMatching) (a b : ATV) : Prop := a.type = b.type ∧ M.valueMatch a.type a.value b.value

/- RFC text (verbatim):
RFC 5280 7.1:
   Two naming attributes match if the attribute types are the same and
   the values of the attributes are an exact match after processing with
   the string preparation algorithm.  Two relative distinguished names
   RDN1 and RDN2 match if they have the same number of naming attributes
   and for each naming attribute in RDN1 there is a matching naming
   attribute in RDN2.  Two distinguished names DN1 and DN2 match if they
   have the same number of RDNs, for each RDN in DN1 there is a matching
   RDN in DN2, and the matching RDNs appear in the same order in both
   DNs.  A distinguished name DN1 is within the subtree defined by the
   distinguished name DN2 if DN1 contains at least as many RDNs as DN2,
   and DN1 and DN2 are a match when trailing RDNs in DN1 are ignored.
-/
/-- 7.1: "Two relative distinguished names RDN1 and RDN2 match if they have
the same number of naming attributes and for each naming attribute in RDN1
there is a matching naming attribute in RDN2." -/
def RdnMatch (M : NameMatching) (r1 r2 : RDN) : Prop :=
  r1.length = r2.length ∧ ∀ a ∈ r1, ∃ b ∈ r2, AtvMatch M a b

/- RFC text (verbatim):
RFC 5280 7.1:
   Two naming attributes match if the attribute types are the same and
   the values of the attributes are an exact match after processing with
   the string preparation algorithm.  Two relative distinguished names
   RDN1 and RDN2 match if they have the same number of naming attributes
   and for each naming attribute in RDN1 there is a matching naming
   attribute in RDN2.  Two distinguished names DN1 and DN2 match if they
   have the same number of RDNs, for each RDN in DN1 there is a matching
   RDN in DN2, and the matching RDNs appear in the same order in both
   DNs.  A distinguished name DN1 is within the subtree defined by the
   distinguished name DN2 if DN1 contains at least as many RDNs as DN2,
   and DN1 and DN2 are a match when trailing RDNs in DN1 are ignored.
-/
/-- 7.1: "Two distinguished names DN1 and DN2 match if they have the same
number of RDNs, for each RDN in DN1 there is a matching RDN in DN2, and the
matching RDNs appear in the same order in both DNs." -/
def DnMatch (M : NameMatching) (n1 n2 : DName) : Prop :=
  n1.length = n2.length ∧ ∀ i, i < n1.length → RdnMatch M (n1.getD i []) (n2.getD i [])

/-! ### Rules only the issuer can check -/

/- RFC text (verbatim):
RFC 5280 4.2.2.1:
   Where the information is available via LDAP, the accessLocation
   SHOULD be a uniformResourceIdentifier.  The LDAP URI [RFC4516] MUST
   include a <dn> field containing the distinguished name of the entry
   holding the certificates, MUST include an <attributes> field that
   lists appropriate attribute descriptions for the attributes that hold
   the DER encoded certificates or cross-certificate pairs [RFC4523],
   and SHOULD include a <host> (e.g., <ldap://ldap.example.com/cn=CA,
   dc=example,dc=com?cACertificate;binary,crossCertificatePair;binary>).
   Omitting the <host> (e.g., <ldap:///cn=exampleCA,dc=example,dc=com?
   cACertificate;binary>) has the effect of relying on whatever a priori
   knowledge the client might have to contact an appropriate server.

RFC 5280 4.2.2.1:
   Where the information is available via HTTP or FTP, accessLocation
   MUST be a uniformResourceIdentifier and the URI MUST point to either
   a single DER encoded certificate as specified in [RFC2585] or a
   collection of certificates in a BER or DER encoded "certs-only" CMS
   message as specified in [RFC2797].

RFC 5280 4.2.2.2:
   The id-ad-timeStamping OID is used when the subject offers
   timestamping services using the Time Stamp Protocol defined in
   [RFC3161].  Where the timestamping services are available via HTTP or
   FTP, accessLocation MUST be a uniformResourceIdentifier.  Where the
   timestamping services are available via electronic mail,
   accessLocation MUST be an rfc822Name.  Where timestamping services
   are available using TCP/IP, the dNSName or iPAddress name forms may
   be used.  The semantics of other name forms of accessLocation (when
   accessMethod is id-ad-timeStamping) are not defined by this
   specification.
-/
/-- The transport behind an access location (4.2.2.1, 4.2.2.2). -/
inductive AccessTransport where
  /- No RFC rule: names a transport in the paragraphs quoted above the inductive -/
  | http
  /- No RFC rule: names a transport in the paragraphs quoted above the inductive -/
  | ftp
  /- No RFC rule: names a transport in the paragraphs quoted above the inductive -/
  | ldap
  /- No RFC rule: names a transport in the paragraphs quoted above the inductive -/
  | email
  /- No RFC rule: names a transport in the paragraphs quoted above the inductive -/
  | other
  deriving DecidableEq, Repr

/- No RFC rule: an identifier for an entity -/
/-- An entity is independent of its names and keys: one entity can have
several certificates, names and keys (4.1.2.2, 4.1.2.6, 4.2.1.1). -/
abbrev Entity := Nat

/- No RFC rule: pairs the extensions of an issued certificate with their decoded contents -/
/-- Issuance history includes certificates with malformed extension
values. Every value that decodes to a section 4.2 type has that exact
decoded content; other values remain opaque. A malformed extension cannot
erase the certificate's serial number or names from the history. -/
def HistoryContentsMatch : List Extension → List ExtnContent → Prop
  | [], [] => True
  | e :: es, k :: ks =>
    (if ∃ v, ExtDecodes e.extnID e.extnValue v then
      ∃ v, k = .known v ∧ ExtDecodes e.extnID e.extnValue v
    else k = .opaque) ∧ HistoryContentsMatch es ks
  | _, _ => False

/- No RFC rule: a record of one issued certificate -/
/-- An issued certificate and the real entities and signing key to which
it belongs. These are observations about issuance, not assertions that the
certificate conforms to the profile. -/
structure IssuedCertificate where
  parsed : Parsed
  decoded : parsed.cert.Syntax ∧ HistoryContentsMatch parsed.extensions parsed.contents
  issuer : Entity
  subject : Entity
  signingKey : SubjectPublicKeyInfo
  issuedAt : DateTime
  issuedAtValid : issuedAt.Valid

/- No RFC rule: a record of one issued CRL -/
/-- The decoded facts about a CRL needed by sections 4.1.2.6 and 4.2.1.13.
The external CRL decoder supplies these projections of `encoding`; they
must describe that same CRL, not independently chosen properties. Its
signature and complete ASN.1 syntax are section 5, stated in
`X509CrlSpec` (which imports this file). -/
structure IssuedCrl where
  encoding : Bytes
  issuer : Entity
  issuerName : DName
  signingKey : SubjectPublicKeyInfo
  reasons : Nat → Prop
  covers : Certificate → Prop

/- RFC text (verbatim):
RFC 5280 4.2.1.13:
   If the DistributionPointName contains a general name of type URI, the
   following semantics MUST be assumed: the URI is a pointer to the
   current CRL for the associated reasons and will be issued by the
   associated cRLIssuer.  When the HTTP or FTP URI scheme is used, the
   URI MUST point to a single DER encoded CRL as specified in
   [RFC2585].  HTTP server implementations accessed via the URI SHOULD
   specify the media type application/pkix-crl in the content-type
   header field of the response.  When the LDAP URI scheme [RFC4516] is
   used, the URI MUST include a <dn> field containing the distinguished
   name of the entry holding the CRL, MUST include a single <attrdesc>
   that contains an appropriate attribute description for the attribute
   that holds the CRL [RFC4523], and SHOULD include a <host>
   (e.g., <ldap://ldap.example.com/cn=example%20CA,dc=example,dc=com?
   certificateRevocationList;binary>).  Omitting the <host> (e.g.,
   <ldap:///cn=CA,dc=example,dc=com?authorityRevocationList;binary>) has
   the effect of relying on whatever a priori knowledge the client might
   have to contact an appropriate server.  When present,
   DistributionPointName SHOULD include at least one LDAP or HTTP URI.

RFC 5280 4.2.2.1:
   Where the information is available via HTTP or FTP, accessLocation
   MUST be a uniformResourceIdentifier and the URI MUST point to either
   a single DER encoded certificate as specified in [RFC2585] or a
   collection of certificates in a BER or DER encoded "certs-only" CMS
   message as specified in [RFC2797].
-/
/-- A resource's decoded format. The retrieval observations below refer to
actual resources; these constructors distinguish the formats required by
4.2.1.13 and 4.2.2 from other content. -/
inductive RetrievedResource where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     If the DistributionPointName contains a general name of type URI, the
     following semantics MUST be assumed: the URI is a pointer to the
     current CRL for the associated reasons and will be issued by the
     associated cRLIssuer.  When the HTTP or FTP URI scheme is used, the
     URI MUST point to a single DER encoded CRL as specified in
     [RFC2585].  HTTP server implementations accessed via the URI SHOULD
     specify the media type application/pkix-crl in the content-type
     header field of the response.  When the LDAP URI scheme [RFC4516] is
     used, the URI MUST include a <dn> field containing the distinguished
     name of the entry holding the CRL, MUST include a single <attrdesc>
     that contains an appropriate attribute description for the attribute
     that holds the CRL [RFC4523], and SHOULD include a <host>
     (e.g., <ldap://ldap.example.com/cn=example%20CA,dc=example,dc=com?
     certificateRevocationList;binary>).  Omitting the <host> (e.g.,
     <ldap:///cn=CA,dc=example,dc=com?authorityRevocationList;binary>) has
     the effect of relying on whatever a priori knowledge the client might
     have to contact an appropriate server.  When present,
     DistributionPointName SHOULD include at least one LDAP or HTTP URI.
  -/
  | derCrl (crl : IssuedCrl)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     If the distributionPoint field contains a directoryName, the entry
     for that directoryName contains the current CRL for the associated
     reasons and the CRL is issued by the associated cRLIssuer.  The CRL
     may be stored in either the certificateRevocationList or
     authorityRevocationList attribute.  The CRL is to be obtained by the
     application from whatever directory server is locally configured.
     The protocol the application uses to access the directory (e.g., DAP
     or LDAP) is a local matter.
  -/
  | decodedCrl (crl : IssuedCrl)
  /- RFC text (verbatim):
  RFC 5280 4.2.2.1:
     Where the information is available via HTTP or FTP, accessLocation
     MUST be a uniformResourceIdentifier and the URI MUST point to either
     a single DER encoded certificate as specified in [RFC2585] or a
     collection of certificates in a BER or DER encoded "certs-only" CMS
     message as specified in [RFC2797].
  -/
  | derCertificate (certificate : Certificate)
  /- RFC text (verbatim):
  RFC 5280 4.2.2.1:
     Where the information is available via HTTP or FTP, accessLocation
     MUST be a uniformResourceIdentifier and the URI MUST point to either
     a single DER encoded certificate as specified in [RFC2585] or a
     collection of certificates in a BER or DER encoded "certs-only" CMS
     message as specified in [RFC2797].
  -/
  | certsOnlyCms (certificates : List Certificate)
  /- No RFC rule: any other content -/
  | other (content : Bytes)

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
   When the subjectAltName extension contains an Internet mail address,
   the address MUST be stored in the rfc822Name.  The format of an
   rfc822Name is a "Mailbox" as defined in Section 4.1.2 of [RFC2821].
   A Mailbox has the form "Local-part@Domain".  Note that a Mailbox has
   no phrase (such as a common name) before it, has no comment (text
   surrounded in parentheses) after it, and is not surrounded by "<" and
   ">".  Rules for encoding Internet mail addresses that include
   internationalized domain names are specified in Section 7.5.

RFC 5280 4.2.1.6:
   When the subjectAltName extension contains a domain name system
   label, the domain name MUST be stored in the dNSName (an IA5String).
   The name MUST be in the "preferred name syntax", as specified by
   Section 3.5 of [RFC1034] and as modified by Section 2.1 of
   [RFC1123].  Note that while uppercase and lowercase letters are
   allowed in domain names, no significance is attached to the case.  In
   addition, while the string " " is a legal domain name, subjectAltName
   extensions with a dNSName of " " MUST NOT be used.  Finally, the use
   of the DNS representation for Internet mail addresses
   (subscriber.example.com instead of subscriber@example.com) MUST NOT
   be used; such identities are to be encoded as rfc822Name.  Rules for
   encoding internationalized domain names are specified in Section 7.2.
-/
/-- What an alternative name identifies, independently of its ASN.1 tag. -/
inductive IdentityKind where
  /- No RFC rule: names a kind of identity in the paragraphs quoted above the inductive -/
  | mailbox
  /- No RFC rule: names a kind of identity in the paragraphs quoted above the inductive -/
  | host
  /- No RFC rule: names a kind of identity in the paragraphs quoted above the inductive -/
  | other

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
   Because the subject alternative name is considered to be definitively
   bound to the public key, all parts of the subject alternative name
   MUST be verified by the CA.
-/
/-- A CA's verification of a particular subject's name (4.2.1.6). -/
structure VerifiedName where
  verifier : Entity
  subject : Entity
  name : GeneralName
  identity : IdentityKind

/- RFC text (verbatim):
RFC 5280 4.2.1.12:
   Key purposes may be defined by any organization with a need.  Object
   identifiers used to identify key purposes MUST be assigned in
   accordance with IANA or ITU-T Recommendation X.660 [X.660].
-/
/-- The two allocation procedures permitted for purpose OIDs (4.2.1.12). -/
inductive OidAllocationAuthority where
  /- No RFC rule: names one of the two authorities in the sentence quoted above the inductive -/
  | iana
  /- No RFC rule: names one of the two authorities in the sentence quoted above the inductive -/
  | x660

/- RFC text (verbatim):
RFC 5280 4.2.1.12:
   Key purposes may be defined by any organization with a need.  Object
   identifiers used to identify key purposes MUST be assigned in
   accordance with IANA or ITU-T Recommendation X.660 [X.660].
-/
structure PurposeAllocation where
  purpose : Oid
  authority : OidAllocationAuthority

/- No RFC rule: the facts only the issuer knows; the fields that bear on a rule carry its RFC text -/
/-- Facts the issuer knows that are not in the certificate. The issuance,
verification, allocation, retrieval and path relations describe the actual
world, including every relevant record; they are not selectable subsets
for a particular conformance judgment. Visible facts are checked against
the certificate by `contextFactsInconsistent`. Path validity is supplied
by section 6; retirement quantifies over its actual paths and times. -/
structure IssuanceContext where
  current : IssuedCertificate
  /- RFC text (verbatim):
  RFC 5280 4.2:
     Conforming CAs MUST support key identifiers (Sections 4.2.1.1 and
     4.2.1.2), basic constraints (Section 4.2.1.9), key usage (Section
     4.2.1.3), and certificate policies (Section 4.2.1.4) extensions.  If
     the CA issues certificates with an empty sequence for the subject
     field, the CA MUST support the subject alternative name extension
     (Section 4.2.1.6).  Support for the remaining extensions is OPTIONAL.
     Conforming CAs MAY support extensions that are not identified within
     this specification; certificate issuers are cautioned that marking
     such extensions as critical may inhibit interoperability.
  -/
  /-- Extensions the issuing CA supports, whether or not this particular
  certificate includes them (4.2). -/
  supportsExtension : Oid → Prop
  certificates : IssuedCertificate → Prop
  crls : IssuedCrl → Prop
  matching : NameMatching
  /- RFC text (verbatim):
  RFC 5280 4.1.2.4:
     The DirectoryString type is defined as a choice of PrintableString,
     TeletexString, BMPString, UTF8String, and UniversalString.  CAs
     conforming to this profile MUST use either the PrintableString or
     UTF8String encoding of DirectoryString, with two exceptions.  When
     CAs have previously issued certificates with issuer fields with
     attributes encoded using TeletexString, BMPString, or
     UniversalString, then the CA MAY continue to use these encodings of
     the DirectoryString to preserve backward compatibility.  Also, new
     CAs that are added to a domain where existing CAs issue certificates
     with issuer fields with attributes encoded using TeletexString,
     BMPString, or UniversalString MAY encode attributes that they share
     with the existing CAs using the same encodings as the existing CAs
     use.
  -/
  /-- CAs in the same naming domain, for the legacy issuer encoding
  exception in 4.1.2.4. -/
  namingDomain : Entity → Nat
  verifiedNames : VerifiedName → Prop
  purposeAllocations : PurposeAllocation → Prop
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     If the distributionPoint field contains a directoryName, the entry
     for that directoryName contains the current CRL for the associated
     reasons and the CRL is issued by the associated cRLIssuer.  The CRL
     may be stored in either the certificateRevocationList or
     authorityRevocationList attribute.  The CRL is to be obtained by the
     application from whatever directory server is locally configured.
     The protocol the application uses to access the directory (e.g., DAP
     or LDAP) is a local matter.

  RFC 5280 4.2.1.13:
     If the DistributionPointName contains a general name of type URI, the
     following semantics MUST be assumed: the URI is a pointer to the
     current CRL for the associated reasons and will be issued by the
     associated cRLIssuer.  When the HTTP or FTP URI scheme is used, the
     URI MUST point to a single DER encoded CRL as specified in
     [RFC2585].  HTTP server implementations accessed via the URI SHOULD
     specify the media type application/pkix-crl in the content-type
     header field of the response.  When the LDAP URI scheme [RFC4516] is
     used, the URI MUST include a <dn> field containing the distinguished
     name of the entry holding the CRL, MUST include a single <attrdesc>
     that contains an appropriate attribute description for the attribute
     that holds the CRL [RFC4523], and SHOULD include a <host>
     (e.g., <ldap://ldap.example.com/cn=example%20CA,dc=example,dc=com?
     certificateRevocationList;binary>).  Omitting the <host> (e.g.,
     <ldap:///cn=CA,dc=example,dc=com?authorityRevocationList;binary>) has
     the effect of relying on whatever a priori knowledge the client might
     have to contact an appropriate server.  When present,
     DistributionPointName SHOULD include at least one LDAP or HTTP URI.
  -/
  /-- The current CRL denoted by a distribution point. -/
  distributionCrl : DistributionPoint → Option IssuedCrl
  /-- What a named location currently returns. -/
  retrieves : GeneralName → Option RetrievedResource
  /-- CRLs stored in a directory entry, independently of its access URI. -/
  directoryCrls : DName → IssuedCrl → Prop
  /- RFC text (verbatim):
  RFC 5280 4.1.2.5:
     When the issuer will not be able to maintain status information until
     the notAfter date (including when the notAfter date is
     99991231235959Z), the issuer MUST ensure that no valid certification
     path exists for the certificate after maintenance of status
     information is terminated.  This may be accomplished by expiration or
     revocation of all CA certificates containing the public key used to
     verify the signature on the certificate and discontinuing use of the
     public key used to verify the signature on the certificate as a trust
     anchor.
  -/
  /-- None means status maintenance continues through notAfter. -/
  statusMaintenanceEnds : Option DateTime
  statusMaintenanceTimeValid : ∀ t, statusMaintenanceEnds = some t → t.Valid
  /-- Actual valid paths, ordered from trust anchor toward the target;
  the last certificate is the target (section 6). -/
  validPaths : DateTime → List Certificate → Prop
  pathTimesValid : ∀ t path, validPaths t path → t.Valid
  /- RFC text (verbatim):
  RFC 5280 4.2.1.1:
     The keyIdentifier field of the authorityKeyIdentifier extension MUST
     be included in all certificates generated by conforming CAs to
     facilitate certification path construction.  There is one exception;
     where a CA distributes its public key in the form of a "self-signed"
     certificate, the authority key identifier MAY be omitted.  The
     signature on a self-signed certificate is generated with the private
     key associated with the certificate's subject public key.  (This
     proves that the issuer possesses both the public and private keys.)
     In this case, the subject and authority key identifiers would be
     identical, but only the subject key identifier is needed for
     certification path building.
  -/
  /-- The certificate is self-signed (signed with its own subject key). -/
  selfSigned : Bool
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The keyCertSign bit is asserted when the subject public key is
        used for verifying signatures on public key certificates.  If the
        keyCertSign bit is asserted, then the cA bit in the basic
        constraints extension (Section 4.2.1.9) MUST also be asserted.

  RFC 5280 4.2.1.9:
     Conforming CAs MUST include this extension in all CA certificates
     that contain public keys used to validate digital signatures on
     certificates and MUST mark the extension as critical in such
     certificates.  This extension MAY appear as a critical or non-
     critical extension in CA certificates that contain public keys used
     exclusively for purposes other than validating digital signatures on
     certificates.  Such CA certificates include ones that contain public
     keys used exclusively for validating digital signatures on CRLs and
     ones that contain key management public keys used with certificate
     enrollment protocols.  This extension MAY appear as a critical or
     non-critical extension in end entity certificates.
  -/
  /-- The subject key will verify signatures on certificates. -/
  signsCertificates : Bool
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The cRLSign bit is asserted when the subject public key is used
        for verifying signatures on certificate revocation lists (e.g.,
        CRLs, delta CRLs, or ARLs).

  RFC 5280 4.2.1.3:
     Conforming CAs MUST include this extension in certificates that
     contain public keys that are used to validate digital signatures on
     other public key certificates or CRLs.  When present, conforming CAs
     SHOULD mark this extension as critical.
  -/
  /-- The subject key will verify signatures on CRLs. -/
  signsCrls : Bool
  /- RFC text (verbatim):
  RFC 5280 4.1.2.4:
     The DirectoryString type is defined as a choice of PrintableString,
     TeletexString, BMPString, UTF8String, and UniversalString.  CAs
     conforming to this profile MUST use either the PrintableString or
     UTF8String encoding of DirectoryString, with two exceptions.  When
     CAs have previously issued certificates with issuer fields with
     attributes encoded using TeletexString, BMPString, or
     UniversalString, then the CA MAY continue to use these encodings of
     the DirectoryString to preserve backward compatibility.  Also, new
     CAs that are added to a domain where existing CAs issue certificates
     with issuer fields with attributes encoded using TeletexString,
     BMPString, or UniversalString MAY encode attributes that they share
     with the existing CAs using the same encodings as the existing CAs
     use.

  RFC 5280 4.1.2.6:
     When encoding attribute values of type DirectoryString, conforming
     CAs MUST use PrintableString or UTF8String encoding, with the
     following exceptions:

        (a)  When the subject of the certificate is a CA, the subject
             field MUST be encoded in the same way as it is encoded in the
             issuer field (Section 4.1.2.4) in all certificates issued by
             the subject CA.  Thus, if the subject CA encodes attributes
             in the issuer fields of certificates that it issues using the
             TeletexString, BMPString, or UniversalString encodings, then
             the subject field of certificates issued to that CA MUST use
             the same encoding.

        (b)  When the subject of the certificate is a CRL issuer, the
             subject field MUST be encoded in the same way as it is
             encoded in the issuer field (Section 5.1.2.3) in all CRLs
             issued by the subject CRL issuer.
        (c)  TeletexString, BMPString, and UniversalString are included
             for backward compatibility, and SHOULD NOT be used for
             certificates for new subjects.  However, these types MAY be
             used in certificates where the name was previously
             established, including cases in which a new certificate is
             being issued to an existing subject or a certificate is being
             issued to a new subject where the attributes being encoded
             have been previously established in certificates issued to
             other subjects.  Certificate users SHOULD be prepared to
             receive certificates with these types.
  -/
  /-- The attribute keeps a legacy TeletexString, BMPString or UniversalString
  encoding under the exceptions of 4.1.2.4 and 4.1.2.6 (c). -/
  legacyEncoding : ATV → Prop
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     The cRLDistributionPoints extension is a SEQUENCE of
     DistributionPoint.  A DistributionPoint consists of three fields,
     each of which is optional: distributionPoint, reasons, and cRLIssuer.
     While each of these fields is optional, a DistributionPoint MUST NOT
     consist of only the reasons field; either distributionPoint or
     cRLIssuer MUST be present.  If the certificate issuer is not the CRL
     issuer, then the cRLIssuer field MUST be present and contain the Name
     of the CRL issuer.  If the certificate issuer is also the CRL issuer,
     then conforming CAs MUST omit the cRLIssuer field and MUST include
     the distributionPoint field.
  -/
  /-- The CRL behind this distribution point is issued by the certificate issuer. -/
  crlIssuedByCertIssuer : DistributionPoint → Prop
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     The cRLIssuer identifies the entity that signs and issues the CRL.
     If present, the cRLIssuer MUST only contain the distinguished name
     (DN) from the issuer field of the CRL to which the DistributionPoint
     is pointing.  The encoding of the name in the cRLIssuer field MUST be
     exactly the same as the encoding in issuer field of the CRL.  If the
     cRLIssuer field is included and the DN in that field does not
     correspond to an X.500 or LDAP directory entry where CRL is located,
     then conforming CAs MUST include the distributionPoint field.
  -/
  /-- The cRLIssuer DN corresponds to an X.500 or LDAP directory entry where
  the CRL is located. -/
  crlIssuerIsDirectoryEntry : DistributionPoint → Prop
  /- RFC text (verbatim):
  RFC 5280 4.2.2.1:
     Each entry in the sequence AuthorityInfoAccessSyntax describes the
     format and location of additional information provided by the issuer
     of the certificate in which this extension appears.  The type and
     format of the information are specified by the accessMethod field;
     the accessLocation field specifies the location of the information.
     The retrieval mechanism may be implied by the accessMethod or
     specified by accessLocation.

  RFC 5280 4.2.2.1:
     Where the information is available via LDAP, the accessLocation
     SHOULD be a uniformResourceIdentifier.  The LDAP URI [RFC4516] MUST
     include a <dn> field containing the distinguished name of the entry
     holding the certificates, MUST include an <attributes> field that
     lists appropriate attribute descriptions for the attributes that hold
     the DER encoded certificates or cross-certificate pairs [RFC4523],
     and SHOULD include a <host> (e.g., <ldap://ldap.example.com/cn=CA,
     dc=example,dc=com?cACertificate;binary,crossCertificatePair;binary>).
     Omitting the <host> (e.g., <ldap:///cn=exampleCA,dc=example,dc=com?
     cACertificate;binary>) has the effect of relying on whatever a priori
     knowledge the client might have to contact an appropriate server.

  RFC 5280 4.2.2.1:
     Where the information is available via HTTP or FTP, accessLocation
     MUST be a uniformResourceIdentifier and the URI MUST point to either
     a single DER encoded certificate as specified in [RFC2585] or a
     collection of certificates in a BER or DER encoded "certs-only" CMS
     message as specified in [RFC2797].

  RFC 5280 4.2.2.2:
     The id-ad-timeStamping OID is used when the subject offers
     timestamping services using the Time Stamp Protocol defined in
     [RFC3161].  Where the timestamping services are available via HTTP or
     FTP, accessLocation MUST be a uniformResourceIdentifier.  Where the
     timestamping services are available via electronic mail,
     accessLocation MUST be an rfc822Name.  Where timestamping services
     are available using TCP/IP, the dNSName or iPAddress name forms may
     be used.  The semantics of other name forms of accessLocation (when
     accessMethod is id-ad-timeStamping) are not defined by this
     specification.
  -/
  /-- How the information or service behind an access description is reached. -/
  accessVia : AccessDescription → AccessTransport
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     If the DistributionPointName contains a general name of type URI, the
     following semantics MUST be assumed: the URI is a pointer to the
     current CRL for the associated reasons and will be issued by the
     associated cRLIssuer.  When the HTTP or FTP URI scheme is used, the
     URI MUST point to a single DER encoded CRL as specified in
     [RFC2585].  HTTP server implementations accessed via the URI SHOULD
     specify the media type application/pkix-crl in the content-type
     header field of the response.  When the LDAP URI scheme [RFC4516] is
     used, the URI MUST include a <dn> field containing the distinguished
     name of the entry holding the CRL, MUST include a single <attrdesc>
     that contains an appropriate attribute description for the attribute
     that holds the CRL [RFC4523], and SHOULD include a <host>
     (e.g., <ldap://ldap.example.com/cn=example%20CA,dc=example,dc=com?
     certificateRevocationList;binary>).  Omitting the <host> (e.g.,
     <ldap:///cn=CA,dc=example,dc=com?authorityRevocationList;binary>) has
     the effect of relying on whatever a priori knowledge the client might
     have to contact an appropriate server.  When present,
     DistributionPointName SHOULD include at least one LDAP or HTTP URI.
  -/
  /-- For an LDAP URI in this distribution point: the decoded DN names "the
  entry holding the CRL" and the attribute description is "appropriate ...
  for the attribute that holds the CRL [RFC4523]" (4.2.1.13). -/
  ldapCrlLocation : DistributionPoint → List Nat → List Nat → Prop
  /- RFC text (verbatim):
  RFC 5280 4.2.2.1:
     Where the information is available via LDAP, the accessLocation
     SHOULD be a uniformResourceIdentifier.  The LDAP URI [RFC4516] MUST
     include a <dn> field containing the distinguished name of the entry
     holding the certificates, MUST include an <attributes> field that
     lists appropriate attribute descriptions for the attributes that hold
     the DER encoded certificates or cross-certificate pairs [RFC4523],
     and SHOULD include a <host> (e.g., <ldap://ldap.example.com/cn=CA,
     dc=example,dc=com?cACertificate;binary,crossCertificatePair;binary>).
     Omitting the <host> (e.g., <ldap:///cn=exampleCA,dc=example,dc=com?
     cACertificate;binary>) has the effect of relying on whatever a priori
     knowledge the client might have to contact an appropriate server.

  RFC 5280 4.2.2.2:
     Where the information is available via LDAP, the accessLocation
     SHOULD be a uniformResourceIdentifier.  The LDAP URI [RFC4516] MUST
     include a <dn> field containing the distinguished name of the entry
     holding the certificates, MUST include an <attributes> field that
     lists appropriate attribute descriptions for the attributes that hold
     the DER encoded certificates or cross-certificate pairs [RFC4523],
     and SHOULD include a <host> (e.g., <ldap://ldap.example.com/cn=CA,
     dc=example,dc=com?cACertificate;binary,crossCertificatePair;binary>).

     Omitting the <host> (e.g., <ldap:///cn=exampleCA,dc=example,dc=com?
     cACertificate;binary>) has the effect of relying on whatever a priori
     knowledge the client might have to contact an appropriate server.
  -/
  /-- For an LDAP URI in this access description: the decoded DN names "the
  entry holding the certificates" and the listed attribute descriptions are
  "appropriate attribute descriptions for the attributes that hold the DER
  encoded certificates or cross-certificate pairs [RFC4523]" (4.2.2.1,
  4.2.2.2). -/
  ldapCertLocation : AccessDescription → List Nat → List (List Nat) → Prop
  /- RFC text (verbatim):
RFC 5280 4.2.1.6:
   The subject alternative name extension allows identities to be bound
   to the subject of the certificate.  These identities may be included
   in addition to or in place of the identity in the subject field of
   the certificate.  Defined options include an Internet electronic mail
   address, a DNS name, an IP address, and a Uniform Resource Identifier
   (URI).  Other options exist, including completely local definitions.
   Multiple name forms, and multiple instances of each name form, MAY be
   included.  Whenever such identities are to be bound into a
   certificate, the subject alternative name (or issuer alternative
   name) extension MUST be used; however, a DNS name MAY also be
   represented in the subject field using the domainComponent attribute
   as described in Section 4.1.2.4.  Note that where such names are
   represented in the subject field implementations are not required to
   convert them into DNS names.

RFC 5280 4.2.1.6:
   When the subjectAltName extension contains an Internet mail address,
   the address MUST be stored in the rfc822Name.  The format of an
   rfc822Name is a "Mailbox" as defined in Section 4.1.2 of [RFC2821].
   A Mailbox has the form "Local-part@Domain".  Note that a Mailbox has
   no phrase (such as a common name) before it, has no comment (text
   surrounded in parentheses) after it, and is not surrounded by "<" and
   ">".  Rules for encoding Internet mail addresses that include
   internationalized domain names are specified in Section 7.5.

RFC 5280 4.2.1.6:
   When the subjectAltName extension contains a domain name system
   label, the domain name MUST be stored in the dNSName (an IA5String).
   The name MUST be in the "preferred name syntax", as specified by
   Section 3.5 of [RFC1034] and as modified by Section 2.1 of
   [RFC1123].  Note that while uppercase and lowercase letters are
   allowed in domain names, no significance is attached to the case.  In
   addition, while the string " " is a legal domain name, subjectAltName
   extensions with a dNSName of " " MUST NOT be used.  Finally, the use
   of the DNS representation for Internet mail addresses
   (subscriber.example.com instead of subscriber@example.com) MUST NOT
   be used; such identities are to be encoded as rfc822Name.  Rules for
   encoding internationalized domain names are specified in Section 7.2.

RFC 5280 4.2.1.6:
   When the subjectAltName extension contains a URI, the name MUST be
   stored in the uniformResourceIdentifier (an IA5String).  The name
   MUST NOT be a relative URI, and it MUST follow the URI syntax and
   encoding rules specified in [RFC3986].  The name MUST include both a
   scheme (e.g., "http" or "ftp") and a scheme-specific-part.  URIs that
   include an authority ([RFC3986], Section 3.2) MUST include a fully
   qualified domain name or IP address as the host.  Rules for encoding
   Internationalized Resource Identifiers (IRIs) are specified in
   Section 7.4.
-/
  /-- The identities of the certificate's subject that the CA binds into
  this certificate, each as a general name of its own form: an Internet
  electronic mail address as rfc822Name, a DNS name as dNSName, an IP
  address as iPAddress, a URI as uniformResourceIdentifier, and any other
  identity in its form (4.2.1.6). -/
  boundIdentities : GeneralName → Prop

/- RFC text (verbatim):
RFC 5280 4.2.1.1:
   The keyIdentifier field of the authorityKeyIdentifier extension MUST
   be included in all certificates generated by conforming CAs to
   facilitate certification path construction.  There is one exception;
   where a CA distributes its public key in the form of a "self-signed"
   certificate, the authority key identifier MAY be omitted.  The
   signature on a self-signed certificate is generated with the private
   key associated with the certificate's subject public key.  (This
   proves that the issuer possesses both the public and private keys.)
   In this case, the subject and authority key identifiers would be
   identical, but only the subject key identifier is needed for
   certification path building.
-/
/-- The actual signing key and matching issuer and subject names determine
self-signing; an unchecked Boolean cannot waive the authority identifier
requirement (4.2.1.1). -/
def IssuanceContext.SelfSigned (ctx : IssuanceContext) (p : Parsed) : Prop :=
  ctx.current.issuer = ctx.current.subject ∧
  ctx.current.signingKey.der.encode = p.tbs.subjectPublicKeyInfo.der.encode ∧
  DnMatch ctx.matching p.tbs.issuer p.tbs.subject

/- RFC text (verbatim):
RFC 5280 4.2.1.3:
      The keyCertSign bit is asserted when the subject public key is
      used for verifying signatures on public key certificates.  If the
      keyCertSign bit is asserted, then the cA bit in the basic
      constraints extension (Section 4.2.1.9) MUST also be asserted.

RFC 5280 4.2.1.3:
   Conforming CAs MUST include this extension in certificates that
   contain public keys that are used to validate digital signatures on
   other public key certificates or CRLs.  When present, conforming CAs
   SHOULD mark this extension as critical.
-/
/-- Actual issued signatures also establish key use, even if a declared
intention says otherwise (4.2.1.3). -/
def IssuanceContext.CertSigner (ctx : IssuanceContext) (p : Parsed) : Prop :=
  ctx.signsCertificates = true ∨
  ∃ c, ctx.certificates c ∧ c.issuer = ctx.current.subject ∧
    c.parsed.encode ≠ p.encode ∧
    c.signingKey.der.encode = p.tbs.subjectPublicKeyInfo.der.encode

/- RFC text (verbatim):
RFC 5280 4.2.1.3:
      The cRLSign bit is asserted when the subject public key is used
      for verifying signatures on certificate revocation lists (e.g.,
      CRLs, delta CRLs, or ARLs).

RFC 5280 4.2.1.3:
   Conforming CAs MUST include this extension in certificates that
   contain public keys that are used to validate digital signatures on
   other public key certificates or CRLs.  When present, conforming CAs
   SHOULD mark this extension as critical.
-/
def IssuanceContext.CrlSigner (ctx : IssuanceContext) (p : Parsed) : Prop :=
  ctx.signsCrls = true ∨
  ∃ c, ctx.crls c ∧ c.issuer = ctx.current.subject ∧
    c.signingKey.der.encode = p.tbs.subjectPublicKeyInfo.der.encode

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   When applying restrictions of the form directoryName, an
   implementation MUST compare DN attributes.  At a minimum,
   implementations MUST perform the DN comparison rules specified in
   Section 7.1.  CAs issuing certificates with a restriction of the form
   directoryName SHOULD NOT rely on implementation of the full ISO DN
   name comparison algorithm.  This implies name restrictions MUST be
   stated identically to the encoding used in the subject field or
   subjectAltName extension.
-/
/-- Actual issued certificate chains, whether or not path validation
accepts them. Rejected paths still matter when checking how a CA encoded
a name restriction (4.2.1.10). -/
inductive IssuanceContext.Follows (ctx : IssuanceContext) : IssuedCertificate → IssuedCertificate → Prop
  /- No RFC rule: one issuance step: a certificate signed with the key of the CA certificate before it -/
  | direct {ca child : IssuedCertificate} :
      ctx.certificates ca → ctx.certificates child → child.issuer = ca.subject →
      child.signingKey.der.encode = ca.parsed.tbs.subjectPublicKeyInfo.der.encode →
      ctx.Follows ca child
  /- No RFC rule: the transitive closure of the issuance steps -/
  | trans {ca middle child : IssuedCertificate} :
      ctx.Follows ca middle → ctx.Follows middle child → ctx.Follows ca child

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
   The DirectoryString type is defined as a choice of PrintableString,
   TeletexString, BMPString, UTF8String, and UniversalString.  CAs
   conforming to this profile MUST use either the PrintableString or
   UTF8String encoding of DirectoryString, with two exceptions.  When
   CAs have previously issued certificates with issuer fields with
   attributes encoded using TeletexString, BMPString, or
   UniversalString, then the CA MAY continue to use these encodings of
   the DirectoryString to preserve backward compatibility.  Also, new
   CAs that are added to a domain where existing CAs issue certificates
   with issuer fields with attributes encoded using TeletexString,
   BMPString, or UniversalString MAY encode attributes that they share
   with the existing CAs using the same encodings as the existing CAs
   use.

RFC 5280 4.1.2.6:
   When encoding attribute values of type DirectoryString, conforming
   CAs MUST use PrintableString or UTF8String encoding, with the
   following exceptions:

      (a)  When the subject of the certificate is a CA, the subject
           field MUST be encoded in the same way as it is encoded in the
           issuer field (Section 4.1.2.4) in all certificates issued by
           the subject CA.  Thus, if the subject CA encodes attributes
           in the issuer fields of certificates that it issues using the
           TeletexString, BMPString, or UniversalString encodings, then
           the subject field of certificates issued to that CA MUST use
           the same encoding.

      (b)  When the subject of the certificate is a CRL issuer, the
           subject field MUST be encoded in the same way as it is
           encoded in the issuer field (Section 5.1.2.3) in all CRLs
           issued by the subject CRL issuer.
      (c)  TeletexString, BMPString, and UniversalString are included
           for backward compatibility, and SHOULD NOT be used for
           certificates for new subjects.  However, these types MAY be
           used in certificates where the name was previously
           established, including cases in which a new certificate is
           being issued to an existing subject or a certificate is being
           issued to a new subject where the attributes being encoded
           have been previously established in certificates issued to
           other subjects.  Certificate users SHOULD be prepared to
           receive certificates with these types.
-/
/-- Historical evidence for a legacy encoding (4.1.2.4, 4.1.2.6).
An existing issuer can continue a string encoding without keeping the old
attribute value. A new CA inheriting an encoding from its naming domain
shares the established attribute; subject history also establishes the
attribute value. -/
def IssuanceContext.LegacyAttribute (ctx : IssuanceContext) (issuerField : Bool) (a : ATV) : Prop :=
  ∃ c, ctx.certificates c ∧ DateTime.Le c.issuedAt ctx.current.issuedAt ∧
    ¬ DateTime.Le ctx.current.issuedAt c.issuedAt ∧
    if issuerField then
      ∃ r ∈ c.parsed.tbs.issuer, ∃ b ∈ r,
        (c.issuer = ctx.current.issuer ∧ a.type = b.type ∧
          ∃ old current : Str, a.value = current.der ∧ b.value = old.der ∧ current.kind = old.kind) ∨
        (ctx.namingDomain c.issuer = ctx.namingDomain ctx.current.issuer ∧ a.der.encode = b.der.encode)
    else
      ∃ r ∈ c.parsed.tbs.subject, ∃ b ∈ r, a.der.encode = b.der.encode

/- RFC text (verbatim):
RFC 5280 4.1.2.6:
   When encoding attribute values of type DirectoryString, conforming
   CAs MUST use PrintableString or UTF8String encoding, with the
   following exceptions:

      (a)  When the subject of the certificate is a CA, the subject
           field MUST be encoded in the same way as it is encoded in the
           issuer field (Section 4.1.2.4) in all certificates issued by
           the subject CA.  Thus, if the subject CA encodes attributes
           in the issuer fields of certificates that it issues using the
           TeletexString, BMPString, or UniversalString encodings, then
           the subject field of certificates issued to that CA MUST use
           the same encoding.

      (b)  When the subject of the certificate is a CRL issuer, the
           subject field MUST be encoded in the same way as it is
           encoded in the issuer field (Section 5.1.2.3) in all CRLs
           issued by the subject CRL issuer.
      (c)  TeletexString, BMPString, and UniversalString are included
           for backward compatibility, and SHOULD NOT be used for
           certificates for new subjects.  However, these types MAY be
           used in certificates where the name was previously
           established, including cases in which a new certificate is
           being issued to an existing subject or a certificate is being
           issued to a new subject where the attributes being encoded
           have been previously established in certificates issued to
           other subjects.  Certificate users SHOULD be prepared to
           receive certificates with these types.
-/
/-- A subject can preserve an established encoding, and a CA or CRL
issuer must preserve the encoding of its own issuer names (4.1.2.6). -/
def IssuanceContext.SubjectLegacyAttribute (ctx : IssuanceContext) (a : ATV) : Prop :=
  ctx.LegacyAttribute false a ∨
  (∃ c r b, ctx.certificates c ∧ c.issuer = ctx.current.subject ∧
    r ∈ c.parsed.tbs.issuer ∧ b ∈ r ∧ a.der.encode = b.der.encode) ∨
  (∃ c r b, ctx.crls c ∧ c.issuer = ctx.current.subject ∧
    r ∈ c.issuerName ∧ b ∈ r ∧ a.der.encode = b.der.encode)

/- RFC text (verbatim):
RFC 5280 4.2.1.13:
   If the DistributionPointName contains a general name of type URI, the
   following semantics MUST be assumed: the URI is a pointer to the
   current CRL for the associated reasons and will be issued by the
   associated cRLIssuer.  When the HTTP or FTP URI scheme is used, the
   URI MUST point to a single DER encoded CRL as specified in
   [RFC2585].  HTTP server implementations accessed via the URI SHOULD
   specify the media type application/pkix-crl in the content-type
   header field of the response.  When the LDAP URI scheme [RFC4516] is
   used, the URI MUST include a <dn> field containing the distinguished
   name of the entry holding the CRL, MUST include a single <attrdesc>
   that contains an appropriate attribute description for the attribute
   that holds the CRL [RFC4523], and SHOULD include a <host>
   (e.g., <ldap://ldap.example.com/cn=example%20CA,dc=example,dc=com?
   certificateRevocationList;binary>).  Omitting the <host> (e.g.,
   <ldap:///cn=CA,dc=example,dc=com?authorityRevocationList;binary>) has
   the effect of relying on whatever a priori knowledge the client might
   have to contact an appropriate server.  When present,
   DistributionPointName SHOULD include at least one LDAP or HTTP URI.

RFC 3986 3.1:
   Scheme names consist of a sequence of characters beginning with a
   letter and followed by any combination of letters, digits, plus
   ("+"), period ("."), or hyphen ("-").  Although schemes are case-
   insensitive, the canonical form is lowercase and documents that
   specify schemes must do so with lowercase letters.  An implementation
   should accept uppercase letters as equivalent to lowercase in scheme
   names (e.g., allow "HTTP" as well as "http") for the sake of
   robustness but should only produce lowercase scheme names for
   consistency.
-/
/-- HTTP and FTP URI schemes, independent of a caller's transport hint. -/
def HttpOrFtpUri (s : Bytes) : Prop :=
  ∃ sch rest, s.codes = sch ++ 58 :: rest ∧
    (CiEq sch [104, 116, 116, 112] ∨ CiEq sch [102, 116, 112])

/- RFC text (verbatim):
RFC 5280 4.2.2.1:
   Where the information is available via HTTP or FTP, accessLocation
   MUST be a uniformResourceIdentifier and the URI MUST point to either
   a single DER encoded certificate as specified in [RFC2585] or a
   collection of certificates in a BER or DER encoded "certs-only" CMS
   message as specified in [RFC2797].

RFC 5280 4.2.2.2:
   Where the information is available via HTTP or FTP, accessLocation
   MUST be a uniformResourceIdentifier and the URI MUST point to either
   a single DER encoded certificate as specified in [RFC2585] or a
   collection of certificates in a BER or DER encoded "certs-only" CMS
   message as specified in [RFC2797].
-/
/-- The certificate formats allowed at an HTTP or FTP CA information
location (4.2.2.1, 4.2.2.2). -/
def RetrievedResource.CertificateFormat : RetrievedResource → Prop
  | .derCertificate c => c.Syntax
  | .certsOnlyCms cs => ∀ c ∈ cs, c.Syntax
  | _ => False

/- RFC text (verbatim):
RFC 5280 4.2.1.13:
   If the distributionPoint field contains a directoryName, the entry
   for that directoryName contains the current CRL for the associated
   reasons and the CRL is issued by the associated cRLIssuer.  The CRL
   may be stored in either the certificateRevocationList or
   authorityRevocationList attribute.  The CRL is to be obtained by the
   application from whatever directory server is locally configured.
   The protocol the application uses to access the directory (e.g., DAP
   or LDAP) is a local matter.

RFC 5280 4.2.1.13:
   If the DistributionPointName contains a general name of type URI, the
   following semantics MUST be assumed: the URI is a pointer to the
   current CRL for the associated reasons and will be issued by the
   associated cRLIssuer.  When the HTTP or FTP URI scheme is used, the
   URI MUST point to a single DER encoded CRL as specified in
   [RFC2585].  HTTP server implementations accessed via the URI SHOULD
   specify the media type application/pkix-crl in the content-type
   header field of the response.  When the LDAP URI scheme [RFC4516] is
   used, the URI MUST include a <dn> field containing the distinguished
   name of the entry holding the CRL, MUST include a single <attrdesc>
   that contains an appropriate attribute description for the attribute
   that holds the CRL [RFC4523], and SHOULD include a <host>
   (e.g., <ldap://ldap.example.com/cn=example%20CA,dc=example,dc=com?
   certificateRevocationList;binary>).  Omitting the <host> (e.g.,
   <ldap:///cn=CA,dc=example,dc=com?authorityRevocationList;binary>) has
   the effect of relying on whatever a priori knowledge the client might
   have to contact an appropriate server.  When present,
   DistributionPointName SHOULD include at least one LDAP or HTTP URI.
-/
/-- Other transports may expose a decoded CRL without the single DER
object transfer format required specifically for HTTP and FTP. -/
def RetrievedResource.ContainsCrl (resource : RetrievedResource) (crl : IssuedCrl) : Prop :=
  match resource with
  | .derCrl actual | .decodedCrl actual => actual.encoding = crl.encoding
  | _ => False

/- No RFC rule: groups the rules that need the issuer's facts; each constructor carries its RFC text -/
inductive IssuanceRule where
  /- RFC text (verbatim):
  RFC 5280 4.2:
     Conforming CAs MUST support key identifiers (Sections 4.2.1.1 and
     4.2.1.2), basic constraints (Section 4.2.1.9), key usage (Section
     4.2.1.3), and certificate policies (Section 4.2.1.4) extensions.  If
     the CA issues certificates with an empty sequence for the subject
     field, the CA MUST support the subject alternative name extension
     (Section 4.2.1.6).  Support for the remaining extensions is OPTIONAL.
     Conforming CAs MAY support extensions that are not identified within
     this specification; certificate issuers are cautioned that marking
     such extensions as critical may inhibit interoperability.
  -/
  /-- 4.2: all CAs support key identifiers, basic constraints, key usage
  and policies; issuing an empty subject also requires SAN support. -/
  | caExtensionSupport
  /- No RFC rule: the issuer's facts agree with the certificate they describe -/
  /-- Contextual facts agree with the certificate being issued. -/
  | contextFactsInconsistent
  /- RFC text (verbatim):
  RFC 5280 4.1.2.2:
     The serial number MUST be a positive integer assigned by the CA to
     each certificate.  It MUST be unique for each certificate issued by a
     given CA (i.e., the issuer name and serial number identify a unique
     certificate).  CAs MUST force the serialNumber to be a non-negative
     integer.
  -/
  /-- 4.1.2.2: a CA never assigns one serial number to distinct certificates. -/
  | serialNumberReused
  /- RFC text (verbatim):
  RFC 5280 4.1.2.6:
     Where it is non-empty, the subject field MUST contain an X.500
     distinguished name (DN).  The DN MUST be unique for each subject
     entity certified by the one CA as defined by the issuer field.  A CA
     MAY issue more than one certificate with the same DN to the same
     subject entity.

  RFC 5280 4.2.1.6:
     When the subjectAltName extension contains a DN in the directoryName,
     the encoding rules are the same as those specified for the issuer
     field in Section 4.1.2.4.  The DN MUST be unique for each subject
     entity certified by the one CA as defined by the issuer field.  A CA
     MAY issue more than one certificate with the same DN to the same
     subject entity.
  -/
  /-- 4.1.2.6, 4.2.1.6: one issuing CA never assigns the same subject DN
  to different entities, including directoryName alternative names. -/
  | subjectNameReused
  /- RFC text (verbatim):
  RFC 5280 4.1.2.6:
     The subject field identifies the entity associated with the public
     key stored in the subject public key field.  The subject name MAY be
     carried in the subject field and/or the subjectAltName extension.  If
     the subject is a CA (e.g., the basic constraints extension, as
     discussed in Section 4.2.1.9, is present and the value of cA is
     TRUE), then the subject field MUST be populated with a non-empty
     distinguished name matching the contents of the issuer field (Section
     4.1.2.4) in all certificates issued by the subject CA.  If the
     subject is a CRL issuer (e.g., the key usage extension, as discussed
     in Section 4.2.1.3, is present and the value of cRLSign is TRUE),
     then the subject field MUST be populated with a non-empty
     distinguished name matching the contents of the issuer field (Section
     5.1.2.3) in all CRLs issued by the subject CRL issuer.  If subject
     naming information is present only in the subjectAltName extension
     (e.g., a key bound only to an email address or URI), then the subject
     name MUST be an empty sequence and the subjectAltName extension MUST
     be critical.

  RFC 5280 4.1.2.6:
     When encoding attribute values of type DirectoryString, conforming
     CAs MUST use PrintableString or UTF8String encoding, with the
     following exceptions:

        (a)  When the subject of the certificate is a CA, the subject
             field MUST be encoded in the same way as it is encoded in the
             issuer field (Section 4.1.2.4) in all certificates issued by
             the subject CA.  Thus, if the subject CA encodes attributes
             in the issuer fields of certificates that it issues using the
             TeletexString, BMPString, or UniversalString encodings, then
             the subject field of certificates issued to that CA MUST use
             the same encoding.

        (b)  When the subject of the certificate is a CRL issuer, the
             subject field MUST be encoded in the same way as it is
             encoded in the issuer field (Section 5.1.2.3) in all CRLs
             issued by the subject CRL issuer.
        (c)  TeletexString, BMPString, and UniversalString are included
             for backward compatibility, and SHOULD NOT be used for
             certificates for new subjects.  However, these types MAY be
             used in certificates where the name was previously
             established, including cases in which a new certificate is
             being issued to an existing subject or a certificate is being
             issued to a new subject where the attributes being encoded
             have been previously established in certificates issued to
             other subjects.  Certificate users SHOULD be prepared to
             receive certificates with these types.
  -/
  /-- 4.1.2.6: a CA's subject name matches and has the identical encoding
  in the issuer fields of certificates and CRLs it issues. -/
  | subjectIssuerNameMismatch
  /- RFC text (verbatim):
  RFC 5280 4.2.1.2:
     To facilitate certification path construction, this extension MUST
     appear in all conforming CA certificates, that is, all certificates
     including the basic constraints extension (Section 4.2.1.9) where the
     value of cA is TRUE.  In conforming CA certificates, the value of the
     subject key identifier MUST be the value placed in the key identifier
     field of the authority key identifier extension (Section 4.2.1.1) of
     certificates issued by the subject of this certificate.  Applications
     are not required to verify that key identifiers match when performing
     certification path validation.
  -/
  /-- 4.2.1.2: a CA's subject key identifier is the authority key
  identifier used in certificates signed with that key. -/
  | subjectKeyIdentifierMismatch
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
     When applying restrictions of the form directoryName, an
     implementation MUST compare DN attributes.  At a minimum,
     implementations MUST perform the DN comparison rules specified in
     Section 7.1.  CAs issuing certificates with a restriction of the form
     directoryName SHOULD NOT rely on implementation of the full ISO DN
     name comparison algorithm.  This implies name restrictions MUST be
     stated identically to the encoding used in the subject field or
     subjectAltName extension.
  -/
  /-- 4.2.1.10: directoryName restrictions use the identical encoding
  employed in the subject names they constrain. -/
  | directoryNameConstraintEncoding
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
     Because the subject alternative name is considered to be definitively
     bound to the public key, all parts of the subject alternative name
     MUST be verified by the CA.
  -/
  /-- 4.2.1.6: the CA verifies every subject alternative name. -/
  | subjectAlternativeNameUnverified
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
     When the subjectAltName extension contains a domain name system
     label, the domain name MUST be stored in the dNSName (an IA5String).
     The name MUST be in the "preferred name syntax", as specified by
     Section 3.5 of [RFC1034] and as modified by Section 2.1 of
     [RFC1123].  Note that while uppercase and lowercase letters are
     allowed in domain names, no significance is attached to the case.  In
     addition, while the string " " is a legal domain name, subjectAltName
     extensions with a dNSName of " " MUST NOT be used.  Finally, the use
     of the DNS representation for Internet mail addresses
     (subscriber.example.com instead of subscriber@example.com) MUST NOT
     be used; such identities are to be encoded as rfc822Name.  Rules for
     encoding internationalized domain names are specified in Section 7.2.
  -/
  /-- 4.2.1.6: DNS names must not represent Internet mail addresses. -/
  | dnsNameRepresentsMailbox
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
     The subject alternative name extension allows identities to be bound
     to the subject of the certificate.  These identities may be included
     in addition to or in place of the identity in the subject field of
     the certificate.  Defined options include an Internet electronic mail
     address, a DNS name, an IP address, and a Uniform Resource Identifier
     (URI).  Other options exist, including completely local definitions.
     Multiple name forms, and multiple instances of each name form, MAY be
     included.  Whenever such identities are to be bound into a
     certificate, the subject alternative name (or issuer alternative
     name) extension MUST be used; however, a DNS name MAY also be
     represented in the subject field using the domainComponent attribute
     as described in Section 4.1.2.4.  Note that where such names are
     represented in the subject field implementations are not required to
     convert them into DNS names.

  RFC 5280 4.2.1.6:
     When the subjectAltName extension contains an Internet mail address,
     the address MUST be stored in the rfc822Name.  The format of an
     rfc822Name is a "Mailbox" as defined in Section 4.1.2 of [RFC2821].
     A Mailbox has the form "Local-part@Domain".  Note that a Mailbox has
     no phrase (such as a common name) before it, has no comment (text
     surrounded in parentheses) after it, and is not surrounded by "<" and
     ">".  Rules for encoding Internet mail addresses that include
     internationalized domain names are specified in Section 7.5.

  RFC 9549 2.5:
     NEW

     |  Electronic Mail addresses may be included in certificates and CRLs
     |  in the subjectAltName and issuerAltName extensions, name
     |  constraints extension, authority information access extension,
     |  subject information access extension, issuing distribution point
     |  extension, or CRL distribution points extension.  Each of these
     |  extensions uses the GeneralName construct.  If the email address
     |  includes an IDN but the local-part of the email address can be
     |  represented in ASCII, then the email address is placed in the
     |  rfc822Name choice of GeneralName, which is defined as type
     |  IA5String.  If the local-part of the internationalized email
     |  address cannot be represented in ASCII, then the internationalized
     |  email address is placed in the otherName choice of GeneralName
     |  using the conventions in RFC 8398 [RFC8398].
     |
     |  When the host-part contains an IDN, conforming implementations
     |  MUST convert all U-labels to A-labels.

  RFC 9598 3:
     When the subjectAltName (or issuerAltName) extension contains an
     internationalized email address with a non-ASCII Local-part, the
     address MUST be stored in the SmtpUTF8Mailbox name form of otherName.
     The format of SmtpUTF8Mailbox is a modified version of the
     internationalized Mailbox that was defined in Section 3.3 of
     [RFC6531], which was derived from Mailbox as defined in Section 4.1.2
     of [RFC5321].  [RFC6531] defines the following ABNF rules for Mailbox
     whose parts are modified for internationalization: Local-part, Dot-
     string, Quoted-string, QcontentSMTP, Domain, and Atom.  In
     particular, Local-part was updated to also support UTF8-non-ascii.
     UTF8-non-ascii was described by Section 3.1 of [RFC6532].  Also,
     domain was extended to support U-labels, as defined in [RFC5890].
  -/
  /-- 4.2.1.6, with RFC 9549 2.5 and RFC 9598 3: every Internet mail address
  in SAN uses rfc822Name, or SmtpUTF8Mailbox when its Local-part is not
  ASCII (`CertRule.smtpUtf8MailboxAsciiLocalPart`); never a URI or another
  otherName. -/
  | mailboxIdentityWrongForm
  /- RFC text (verbatim):
  RFC 5280 4.2.1.12:
     Key purposes may be defined by any organization with a need.  Object
     identifiers used to identify key purposes MUST be assigned in
     accordance with IANA or ITU-T Recommendation X.660 [X.660].
  -/
  /-- 4.2.1.12: purpose identifiers are assigned by IANA or under X.660. -/
  | keyPurposeUnallocated
  /- RFC text (verbatim):
  RFC 5280 4.1.2.5:
     When the issuer will not be able to maintain status information until
     the notAfter date (including when the notAfter date is
     99991231235959Z), the issuer MUST ensure that no valid certification
     path exists for the certificate after maintenance of status
     information is terminated.  This may be accomplished by expiration or
     revocation of all CA certificates containing the public key used to
     verify the signature on the certificate and discontinuing use of the
     public key used to verify the signature on the certificate as a trust
     anchor.
  -/
  /-- 4.1.2.5: no valid path remains after early status maintenance ends. -/
  | statusMaintenanceEndedWithValidPath
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     If the distributionPoint field contains a directoryName, the entry
     for that directoryName contains the current CRL for the associated
     reasons and the CRL is issued by the associated cRLIssuer.  The CRL
     may be stored in either the certificateRevocationList or
     authorityRevocationList attribute.  The CRL is to be obtained by the
     application from whatever directory server is locally configured.
     The protocol the application uses to access the directory (e.g., DAP
     or LDAP) is a local matter.

  RFC 5280 4.2.1.13:
     If the DistributionPointName contains a general name of type URI, the
     following semantics MUST be assumed: the URI is a pointer to the
     current CRL for the associated reasons and will be issued by the
     associated cRLIssuer.  When the HTTP or FTP URI scheme is used, the
     URI MUST point to a single DER encoded CRL as specified in
     [RFC2585].  HTTP server implementations accessed via the URI SHOULD
     specify the media type application/pkix-crl in the content-type
     header field of the response.  When the LDAP URI scheme [RFC4516] is
     used, the URI MUST include a <dn> field containing the distinguished
     name of the entry holding the CRL, MUST include a single <attrdesc>
     that contains an appropriate attribute description for the attribute
     that holds the CRL [RFC4523], and SHOULD include a <host>
     (e.g., <ldap://ldap.example.com/cn=example%20CA,dc=example,dc=com?
     certificateRevocationList;binary>).  Omitting the <host> (e.g.,
     <ldap:///cn=CA,dc=example,dc=com?authorityRevocationList;binary>) has
     the effect of relying on whatever a priori knowledge the client might
     have to contact an appropriate server.  When present,
     DistributionPointName SHOULD include at least one LDAP or HTTP URI.

  RFC 5280 4.2.1.13:
     If the DistributionPoint omits the reasons field, the CRL MUST
     include revocation information for all reasons.  This profile
     RECOMMENDS against segmenting CRLs by reason code.  When a conforming
     CA includes a cRLDistributionPoints extension in a certificate, it
     MUST include at least one DistributionPoint that points to a CRL that
     covers the certificate for all reasons.

  RFC 5280 4.2.1.13:
     The cRLIssuer identifies the entity that signs and issues the CRL.
     If present, the cRLIssuer MUST only contain the distinguished name
     (DN) from the issuer field of the CRL to which the DistributionPoint
     is pointing.  The encoding of the name in the cRLIssuer field MUST be
     exactly the same as the encoding in issuer field of the CRL.  If the
     cRLIssuer field is included and the DN in that field does not
     correspond to an X.500 or LDAP directory entry where CRL is located,
     then conforming CAs MUST include the distributionPoint field.
  -/
  /-- 4.2.1.13: the distribution point denotes a current CRL with the
  stated issuer, reasons and certificate coverage. -/
  | distributionCrlMismatch
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     If the DistributionPoint omits the reasons field, the CRL MUST
     include revocation information for all reasons.  This profile
     RECOMMENDS against segmenting CRLs by reason code.  When a conforming
     CA includes a cRLDistributionPoints extension in a certificate, it
     MUST include at least one DistributionPoint that points to a CRL that
     covers the certificate for all reasons.
  -/
  /-- 4.2.1.13: at least one referenced CRL covers this certificate for
  all revocation reasons, independently of the distribution point mask. -/
  | distributionCrlForAllReasons
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     When the distributionPoint field is present, it contains either a
     SEQUENCE of general names or a single value, nameRelativeToCRLIssuer.
     If the DistributionPointName contains multiple values, each name
     describes a different mechanism to obtain the same CRL.  For example,
     the same CRL could be available for retrieval through both LDAP and
     HTTP.

  RFC 5280 4.2.1.13:
     If the distributionPoint field contains a directoryName, the entry
     for that directoryName contains the current CRL for the associated
     reasons and the CRL is issued by the associated cRLIssuer.  The CRL
     may be stored in either the certificateRevocationList or
     authorityRevocationList attribute.  The CRL is to be obtained by the
     application from whatever directory server is locally configured.
     The protocol the application uses to access the directory (e.g., DAP
     or LDAP) is a local matter.

  RFC 5280 4.2.1.13:
     If the DistributionPointName contains a general name of type URI, the
     following semantics MUST be assumed: the URI is a pointer to the
     current CRL for the associated reasons and will be issued by the
     associated cRLIssuer.  When the HTTP or FTP URI scheme is used, the
     URI MUST point to a single DER encoded CRL as specified in
     [RFC2585].  HTTP server implementations accessed via the URI SHOULD
     specify the media type application/pkix-crl in the content-type
     header field of the response.  When the LDAP URI scheme [RFC4516] is
     used, the URI MUST include a <dn> field containing the distinguished
     name of the entry holding the CRL, MUST include a single <attrdesc>
     that contains an appropriate attribute description for the attribute
     that holds the CRL [RFC4523], and SHOULD include a <host>
     (e.g., <ldap://ldap.example.com/cn=example%20CA,dc=example,dc=com?
     certificateRevocationList;binary>).  Omitting the <host> (e.g.,
     <ldap:///cn=CA,dc=example,dc=com?authorityRevocationList;binary>) has
     the effect of relying on whatever a priori knowledge the client might
     have to contact an appropriate server.  When present,
     DistributionPointName SHOULD include at least one LDAP or HTTP URI.
  -/
  /-- 4.2.1.13: all fullName alternatives obtain the same current CRL;
  an HTTP or FTP URI returns a single DER encoded CRL. -/
  | distributionCrlResource
  /- RFC text (verbatim):
  RFC 5280 4.2.2.1:
     Where the information is available via HTTP or FTP, accessLocation
     MUST be a uniformResourceIdentifier and the URI MUST point to either
     a single DER encoded certificate as specified in [RFC2585] or a
     collection of certificates in a BER or DER encoded "certs-only" CMS
     message as specified in [RFC2797].

  RFC 5280 4.2.2.2:
     Where the information is available via HTTP or FTP, accessLocation
     MUST be a uniformResourceIdentifier and the URI MUST point to either
     a single DER encoded certificate as specified in [RFC2585] or a
     collection of certificates in a BER or DER encoded "certs-only" CMS
     message as specified in [RFC2797].
  -/
  /-- 4.2.2.1, 4.2.2.2: an HTTP or FTP CA information location returns
  a DER certificate or a BER/DER certs-only CMS message. -/
  | accessCertificateResource
  /- RFC text (verbatim):
  RFC 5280 4.2.1.1:
     The keyIdentifier field of the authorityKeyIdentifier extension MUST
     be included in all certificates generated by conforming CAs to
     facilitate certification path construction.  There is one exception;
     where a CA distributes its public key in the form of a "self-signed"
     certificate, the authority key identifier MAY be omitted.  The
     signature on a self-signed certificate is generated with the private
     key associated with the certificate's subject public key.  (This
     proves that the issuer possesses both the public and private keys.)
     In this case, the subject and authority key identifiers would be
     identical, but only the subject key identifier is needed for
     certification path building.
  -/
  /-- 4.2.1.1: keyIdentifier MUST be included except in self-signed certificates. -/
  | authorityKeyIdentifierMissing
  /- RFC text (verbatim):
RFC 5280 4.1.2.4:
   The DirectoryString type is defined as a choice of PrintableString,
   TeletexString, BMPString, UTF8String, and UniversalString.  CAs
   conforming to this profile MUST use either the PrintableString or
   UTF8String encoding of DirectoryString, with two exceptions.  When
   CAs have previously issued certificates with issuer fields with
   attributes encoded using TeletexString, BMPString, or
   UniversalString, then the CA MAY continue to use these encodings of
   the DirectoryString to preserve backward compatibility.  Also, new
   CAs that are added to a domain where existing CAs issue certificates
   with issuer fields with attributes encoded using TeletexString,
   BMPString, or UniversalString MAY encode attributes that they share
   with the existing CAs using the same encodings as the existing CAs
   use.

RFC 5280 4.1.2.6:
   When encoding attribute values of type DirectoryString, conforming
   CAs MUST use PrintableString or UTF8String encoding, with the
   following exceptions:

RFC 5280 4.1.2.6:
      (c)  TeletexString, BMPString, and UniversalString are included
           for backward compatibility, and SHOULD NOT be used for
           certificates for new subjects.  However, these types MAY be
           used in certificates where the name was previously
           established, including cases in which a new certificate is
           being issued to an existing subject or a certificate is being
           issued to a new subject where the attributes being encoded
           have been previously established in certificates issued to
           other subjects.  Certificate users SHOULD be prepared to
           receive certificates with these types.

RFC 5280 4.2.1.6:
   When the subjectAltName extension contains a DN in the directoryName,
   the encoding rules are the same as those specified for the issuer
   field in Section 4.1.2.4.  The DN MUST be unique for each subject
   entity certified by the one CA as defined by the issuer field.  A CA
   MAY issue more than one certificate with the same DN to the same
   subject entity.
-/
  /-- 4.1.2.4, 4.2.1.6: DirectoryString attributes of the issuer field
  and of directoryName alternative names MUST be PrintableString or
  UTF8String outside the legacy exceptions of 4.1.2.4. In the subject
  field, the exceptions of 4.1.2.6 apply: (a) and (b) are
  `subjectIssuerNameMismatch`, and (c) makes TeletexString, BMPString and
  UniversalString a SHOULD NOT for new subjects and a MAY where the name
  was previously established, so the subject is not checked here
  (`Recommended.ShouldRule.subjectLegacyEncoding`). -/
  | directoryStringEncoding
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
     Conforming CAs MUST include this extension in certificates that
     contain public keys that are used to validate digital signatures on
     other public key certificates or CRLs.  When present, conforming CAs
     SHOULD mark this extension as critical.
  -/
  /-- 4.2.1.3: keys that verify certificate or CRL signatures carry key usage. -/
  | signerWithoutKeyUsage
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
     If the keyUsage extension is present, then the subject public key
     MUST NOT be used to verify signatures on certificates or CRLs unless
     the corresponding keyCertSign or cRLSign bit is set.  If the subject
     public key is only to be used for verifying signatures on
     certificates and/or CRLs, then the digitalSignature and
     nonRepudiation bits SHOULD NOT be set.  However, the digitalSignature
     and/or nonRepudiation bits MAY be set in addition to the keyCertSign
     and/or cRLSign bits if the subject public key is to be used to verify
     signatures on certificates and/or CRLs as well as other objects.
  -/
  /-- 4.2.1.3: such a key MUST NOT be used unless keyCertSign or cRLSign is set. -/
  | signerKeyUsageBit
  /- RFC text (verbatim):
  RFC 5280 4.2.1.9:
     Conforming CAs MUST include this extension in all CA certificates
     that contain public keys used to validate digital signatures on
     certificates and MUST mark the extension as critical in such
     certificates.  This extension MAY appear as a critical or non-
     critical extension in CA certificates that contain public keys used
     exclusively for purposes other than validating digital signatures on
     certificates.  Such CA certificates include ones that contain public
     keys used exclusively for validating digital signatures on CRLs and
     ones that contain key management public keys used with certificate
     enrollment protocols.  This extension MAY appear as a critical or
     non-critical extension in end entity certificates.
  -/
  /-- 4.2.1.9: a key that verifies certificate signatures needs critical
  basic constraints with cA TRUE. -/
  | certSignerWithoutBasicConstraints
  /- RFC text (verbatim):
  RFC 5280 4.1:
     Version  ::=  INTEGER  {  v1(0), v2(1), v3(2)  }

  RFC 5280 4.1.2.1:
     This field describes the version of the encoded certificate.  When
     extensions are used, as expected in this profile, version MUST be 3
     (value is 2).  If no extensions are present, but a UniqueIdentifier
     is present, the version SHOULD be 2 (value is 1); however, the
     version MAY be 3.  If only basic fields are present, the version
     SHOULD be 1 (the value is omitted from the certificate as the default
     value); however, the version MAY be 2 or 3.
  -/
  /-- 4.1.2.1: the version is v1, v2 or v3. -/
  | versionUndefined
  /- RFC text (verbatim):
  RFC 5280 4.1:
     Extension  ::=  SEQUENCE  {
          extnID      OBJECT IDENTIFIER,
          critical    BOOLEAN DEFAULT FALSE,
          extnValue   OCTET STRING
                      -- contains the DER encoding of an ASN.1 value
                      -- corresponding to the extension type identified
                      -- by extnID
          }

  RFC 5280 4.2:
     Each extension includes an OID and an ASN.1 structure.  When an
     extension appears in a certificate, the OID appears as the field
     extnID and the corresponding ASN.1 DER encoded structure is the value
     of the octet string extnValue.  A certificate MUST NOT include more
     than one instance of a particular extension.  For example, a
     certificate may contain only one authority key identifier extension
     (Section 4.2.1.1).  An extension includes the boolean critical, with
     a default value of FALSE.  The text for each extension specifies the
     acceptable values for the critical field for CAs conforming to this
     profile.
  -/
  /-- 4.2: each extnValue contains the DER encoding of an ASN.1 value. -/
  | extensionValueNotDer
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     The cRLDistributionPoints extension is a SEQUENCE of
     DistributionPoint.  A DistributionPoint consists of three fields,
     each of which is optional: distributionPoint, reasons, and cRLIssuer.
     While each of these fields is optional, a DistributionPoint MUST NOT
     consist of only the reasons field; either distributionPoint or
     cRLIssuer MUST be present.  If the certificate issuer is not the CRL
     issuer, then the cRLIssuer field MUST be present and contain the Name
     of the CRL issuer.  If the certificate issuer is also the CRL issuer,
     then conforming CAs MUST omit the cRLIssuer field and MUST include
     the distributionPoint field.
  -/
  /-- 4.2.1.13: if the certificate issuer is the CRL issuer, cRLIssuer is
  omitted and distributionPoint included; otherwise cRLIssuer is present. -/
  | crlIssuerField
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     The cRLIssuer identifies the entity that signs and issues the CRL.
     If present, the cRLIssuer MUST only contain the distinguished name
     (DN) from the issuer field of the CRL to which the DistributionPoint
     is pointing.  The encoding of the name in the cRLIssuer field MUST be
     exactly the same as the encoding in issuer field of the CRL.  If the
     cRLIssuer field is included and the DN in that field does not
     correspond to an X.500 or LDAP directory entry where CRL is located,
     then conforming CAs MUST include the distributionPoint field.
  -/
  /-- 4.2.1.13: a cRLIssuer that is not a directory entry needs distributionPoint. -/
  | crlIssuerWithoutDistributionPoint
  /- RFC text (verbatim):
  RFC 5280 4.1.2.6:
     Conforming implementations generating new certificates with
     electronic mail addresses MUST use the rfc822Name in the subject
     alternative name extension (Section 4.2.1.6) to describe such
     identities.  Simultaneous inclusion of the emailAddress attribute in
     the subject distinguished name to support legacy implementations is
     deprecated but permitted.
  -/
  /-- 4.1.2.6: new certificates with email addresses MUST use rfc822Name in
  subjectAltName (the emailAddress attribute may appear in addition). -/
  | emailAddressNotInAltName
  /- RFC text (verbatim):
  RFC 5280 4.2.2.1:
     Where the information is available via HTTP or FTP, accessLocation
     MUST be a uniformResourceIdentifier and the URI MUST point to either
     a single DER encoded certificate as specified in [RFC2585] or a
     collection of certificates in a BER or DER encoded "certs-only" CMS
     message as specified in [RFC2797].

  RFC 5280 4.2.2.2:
     Where the information is available via HTTP or FTP, accessLocation
     MUST be a uniformResourceIdentifier and the URI MUST point to either
     a single DER encoded certificate as specified in [RFC2585] or a
     collection of certificates in a BER or DER encoded "certs-only" CMS
     message as specified in [RFC2797].

  RFC 5280 4.2.2.2:
     The id-ad-timeStamping OID is used when the subject offers
     timestamping services using the Time Stamp Protocol defined in
     [RFC3161].  Where the timestamping services are available via HTTP or
     FTP, accessLocation MUST be a uniformResourceIdentifier.  Where the
     timestamping services are available via electronic mail,
     accessLocation MUST be an rfc822Name.  Where timestamping services
     are available using TCP/IP, the dNSName or iPAddress name forms may
     be used.  The semantics of other name forms of accessLocation (when
     accessMethod is id-ad-timeStamping) are not defined by this
     specification.
  -/
  /-- 4.2.2.1, 4.2.2.2: for id-ad-caIssuers, id-ad-caRepository and
  id-ad-timeStamping reached over HTTP or FTP the accessLocation MUST be a
  uniformResourceIdentifier; for id-ad-timeStamping reached by e-mail it
  MUST be an rfc822Name. -/
  | accessLocationForm
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     If the DistributionPointName contains a general name of type URI, the
     following semantics MUST be assumed: the URI is a pointer to the
     current CRL for the associated reasons and will be issued by the
     associated cRLIssuer.  When the HTTP or FTP URI scheme is used, the
     URI MUST point to a single DER encoded CRL as specified in
     [RFC2585].  HTTP server implementations accessed via the URI SHOULD
     specify the media type application/pkix-crl in the content-type
     header field of the response.  When the LDAP URI scheme [RFC4516] is
     used, the URI MUST include a <dn> field containing the distinguished
     name of the entry holding the CRL, MUST include a single <attrdesc>
     that contains an appropriate attribute description for the attribute
     that holds the CRL [RFC4523], and SHOULD include a <host>
     (e.g., <ldap://ldap.example.com/cn=example%20CA,dc=example,dc=com?
     certificateRevocationList;binary>).  Omitting the <host> (e.g.,
     <ldap:///cn=CA,dc=example,dc=com?authorityRevocationList;binary>) has
     the effect of relying on whatever a priori knowledge the client might
     have to contact an appropriate server.  When present,
     DistributionPointName SHOULD include at least one LDAP or HTTP URI.
  -/
  /-- 4.2.1.13, 4.2.1.15: an LDAP URI distribution point names the entry
  holding the CRL and an appropriate attribute description. -/
  | ldapCrlTarget
  /- RFC text (verbatim):
  RFC 5280 4.2.2.1:
     Where the information is available via LDAP, the accessLocation
     SHOULD be a uniformResourceIdentifier.  The LDAP URI [RFC4516] MUST
     include a <dn> field containing the distinguished name of the entry
     holding the certificates, MUST include an <attributes> field that
     lists appropriate attribute descriptions for the attributes that hold
     the DER encoded certificates or cross-certificate pairs [RFC4523],
     and SHOULD include a <host> (e.g., <ldap://ldap.example.com/cn=CA,
     dc=example,dc=com?cACertificate;binary,crossCertificatePair;binary>).
     Omitting the <host> (e.g., <ldap:///cn=exampleCA,dc=example,dc=com?
     cACertificate;binary>) has the effect of relying on whatever a priori
     knowledge the client might have to contact an appropriate server.

  RFC 5280 4.2.2.2:
     Where the information is available via LDAP, the accessLocation
     SHOULD be a uniformResourceIdentifier.  The LDAP URI [RFC4516] MUST
     include a <dn> field containing the distinguished name of the entry
     holding the certificates, MUST include an <attributes> field that
     lists appropriate attribute descriptions for the attributes that hold
     the DER encoded certificates or cross-certificate pairs [RFC4523],
     and SHOULD include a <host> (e.g., <ldap://ldap.example.com/cn=CA,
     dc=example,dc=com?cACertificate;binary,crossCertificatePair;binary>).

     Omitting the <host> (e.g., <ldap:///cn=exampleCA,dc=example,dc=com?
     cACertificate;binary>) has the effect of relying on whatever a priori
     knowledge the client might have to contact an appropriate server.
  -/
  /-- 4.2.2.1, 4.2.2.2: an LDAP URI for id-ad-caIssuers or id-ad-caRepository
  names the entry holding the certificates and appropriate attribute
  descriptions. -/
  | ldapCertTarget
  /- RFC text (verbatim):
RFC 5280 4.2.1.6:
   The subject alternative name extension allows identities to be bound
   to the subject of the certificate.  These identities may be included
   in addition to or in place of the identity in the subject field of
   the certificate.  Defined options include an Internet electronic mail
   address, a DNS name, an IP address, and a Uniform Resource Identifier
   (URI).  Other options exist, including completely local definitions.
   Multiple name forms, and multiple instances of each name form, MAY be
   included.  Whenever such identities are to be bound into a
   certificate, the subject alternative name (or issuer alternative
   name) extension MUST be used; however, a DNS name MAY also be
   represented in the subject field using the domainComponent attribute
   as described in Section 4.1.2.4.  Note that where such names are
   represented in the subject field implementations are not required to
   convert them into DNS names.

RFC 5280 4.2.1.6:
   When the subjectAltName extension contains an Internet mail address,
   the address MUST be stored in the rfc822Name.  The format of an
   rfc822Name is a "Mailbox" as defined in Section 4.1.2 of [RFC2821].
   A Mailbox has the form "Local-part@Domain".  Note that a Mailbox has
   no phrase (such as a common name) before it, has no comment (text
   surrounded in parentheses) after it, and is not surrounded by "<" and
   ">".  Rules for encoding Internet mail addresses that include
   internationalized domain names are specified in Section 7.5.

RFC 5280 4.2.1.6:
   When the subjectAltName extension contains a domain name system
   label, the domain name MUST be stored in the dNSName (an IA5String).
   The name MUST be in the "preferred name syntax", as specified by
   Section 3.5 of [RFC1034] and as modified by Section 2.1 of
   [RFC1123].  Note that while uppercase and lowercase letters are
   allowed in domain names, no significance is attached to the case.  In
   addition, while the string " " is a legal domain name, subjectAltName
   extensions with a dNSName of " " MUST NOT be used.  Finally, the use
   of the DNS representation for Internet mail addresses
   (subscriber.example.com instead of subscriber@example.com) MUST NOT
   be used; such identities are to be encoded as rfc822Name.  Rules for
   encoding internationalized domain names are specified in Section 7.2.

RFC 5280 4.2.1.6:
   When the subjectAltName extension contains a URI, the name MUST be
   stored in the uniformResourceIdentifier (an IA5String).  The name
   MUST NOT be a relative URI, and it MUST follow the URI syntax and
   encoding rules specified in [RFC3986].  The name MUST include both a
   scheme (e.g., "http" or "ftp") and a scheme-specific-part.  URIs that
   include an authority ([RFC3986], Section 3.2) MUST include a fully
   qualified domain name or IP address as the host.  Rules for encoding
   Internationalized Resource Identifiers (IRIs) are specified in
   Section 7.4.
-/
  /-- 4.2.1.6: "Whenever such identities are to be bound into a
  certificate, the subject alternative name (or issuer alternative name)
  extension MUST be used": an Internet electronic mail address, a DNS name,
  an IP address or a URI of the subject that the CA binds into the
  certificate is in its subjectAltName, as rfc822Name, dNSName, iPAddress
  or uniformResourceIdentifier. A DNS name "MAY also be represented in the
  subject field using the domainComponent attribute": also, not instead. -/
  | identityNotInAltName
  deriving DecidableEq, Repr

/- No RFC rule: a name form test -/
def GeneralName.isUri : GeneralName → Prop
  | .uniformResourceIdentifier _ => True
  | _ => False

/- No RFC rule: a name form test -/
def GeneralName.isRfc822 : GeneralName → Prop
  | .rfc822Name _ => True
  | _ => False

/- RFC text (verbatim):
RFC 5280 4.1.2.6:
   The subject field identifies the entity associated with the public
   key stored in the subject public key field.  The subject name MAY be
   carried in the subject field and/or the subjectAltName extension.  If
   the subject is a CA (e.g., the basic constraints extension, as
   discussed in Section 4.2.1.9, is present and the value of cA is
   TRUE), then the subject field MUST be populated with a non-empty
   distinguished name matching the contents of the issuer field (Section
   4.1.2.4) in all certificates issued by the subject CA.  If the
   subject is a CRL issuer (e.g., the key usage extension, as discussed
   in Section 4.2.1.3, is present and the value of cRLSign is TRUE),
   then the subject field MUST be populated with a non-empty
   distinguished name matching the contents of the issuer field (Section
   5.1.2.3) in all CRLs issued by the subject CRL issuer.  If subject
   naming information is present only in the subjectAltName extension
   (e.g., a key bound only to an email address or URI), then the subject
   name MUST be an empty sequence and the subjectAltName extension MUST
   be critical.

RFC 5280 4.2.1.6:
   When the subjectAltName extension contains a DN in the directoryName,
   the encoding rules are the same as those specified for the issuer
   field in Section 4.1.2.4.  The DN MUST be unique for each subject
   entity certified by the one CA as defined by the issuer field.  A CA
   MAY issue more than one certificate with the same DN to the same
   subject entity.
-/
/-- Subject distinguished names carried in either allowed place. -/
def Parsed.SubjectDirectoryName (p : Parsed) (n : DName) : Prop :=
  (p.tbs.subject ≠ [] ∧ n = p.tbs.subject) ∨
  ∃ gs, p.HasV (.subjectAltName gs) ∧ GeneralName.directoryName n ∈ gs

/- No RFC rule: the condition of each IssuanceRule constructor; the RFC text is above each constructor -/
def Parsed.ViolatesIssuance (ctx : IssuanceContext) (p : Parsed) : IssuanceRule → Prop
  | .caExtensionSupport =>
    (∃ oid ∈ [oidAuthorityKeyIdentifier, oidSubjectKeyIdentifier, oidBasicConstraints,
      oidKeyUsage, oidCertificatePolicies], ¬ ctx.supportsExtension oid) ∨
    (p.tbs.subject = [] ∧ ¬ ctx.supportsExtension oidSubjectAltName)
  | .contextFactsInconsistent =>
    ctx.current.parsed.encode ≠ p.encode ∨ ¬ ctx.certificates ctx.current ∨
    (ctx.selfSigned = true ∧ ¬ ctx.SelfSigned p) ∨
    (ctx.selfSigned = false ∧ ctx.SelfSigned p) ∨
    (∃ ds d crl, p.DistPoints ds ∧ d ∈ ds ∧ ctx.distributionCrl d = some crl ∧
      ((ctx.crlIssuedByCertIssuer d ∧ crl.issuer ≠ ctx.current.issuer) ∨
       (¬ ctx.crlIssuedByCertIssuer d ∧ crl.issuer = ctx.current.issuer) ∨
       (ctx.crlIssuerIsDirectoryEntry d ∧
         ¬ ∃ gs n, d.cRLIssuer = some gs ∧ GeneralName.directoryName n ∈ gs ∧ ctx.directoryCrls n crl)))
  | .serialNumberReused =>
    ∃ c, ctx.certificates c ∧ c.issuer = ctx.current.issuer ∧
      c.parsed.tbs.serialNumber = p.tbs.serialNumber ∧ c.parsed.encode ≠ p.encode
  | .subjectNameReused =>
    ∃ c n m, ctx.certificates c ∧ c.issuer = ctx.current.issuer ∧
      c.subject ≠ ctx.current.subject ∧ p.SubjectDirectoryName n ∧
      c.parsed.SubjectDirectoryName m ∧ DnMatch ctx.matching n m
  | .subjectIssuerNameMismatch =>
    (∃ c, ctx.certificates c ∧ c.issuer = ctx.current.subject ∧
      (p.isCA ∨ c.parsed.encode ≠ p.encode) ∧
      p.tbs.subject.der.encode ≠ c.parsed.tbs.issuer.der.encode) ∨
    (∃ c, ctx.crls c ∧ c.issuer = ctx.current.subject ∧
      p.tbs.subject.der.encode ≠ c.issuerName.der.encode)
  | .subjectKeyIdentifierMismatch =>
    (p.isCA ∧ ∃ ski c aki i s, p.HasV (.subjectKeyIdentifier ski) ∧
      ctx.certificates c ∧ c.issuer = ctx.current.subject ∧
      c.signingKey.der.encode = p.tbs.subjectPublicKeyInfo.der.encode ∧
      c.parsed.HasV (.authorityKeyIdentifier (some aki) i s) ∧ ski ≠ aki) ∨
    (∃ ski c aki i s, ctx.certificates c ∧ c.subject = ctx.current.issuer ∧ c.parsed.isCA ∧
      c.parsed.tbs.subjectPublicKeyInfo.der.encode = ctx.current.signingKey.der.encode ∧
      c.parsed.HasV (.subjectKeyIdentifier ski) ∧ p.HasV (.authorityKeyIdentifier (some aki) i s) ∧ ski ≠ aki)
  | .directoryNameConstraintEncoding =>
    ∃ t base c name, p.Subtree t ∧ t.base = .directoryName base ∧
      ctx.Follows ctx.current c ∧ c.parsed.SubjectDirectoryName name ∧
      base.length ≤ name.length ∧ DnMatch ctx.matching (name.take base.length) base ∧
      (DName.der (name.take base.length)).encode ≠ base.der.encode
  | .subjectAlternativeNameUnverified =>
    ∃ gs g, p.HasV (.subjectAltName gs) ∧ g ∈ gs ∧
      ¬ ∃ v, ctx.verifiedNames v ∧ v.verifier = ctx.current.issuer ∧
        v.subject = ctx.current.subject ∧ v.name.der.encode = g.der.encode
  | .dnsNameRepresentsMailbox =>
    ∃ gs s v, p.HasV (.subjectAltName gs) ∧ GeneralName.dNSName s ∈ gs ∧
      ctx.verifiedNames v ∧ v.subject = ctx.current.subject ∧
      v.name.der.encode = (GeneralName.dNSName s).der.encode ∧ v.identity = .mailbox
  | .mailboxIdentityWrongForm =>
    ∃ gs g v, p.HasV (.subjectAltName gs) ∧ g ∈ gs ∧
      ctx.verifiedNames v ∧ v.subject = ctx.current.subject ∧
      v.name.der.encode = g.der.encode ∧ v.identity = .mailbox ∧ g.form ≠ .rfc822Name ∧
      g.smtpUtf8Mailbox? = none
  | .keyPurposeUnallocated =>
    ∃ ps o, p.HasV (.extKeyUsage ps) ∧ o ∈ ps ∧
      ¬ ∃ allocation, ctx.purposeAllocations allocation ∧ allocation.purpose = o
  | .statusMaintenanceEndedWithValidPath =>
    ∃ cutoff t path, ctx.statusMaintenanceEnds = some cutoff ∧
      DateTime.Le cutoff p.tbs.validity.notAfter.dateTime ∧
      ¬ DateTime.Le p.tbs.validity.notAfter.dateTime cutoff ∧
      DateTime.Le cutoff t ∧ ¬ DateTime.Le t cutoff ∧
      ctx.validPaths t path ∧ path.getLast? = some p.cert
  | .distributionCrlMismatch =>
    ∃ ds d, p.DistPoints ds ∧ d ∈ ds ∧
      ¬ ∃ crl, ctx.distributionCrl d = some crl ∧ ctx.crls crl ∧ crl.covers p.cert ∧
        (d.cRLIssuer = none → crl.issuer = ctx.current.issuer ∧
          crl.issuerName.der.encode = p.tbs.issuer.der.encode) ∧
        (∀ gs, d.cRLIssuer = some gs →
          ∀ g ∈ gs, ∃ n, g = .directoryName n ∧ n.der.encode = crl.issuerName.der.encode) ∧
        (∀ i, 1 ≤ i → i ≤ 8 →
          (d.reasons = none ∨ ∃ r, d.reasons = some r ∧ r.getD i false = true) → crl.reasons i)
  | .distributionCrlForAllReasons =>
    ∃ ds, p.DistPoints ds ∧ ¬ ∃ d ∈ ds, ∃ crl,
      ctx.distributionCrl d = some crl ∧ crl.covers p.cert ∧
      ∀ i, 1 ≤ i → i ≤ 8 → crl.reasons i
  | .distributionCrlResource =>
    ∃ ds d crl, p.DistPoints ds ∧ d ∈ ds ∧ ctx.distributionCrl d = some crl ∧
      ((∃ gs s, d.distributionPoint = some (.fullName gs) ∧
          GeneralName.uniformResourceIdentifier s ∈ gs ∧
          ¬ ∃ resource, ctx.retrieves (.uniformResourceIdentifier s) = some resource ∧
            resource.ContainsCrl crl ∧ (HttpOrFtpUri s →
              ∃ actual, resource = .derCrl actual ∧ actual.encoding = crl.encoding)) ∨
       (∃ gs n, d.distributionPoint = some (.fullName gs) ∧
          GeneralName.directoryName n ∈ gs ∧ ¬ ctx.directoryCrls n crl) ∨
       (∃ r, d.distributionPoint = some (.nameRelativeToCRLIssuer r) ∧
          ¬ ctx.directoryCrls (crl.issuerName ++ [r]) crl))
  | .accessCertificateResource =>
    ∃ ads a, (p.HasV (.authorityInfoAccess ads) ∨ p.HasV (.subjectInfoAccess ads)) ∧ a ∈ ads ∧
      (a.accessMethod = oidAdCaIssuers ∨ a.accessMethod = oidAdCaRepository) ∧
      (ctx.accessVia a = .http ∨ ctx.accessVia a = .ftp ∨
        ∃ s, a.accessLocation = .uniformResourceIdentifier s ∧ HttpOrFtpUri s) ∧
      ¬ ∃ resource, ctx.retrieves a.accessLocation = some resource ∧ resource.CertificateFormat
  | .authorityKeyIdentifierMissing =>
    ¬ ctx.SelfSigned p ∧ ¬ ∃ k i s, p.HasV (.authorityKeyIdentifier (some k) i s)
  | .directoryStringEncoding =>
    ∃ (a : ATV) (s : Str), (directoryStringBound a.type).isSome ∧ a.value = s.der ∧
      s.kind ≠ .printable ∧ s.kind ≠ .utf8 ∧
      (((∃ r ∈ p.tbs.issuer, a ∈ r) ∧ ¬ ctx.LegacyAttribute true a) ∨
       ((∃ n r, p.AltName (.directoryName n) ∧ r ∈ n ∧ a ∈ r) ∧ ¬ ctx.LegacyAttribute true a))
  | .signerWithoutKeyUsage =>
    (ctx.CertSigner p ∨ ctx.CrlSigner p) ∧ ¬ p.keyUsagePresent
  | .signerKeyUsageBit =>
    (ctx.CertSigner p ∧ ¬ p.keyUsageBit bitKeyCertSign) ∨
    (ctx.CrlSigner p ∧ ¬ p.keyUsageBit bitCrlSign)
  | .certSignerWithoutBasicConstraints =>
    ctx.CertSigner p ∧ ¬ ∃ pl, p.Has true (.basicConstraints true pl)
  | .versionUndefined => p.tbs.version ≠ 0 ∧ p.tbs.version ≠ 1 ∧ p.tbs.version ≠ 2
  | .extensionValueNotDer => ∃ e ∈ p.extensions, ¬ ∃ d : Node, d.IsDer held ∧ d.encode = e.extnValue
  | .crlIssuerField =>
    ∃ ds d, p.DistPoints ds ∧ d ∈ ds ∧
      ((ctx.crlIssuedByCertIssuer d ∧ (d.cRLIssuer.isSome ∨ d.distributionPoint.isNone)) ∨
       (¬ ctx.crlIssuedByCertIssuer d ∧ d.cRLIssuer.isNone))
  | .crlIssuerWithoutDistributionPoint =>
    ∃ ds d, p.DistPoints ds ∧ d ∈ ds ∧ d.cRLIssuer.isSome ∧ ¬ ctx.crlIssuerIsDirectoryEntry d ∧
      d.distributionPoint.isNone
  | .emailAddressNotInAltName =>
    ∃ r ∈ p.tbs.subject, ∃ a ∈ r, ∃ c, a.type = oidEmailAddress ∧ a.value = Str.der ⟨.ia5, c⟩ ∧
      ¬ ∃ gs email, p.HasV (.subjectAltName gs) ∧ GeneralName.rfc822Name email ∈ gs ∧ CiEq c.codes email.codes
  | .accessLocationForm =>
    ∃ ads a, (p.HasV (.authorityInfoAccess ads) ∨ p.HasV (.subjectInfoAccess ads)) ∧ a ∈ ads ∧
      (((a.accessMethod = oidAdCaIssuers ∨ a.accessMethod = oidAdCaRepository ∨
          a.accessMethod = oidAdTimeStamping) ∧
        (ctx.accessVia a = .http ∨ ctx.accessVia a = .ftp) ∧ ¬ a.accessLocation.isUri) ∨
       (a.accessMethod = oidAdTimeStamping ∧ ctx.accessVia a = .email ∧ ¬ a.accessLocation.isRfc822))
  | .ldapCrlTarget =>
    ∃ ds d gs s dn sel, p.DistPoints ds ∧ d ∈ ds ∧ d.distributionPoint = some (.fullName gs) ∧
      GeneralName.uniformResourceIdentifier s ∈ gs ∧ LdapUrl s.codes (some dn) (some [sel]) ∧
      ¬ ctx.ldapCrlLocation d dn sel
  | .ldapCertTarget =>
    ∃ ads a s dn sels, (p.HasV (.authorityInfoAccess ads) ∨ p.HasV (.subjectInfoAccess ads)) ∧ a ∈ ads ∧
      (a.accessMethod = oidAdCaIssuers ∨ a.accessMethod = oidAdCaRepository) ∧
      a.accessLocation = .uniformResourceIdentifier s ∧ LdapUrl s.codes (some dn) (some sels) ∧
      ¬ ctx.ldapCertLocation a dn sels
  | .identityNotInAltName =>
    ∃ g, ctx.boundIdentities g ∧
      (g.form = .rfc822Name ∨ g.form = .dNSName ∨ g.form = .iPAddress ∨
        g.form = .uniformResourceIdentifier) ∧
      ¬ p.SubjectAltName g

/-! ### Usage restrictions on the certified key (4.2.1.3, 4.2.1.9, 4.2.1.12) -/

/- RFC text (verbatim):
RFC 5280 4.2.1.12:
   If a certificate contains both a key usage extension and an extended
   key usage extension, then both extensions MUST be processed
   independently and the certificate MUST only be used for a purpose
   consistent with both extensions.  If there is no purpose consistent
   with both extensions, then the certificate MUST NOT be used for any
   purpose.

RFC 5280 4.2.1.12:
   The following key usage purposes are defined:

   anyExtendedKeyUsage OBJECT IDENTIFIER ::= { id-ce-extKeyUsage 0 }

   id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }

   id-kp-serverAuth             OBJECT IDENTIFIER ::= { id-kp 1 }
   -- TLS WWW server authentication
   -- Key usage bits that may be consistent: digitalSignature,
   -- keyEncipherment or keyAgreement

   id-kp-clientAuth             OBJECT IDENTIFIER ::= { id-kp 2 }
   -- TLS WWW client authentication
   -- Key usage bits that may be consistent: digitalSignature
   -- and/or keyAgreement

   id-kp-codeSigning             OBJECT IDENTIFIER ::= { id-kp 3 }
   -- Signing of downloadable executable code
   -- Key usage bits that may be consistent: digitalSignature

   id-kp-emailProtection         OBJECT IDENTIFIER ::= { id-kp 4 }
   -- Email protection
   -- Key usage bits that may be consistent: digitalSignature,
   -- nonRepudiation, and/or (keyEncipherment or keyAgreement)

   id-kp-timeStamping            OBJECT IDENTIFIER ::= { id-kp 8 }
   -- Binding the hash of an object to a time
   -- Key usage bits that may be consistent: digitalSignature
   -- and/or nonRepudiation

   id-kp-OCSPSigning            OBJECT IDENTIFIER ::= { id-kp 9 }
   -- Signing OCSP responses
   -- Key usage bits that may be consistent: digitalSignature
   -- and/or nonRepudiation
-/
/-- Which key purposes the application judges consistent with a key usage
value. Section 4.2.1.12 requires use only "for a purpose consistent with
both extensions" and leaves consistency to the application (its per-purpose
key usage bits are ASN.1 comments: "may be consistent"). -/
structure PurposeConsistency where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.12:
     If a certificate contains both a key usage extension and an extended
     key usage extension, then both extensions MUST be processed
     independently and the certificate MUST only be used for a purpose
     consistent with both extensions.  If there is no purpose consistent
     with both extensions, then the certificate MUST NOT be used for any
     purpose.
  -/
  consistentWithKeyUsage : Oid → List Bool → Prop

/- RFC text (verbatim):
RFC 5280 4.2.1.12:
   If the extension is present, then the certificate MUST only be used
   for one of the purposes indicated.  If multiple purposes are
   indicated the application need not recognize all purposes indicated,
   as long as the intended purpose is present.  Certificate using
   applications MAY require that the extended key usage extension be
   present and that a particular purpose be indicated in order for the
   certificate to be acceptable to that application.

RFC 5280 4.2.1.12:
   If a CA includes extended key usages to satisfy such applications,
   but does not wish to restrict usages of the key, the CA can include
   the special KeyPurposeId anyExtendedKeyUsage in addition to the
   particular key purposes required by the applications.  Conforming CAs
   SHOULD NOT mark this extension as critical if the anyExtendedKeyUsage
   KeyPurposeId is present.  Applications that require the presence of a
   particular purpose MAY reject certificates that include the
   anyExtendedKeyUsage OID but not the particular OID expected for the
   application.

RFC 5280 4.2.1.12:
   If a certificate contains both a key usage extension and an extended
   key usage extension, then both extensions MUST be processed
   independently and the certificate MUST only be used for a purpose
   consistent with both extensions.  If there is no purpose consistent
   with both extensions, then the certificate MUST NOT be used for any
   purpose.
-/
/-- 4.2.1.12: the purpose is consistent with the extended key usage
extension (listed, or covered by anyExtendedKeyUsage) and, under the
application's relation, with the key usage extension. Each extension is
"processed independently". -/
def ConsistentWithBoth (C : PurposeConsistency) (p : Parsed) (purpose : Oid) : Prop :=
  purpose.valid ∧
  (∀ ps, p.HasV (.extKeyUsage ps) → purpose ∈ ps ∨ oidAnyExtendedKeyUsage ∈ ps) ∧
  (∀ bs, p.HasV (.keyUsage bs) → C.consistentWithKeyUsage purpose bs)

/- No RFC rule: an extension lookup -/
def Parsed.extKeyUsagePresent (p : Parsed) : Prop := ∃ ps, p.HasV (.extKeyUsage ps)

/- RFC text (verbatim):
RFC 5280 4.2.1.12:
   If a certificate contains both a key usage extension and an extended
   key usage extension, then both extensions MUST be processed
   independently and the certificate MUST only be used for a purpose
   consistent with both extensions.  If there is no purpose consistent
   with both extensions, then the certificate MUST NOT be used for any
   purpose.
-/
/-- 4.2.1.12: "If a certificate contains both a key usage extension and an
extended key usage extension ... If there is no purpose consistent with
both extensions, then the certificate MUST NOT be used for any purpose." -/
def MustNotBeUsed (C : PurposeConsistency) (p : Parsed) : Prop :=
  p.keyUsagePresent ∧ p.extKeyUsagePresent ∧ ∀ purpose, ¬ ConsistentWithBoth C p purpose

/- RFC text (verbatim):
RFC 5280 4.2.1.9:
   The cA boolean indicates whether the certified public key may be used
   to verify certificate signatures.  If the cA boolean is not asserted,
   then the keyCertSign bit in the key usage extension MUST NOT be
   asserted.  If the basic constraints extension is not present in a
   version 3 certificate, or the extension is present but the cA boolean
   is not asserted, then the certified public key MUST NOT be used to
   verify certificate signatures.

RFC 5280 4.2.1.3:
   If the keyUsage extension is present, then the subject public key
   MUST NOT be used to verify signatures on certificates or CRLs unless
   the corresponding keyCertSign or cRLSign bit is set.  If the subject
   public key is only to be used for verifying signatures on
   certificates and/or CRLs, then the digitalSignature and
   nonRepudiation bits SHOULD NOT be set.  However, the digitalSignature
   and/or nonRepudiation bits MAY be set in addition to the keyCertSign
   and/or cRLSign bits if the subject public key is to be used to verify
   signatures on certificates and/or CRLs as well as other objects.

RFC 5280 4.2.1.12:
   If a certificate contains both a key usage extension and an extended
   key usage extension, then both extensions MUST be processed
   independently and the certificate MUST only be used for a purpose
   consistent with both extensions.  If there is no purpose consistent
   with both extensions, then the certificate MUST NOT be used for any
   purpose.
-/
/-- The certified key may verify certificate signatures only if: in a v3
certificate basic constraints is present with cA TRUE, and in a certificate
of any version a basic constraints extension that is present asserts cA
("If the basic constraints extension is not present in a version 3
certificate, or the extension is present but the cA boolean is not
asserted, then the certified public key MUST NOT be used to verify
certificate signatures", 4.2.1.9); when key usage is present, keyCertSign is
set (4.2.1.3); the certificate is not one that "MUST NOT be used for any
purpose" (4.2.1.12). -/
def MayVerifyCertSignatures (C : PurposeConsistency) (p : Parsed) : Prop :=
  (p.tbs.version = 2 → p.isCA) ∧ (¬ ∃ pl, p.HasV (.basicConstraints false pl)) ∧
  (p.keyUsagePresent → p.keyUsageBit bitKeyCertSign) ∧ ¬ MustNotBeUsed C p

/- RFC text (verbatim):
RFC 5280 4.2.1.3:
   If the keyUsage extension is present, then the subject public key
   MUST NOT be used to verify signatures on certificates or CRLs unless
   the corresponding keyCertSign or cRLSign bit is set.  If the subject
   public key is only to be used for verifying signatures on
   certificates and/or CRLs, then the digitalSignature and
   nonRepudiation bits SHOULD NOT be set.  However, the digitalSignature
   and/or nonRepudiation bits MAY be set in addition to the keyCertSign
   and/or cRLSign bits if the subject public key is to be used to verify
   signatures on certificates and/or CRLs as well as other objects.

RFC 5280 4.2.1.12:
   If a certificate contains both a key usage extension and an extended
   key usage extension, then both extensions MUST be processed
   independently and the certificate MUST only be used for a purpose
   consistent with both extensions.  If there is no purpose consistent
   with both extensions, then the certificate MUST NOT be used for any
   purpose.
-/
/-- When key usage is present the key verifies CRL signatures only with
cRLSign set (4.2.1.3); never when the certificate "MUST NOT be used for any
purpose" (4.2.1.12). -/
def MayVerifyCrlSignatures (C : PurposeConsistency) (p : Parsed) : Prop :=
  (p.keyUsagePresent → p.keyUsageBit bitCrlSign) ∧ ¬ MustNotBeUsed C p

/- RFC text (verbatim):
RFC 5280 4.2.1.12:
   If the extension is present, then the certificate MUST only be used
   for one of the purposes indicated.  If multiple purposes are
   indicated the application need not recognize all purposes indicated,
   as long as the intended purpose is present.  Certificate using
   applications MAY require that the extended key usage extension be
   present and that a particular purpose be indicated in order for the
   certificate to be acceptable to that application.

RFC 5280 4.2.1.12:
   If a certificate contains both a key usage extension and an extended
   key usage extension, then both extensions MUST be processed
   independently and the certificate MUST only be used for a purpose
   consistent with both extensions.  If there is no purpose consistent
   with both extensions, then the certificate MUST NOT be used for any
   purpose.
-/
/-- 4.2.1.12: with extended key usage present the certificate MUST only be
used for an indicated purpose: a purpose that is neither listed nor covered
by anyExtendedKeyUsage must be refused. With key usage also present, "the
certificate MUST only be used for a purpose consistent with both
extensions". -/
def PurposeMustBeRefused (C : PurposeConsistency) (p : Parsed) (purpose : Oid) : Prop :=
  (∃ ps, p.HasV (.extKeyUsage ps) ∧ purpose ∉ ps ∧ oidAnyExtendedKeyUsage ∉ ps) ∨
  (p.keyUsagePresent ∧ p.extKeyUsagePresent ∧ ¬ ConsistentWithBoth C p purpose)

/- RFC text (verbatim):
RFC 5280 4.2.1.12:
   If the extension is present, then the certificate MUST only be used
   for one of the purposes indicated.  If multiple purposes are
   indicated the application need not recognize all purposes indicated,
   as long as the intended purpose is present.  Certificate using
   applications MAY require that the extended key usage extension be
   present and that a particular purpose be indicated in order for the
   certificate to be acceptable to that application.

RFC 5280 4.2.1.12:
   If a CA includes extended key usages to satisfy such applications,
   but does not wish to restrict usages of the key, the CA can include
   the special KeyPurposeId anyExtendedKeyUsage in addition to the
   particular key purposes required by the applications.  Conforming CAs
   SHOULD NOT mark this extension as critical if the anyExtendedKeyUsage
   KeyPurposeId is present.  Applications that require the presence of a
   particular purpose MAY reject certificates that include the
   anyExtendedKeyUsage OID but not the particular OID expected for the
   application.
-/
/-- 4.2.1.12: "Certificate using applications MAY require that the extended
key usage extension be present and that a particular purpose be indicated
in order for the certificate to be acceptable to that application", and
"Applications that require the presence of a particular purpose MAY reject
certificates that include the anyExtendedKeyUsage OID but not the
particular OID expected for the application". Such an application may
refuse a certificate without the extension, or whose extension does not
list the purpose itself. -/
def PurposeMayBeRefused (C : PurposeConsistency) (p : Parsed) (purpose : Oid) : Prop :=
  PurposeMustBeRefused C p purpose ∨ ¬ p.extKeyUsagePresent ∨
  ∃ ps, p.HasV (.extKeyUsage ps) ∧ purpose ∉ ps

/- RFC text (verbatim):
RFC 5280 4.2.1.3:
      id-ce-keyUsage OBJECT IDENTIFIER ::=  { id-ce 15 }

      KeyUsage ::= BIT STRING {
           digitalSignature        (0),
           nonRepudiation          (1), -- recent editions of X.509 have
                                -- renamed this bit to contentCommitment
           keyEncipherment         (2),
           dataEncipherment        (3),
           keyAgreement            (4),
           keyCertSign             (5),
           cRLSign                 (6),
           encipherOnly            (7),
           decipherOnly            (8) }
-/
/-- Operations distinguished by the key usage bits (4.2.1.3). The two
agreement directions make encipherOnly and decipherOnly restrictions
observable independently of an application's EKU purpose vocabulary. -/
inductive KeyOperation where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The digitalSignature bit is asserted when the subject public key
        is used for verifying digital signatures, other than signatures on
        certificates (bit 5) and CRLs (bit 6), such as those used in an
        entity authentication service, a data origin authentication
        service, and/or an integrity service.
  -/
  | digitalSignature
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The nonRepudiation bit is asserted when the subject public key is
        used to verify digital signatures, other than signatures on
        certificates (bit 5) and CRLs (bit 6), used to provide a non-
        repudiation service that protects against the signing entity
        falsely denying some action.  In the case of later conflict, a
        reliable third party may determine the authenticity of the signed
        data.  (Note that recent editions of X.509 have renamed the
        nonRepudiation bit to contentCommitment.)
  -/
  | nonRepudiation
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The keyEncipherment bit is asserted when the subject public key is
        used for enciphering private or secret keys, i.e., for key
        transport.  For example, this bit shall be set when an RSA public
        key is to be used for encrypting a symmetric content-decryption
        key or an asymmetric private key.
  -/
  | keyEncipherment
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The dataEncipherment bit is asserted when the subject public key
        is used for directly enciphering raw user data without the use of
        an intermediate symmetric cipher.  Note that the use of this bit
        is extremely uncommon; almost all applications use key transport
        or key agreement to establish a symmetric key.
  -/
  | dataEncipherment
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The keyAgreement bit is asserted when the subject public key is
        used for key agreement.  For example, when a Diffie-Hellman key is
        to be used for key management, then this bit is set.

  RFC 5280 4.2.1.3:
        The meaning of the encipherOnly bit is undefined in the absence of
        the keyAgreement bit.  When the encipherOnly bit is asserted and
        the keyAgreement bit is also set, the subject public key may be
        used only for enciphering data while performing key agreement.

  RFC 5280 4.2.1.3:
        The meaning of the decipherOnly bit is undefined in the absence of
        the keyAgreement bit.  When the decipherOnly bit is asserted and
        the keyAgreement bit is also set, the subject public key may be
        used only for deciphering data while performing key agreement.
  -/
  | agreementEncipher
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The keyAgreement bit is asserted when the subject public key is
        used for key agreement.  For example, when a Diffie-Hellman key is
        to be used for key management, then this bit is set.

  RFC 5280 4.2.1.3:
        The meaning of the encipherOnly bit is undefined in the absence of
        the keyAgreement bit.  When the encipherOnly bit is asserted and
        the keyAgreement bit is also set, the subject public key may be
        used only for enciphering data while performing key agreement.

  RFC 5280 4.2.1.3:
        The meaning of the decipherOnly bit is undefined in the absence of
        the keyAgreement bit.  When the decipherOnly bit is asserted and
        the keyAgreement bit is also set, the subject public key may be
        used only for deciphering data while performing key agreement.
  -/
  | agreementDecipher
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The keyCertSign bit is asserted when the subject public key is
        used for verifying signatures on public key certificates.  If the
        keyCertSign bit is asserted, then the cA bit in the basic
        constraints extension (Section 4.2.1.9) MUST also be asserted.
  -/
  | certificateSignature
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The cRLSign bit is asserted when the subject public key is used
        for verifying signatures on certificate revocation lists (e.g.,
        CRLs, delta CRLs, or ARLs).
  -/
  | crlSignature
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 4.2.1.3:
      id-ce-keyUsage OBJECT IDENTIFIER ::=  { id-ce 15 }

      KeyUsage ::= BIT STRING {
           digitalSignature        (0),
           nonRepudiation          (1), -- recent editions of X.509 have
                                -- renamed this bit to contentCommitment
           keyEncipherment         (2),
           dataEncipherment        (3),
           keyAgreement            (4),
           keyCertSign             (5),
           cRLSign                 (6),
           encipherOnly            (7),
           decipherOnly            (8) }

RFC 5280 4.2.1.3:
      The meaning of the encipherOnly bit is undefined in the absence of
      the keyAgreement bit.  When the encipherOnly bit is asserted and
      the keyAgreement bit is also set, the subject public key may be
      used only for enciphering data while performing key agreement.

RFC 5280 4.2.1.3:
      The meaning of the decipherOnly bit is undefined in the absence of
      the keyAgreement bit.  When the decipherOnly bit is asserted and
      the keyAgreement bit is also set, the subject public key may be
      used only for deciphering data while performing key agreement.

RFC 5280 4.2.1.3:
   This profile does not restrict the combinations of bits that may be
   set in an instantiation of the keyUsage extension.  However,
   appropriate values for keyUsage extensions for particular algorithms
   are specified in [RFC3279], [RFC4055], and [RFC4491].  When the
   keyUsage extension appears in a certificate, at least one of the bits
   MUST be set to 1.
-/
/-- 4.2.1.3: each operation uses its designated bit. When keyAgreement is
asserted, encipherOnly excludes deciphering and decipherOnly excludes
enciphering. Their meaning without keyAgreement is undefined, so neither
bit grants key agreement use by itself. Absence of keyUsage imposes no
restriction from that extension. This is a usage predicate, not an extra
restriction on which bit combinations may be issued. -/
def KeyUsageAllows (p : Parsed) (op : KeyOperation) : Prop :=
  ∀ bs, p.HasV (.keyUsage bs) →
    match op with
    | .digitalSignature => bs.getD 0 false = true
    | .nonRepudiation => bs.getD 1 false = true
    | .keyEncipherment => bs.getD 2 false = true
    | .dataEncipherment => bs.getD 3 false = true
    | .agreementEncipher => bs.getD 4 false = true ∧ bs.getD 8 false = false
    | .agreementDecipher => bs.getD 4 false = true ∧ bs.getD 7 false = false
    | .certificateSignature => bs.getD 5 false = true
    | .crlSignature => bs.getD 6 false = true

/- RFC text (verbatim):
RFC 5280 4.2.1.3:
   If the keyUsage extension is present, then the subject public key
   MUST NOT be used to verify signatures on certificates or CRLs unless
   the corresponding keyCertSign or cRLSign bit is set.  If the subject
   public key is only to be used for verifying signatures on
   certificates and/or CRLs, then the digitalSignature and
   nonRepudiation bits SHOULD NOT be set.  However, the digitalSignature
   and/or nonRepudiation bits MAY be set in addition to the keyCertSign
   and/or cRLSign bits if the subject public key is to be used to verify
   signatures on certificates and/or CRLs as well as other objects.

RFC 5280 4.2.1.9:
   The cA boolean indicates whether the certified public key may be used
   to verify certificate signatures.  If the cA boolean is not asserted,
   then the keyCertSign bit in the key usage extension MUST NOT be
   asserted.  If the basic constraints extension is not present in a
   version 3 certificate, or the extension is present but the cA boolean
   is not asserted, then the certified public key MUST NOT be used to
   verify certificate signatures.

RFC 5280 4.2.1.12:
   If a certificate contains both a key usage extension and an extended
   key usage extension, then both extensions MUST be processed
   independently and the certificate MUST only be used for a purpose
   consistent with both extensions.  If there is no purpose consistent
   with both extensions, then the certificate MUST NOT be used for any
   purpose.
-/
/-- 4.2.1.3, 4.2.1.9, 4.2.1.12: permission for a particular operation
and application purpose requires both independent restrictions, including
basic constraints when verifying certificate signatures. -/
def KeyUseAllowed (C : PurposeConsistency) (p : Parsed) (op : KeyOperation) (purpose : Oid) : Prop :=
  purpose.valid ∧ KeyUsageAllows p op ∧ ConsistentWithBoth C p purpose ∧
    (op = .certificateSignature → MayVerifyCertSignatures C p) ∧
    (op = .crlSignature → MayVerifyCrlSignatures C p)

/-! ### What a name constraint permits and excludes (4.2.1.10)

Section 4.2.1.10 defines, for one constraint and one name, whether the name
lies in the constraint's subtree, and which names of a certificate the
constraints apply to. Name comparison follows section 7, to which 4.2.1.10
refers ("Additional rules for encoding and processing name constraints are
specified in Section 7"). -/

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   DNS name restrictions are expressed as host.example.com.  Any DNS
   name that can be constructed by simply adding zero or more labels to
   the left-hand side of the name satisfies the name constraint.  For
   example, www.host.example.com would satisfy the constraint but
   host1.example.com would not.
-/
/-- A non-empty run of non-empty labels joined by dots: what "adding one or
more labels to the left-hand side" of a name adds, before the joining dot. -/
def Labels (pre : List Nat) : Prop :=
  ∃ ls : List (List Nat), ls ≠ [] ∧ (∀ l ∈ ls, l ≠ [] ∧ 46 ∉ l) ∧ pre = [46].intercalate ls

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   DNS name restrictions are expressed as host.example.com.  Any DNS
   name that can be constructed by simply adding zero or more labels to
   the left-hand side of the name satisfies the name constraint.  For
   example, www.host.example.com would satisfy the constraint but
   host1.example.com would not.

RFC 9549 2.3:
   |  When comparing DNS names for equality, conforming implementations
   |  MUST perform a case-insensitive exact match on the entire DNS
   |  name.  When evaluating name constraints, conforming
   |  implementations MUST perform a case-insensitive exact match on a
   |  label-by-label basis.  As noted in Section 4.2.1.10, any DNS name
   |  that may be constructed by adding labels to the left-hand side of
   |  the domain name given as the constraint is considered to fall
   |  within the indicated subtree.
-/
/-- dNSName constraint `c` is satisfied by name `n`: "Any DNS name that can
be constructed by simply adding zero or more labels to the left-hand side of
the name satisfies the name constraint" (4.2.1.10), comparing "a
case-insensitive exact match on a label-by-label basis" (7.2). -/
def DnsWithin (n c : List Nat) : Prop :=
  CiEq n c ∨ ∃ pre, Labels pre ∧ n.map foldCase = pre ++ [46] ++ c.map foldCase

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   For URIs, the constraint applies to the host part of the name.  The
   constraint MUST be specified as a fully qualified domain name and MAY
   specify a host or a domain.  Examples would be "host.example.com" and
   ".example.com".  When the constraint begins with a period, it MAY be
   expanded with one or more labels.  That is, the constraint
   ".example.com" is satisfied by both host.example.com and
   my.host.example.com.  However, the constraint ".example.com" is not
   satisfied by "example.com".  When the constraint does not begin with
   a period, it specifies a host.  If a constraint is applied to the
   uniformResourceIdentifier name form and a subsequent certificate
   includes a subjectAltName extension with a uniformResourceIdentifier
   that does not include an authority component with a host name
   specified as a fully qualified domain name (e.g., if the URI either
   does not include an authority component or includes an authority
   component in which the host name is specified as an IP address), then
   the application MUST reject the certificate.

RFC 9549 2.2:
   NEW

   |  A name constraint for Internet mail addresses MAY specify all
   |  addresses at a particular host or all mailboxes in a domain.  To
   |  indicate all Internet mail addresses on a particular host, the
   |  constraint is specified as the host name.  For example, the
   |  constraint "example.com" is satisfied by any mail address at the
   |  host "example.com".  To specify any address within a domain, the
   |  constraint is specified with a leading period (as with URIs).  For
   |  example, ".example.com" indicates all the Internet mail addresses
   |  in the domain "example.com" but not Internet mail addresses on the
   |  host "example.com".

RFC 9549 2.5:
   |  7.5.1.  Local-Part Contains Only ASCII Characters
   |
   |  Two email addresses are considered to match if:
   |
   |  1)  The local-part of each name is an exact match, AND
   |
   |  2)  The host-part of each name matches using a case-insensitive
   |      ASCII comparison.
-/
/-- A host constraint for URIs and the host forms of rfc822Name constraints
(4.2.1.10): with a leading period it is a domain, satisfied by a host made
by adding one or more labels on the left ("the constraint \".example.com\"
is satisfied by both host.example.com and my.host.example.com. However, the
constraint \".example.com\" is not satisfied by \"example.com\""); without
one it is a single host. Hosts compare case-insensitively (7.4 step 2,
7.5). -/
def HostWithin (h c : List Nat) : Prop :=
  (∃ r, c = 46 :: r ∧ ∃ pre, Labels pre ∧ h.map foldCase = pre ++ [46] ++ r.map foldCase) ∨
  (c.head? ≠ some 46 ∧ CiEq h c)

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   A name constraint for Internet mail addresses MAY specify a
   particular mailbox, all addresses at a particular host, or all
   mailboxes in a domain.  To indicate a particular mailbox, the
   constraint is the complete mail address.  For example,
   "root@example.com" indicates the root mailbox on the host
   "example.com".  To indicate all Internet mail addresses on a
   particular host, the constraint is specified as the host name.  For
   example, the constraint "example.com" is satisfied by any mail
   address at the host "example.com".  To specify any address within a
   domain, the constraint is specified with a leading period (as with
   URIs).  For example, ".example.com" indicates all the Internet mail
   addresses in the domain "example.com", but not Internet mail
   addresses on the host "example.com".

RFC 9549 2.2:
   NEW

   |  A name constraint for Internet mail addresses MAY specify all
   |  addresses at a particular host or all mailboxes in a domain.  To
   |  indicate all Internet mail addresses on a particular host, the
   |  constraint is specified as the host name.  For example, the
   |  constraint "example.com" is satisfied by any mail address at the
   |  host "example.com".  To specify any address within a domain, the
   |  constraint is specified with a leading period (as with URIs).  For
   |  example, ".example.com" indicates all the Internet mail addresses
   |  in the domain "example.com" but not Internet mail addresses on the
   |  host "example.com".

RFC 9549 2.5:
   |  7.5.1.  Local-Part Contains Only ASCII Characters
   |
   |  Two email addresses are considered to match if:
   |
   |  1)  The local-part of each name is an exact match, AND
   |
   |  2)  The host-part of each name matches using a case-insensitive
   |      ASCII comparison.
-/
/-- rfc822Name constraint `c` is satisfied by mailbox `n` (4.2.1.10): a
constraint holding "@" is "the complete mail address" of one mailbox, which
matches when "the local-part of each name is an exact match, AND the
host-part of each name matches using a case-insensitive ASCII comparison"
(7.5); a constraint without "@" is a host ("all Internet mail addresses on a
particular host") or, with a leading period, a domain ("all the Internet
mail addresses in the domain \"example.com\", but not Internet mail
addresses on the host \"example.com\""). -/
def Rfc822Within (n c : List Nat) : Prop :=
  ∃ lp d, n = lp ++ [64] ++ d ∧ LocalPart lp ∧ MailDomain d ∧
    ((∃ clp cd, c = clp ++ [64] ++ cd ∧ LocalPart clp ∧ MailDomain cd ∧ lp = clp ∧ CiEq d cd) ∨
     (64 ∉ c ∧ HostWithin d c))

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   For URIs, the constraint applies to the host part of the name.  The
   constraint MUST be specified as a fully qualified domain name and MAY
   specify a host or a domain.  Examples would be "host.example.com" and
   ".example.com".  When the constraint begins with a period, it MAY be
   expanded with one or more labels.  That is, the constraint
   ".example.com" is satisfied by both host.example.com and
   my.host.example.com.  However, the constraint ".example.com" is not
   satisfied by "example.com".  When the constraint does not begin with
   a period, it specifies a host.  If a constraint is applied to the
   uniformResourceIdentifier name form and a subsequent certificate
   includes a subjectAltName extension with a uniformResourceIdentifier
   that does not include an authority component with a host name
   specified as a fully qualified domain name (e.g., if the URI either
   does not include an authority component or includes an authority
   component in which the host name is specified as an IP address), then
   the application MUST reject the certificate.
-/
/-- URI `s` has an authority component whose host `h` is a fully qualified
domain name (4.2.1.10: not absent, not an IP address). -/
def UriFqdnHost (s h : List Nat) : Prop :=
  ∃ sch a p q f, s = sch ++ [58, 47, 47] ++ a ++ p ++ q ++ f ∧ Scheme sch ∧
    Authority (fun x => x = h) a ∧ PathAbempty p ∧
    (q = [] ∨ ∃ q', q = 63 :: q' ∧ QueryOrFragment q') ∧
    (f = [] ∨ ∃ f', f = 35 :: f' ∧ QueryOrFragment f') ∧
    DnsSubdomain h ∧ ¬ IPv4address h

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   The syntax of iPAddress MUST be as described in Section 4.2.1.6 with
   the following additions specifically for name constraints.  For IPv4
   addresses, the iPAddress field of GeneralName MUST contain eight (8)
   octets, encoded in the style of RFC 4632 (CIDR) to represent an
   address range [RFC4632].  For IPv6 addresses, the iPAddress field
   MUST contain 32 octets similarly encoded.  For example, a name
   constraint for "class C" subnet 192.0.2.0 is represented as the
   octets C0 00 02 00 FF FF FF 00, representing the CIDR notation
   192.0.2.0/24 (mask 255.255.255.0).

RFC 4632 3.1:
   In the simplest sense, the change from Class A/B/C network numbers to
   classless prefixes is to make explicit which bits in a 32-bit IPv4
   address are interpreted as the network number (or prefix) associated
   with a site and which are the used to number individual end systems
   within the site.  In CIDR notation, a prefix is shown as a 4-octet
   quantity, just like a traditional IPv4 address or network number,
   followed by the "/" (slash) character, followed by a decimal value
   between 0 and 32 that describes the number of significant bits.

RFC 4632 3.1:
   For example, the legacy "Class B" network 172.16.0.0, with an implied
   network mask of 255.255.0.0, is defined as the prefix 172.16.0.0/16,
   the "/16" indicating that the mask to extract the network portion of
   the prefix is a 32-bit value where the most significant 16 bits are
   ones and the least significant 16 bits are zeros.  Similarly, the
   legacy "Class C" network number 192.168.99.0 is defined as the prefix
   192.168.99.0/24; the most significant 24 bits are ones and the least
   significant 8 bits are zeros.
-/
/-- iPAddress constraint `c` (an address, then a CIDR mask of the same
length, RFC 4632) is satisfied by address `n` of the same family: the two
agree on every bit the mask sets (4.2.1.10). -/
def IpWithin (n c : Bytes) : Prop :=
  (n.length = 4 ∨ n.length = 16) ∧ c.length = 2 * n.length ∧
  ∀ i, i < n.length →
    n.getD i 0 &&& c.getD (n.length + i) 0 = c.getD i 0 &&& c.getD (n.length + i) 0

/- RFC text (verbatim):
RFC 5280 7.1:
   Two naming attributes match if the attribute types are the same and
   the values of the attributes are an exact match after processing with
   the string preparation algorithm.  Two relative distinguished names
   RDN1 and RDN2 match if they have the same number of naming attributes
   and for each naming attribute in RDN1 there is a matching naming
   attribute in RDN2.  Two distinguished names DN1 and DN2 match if they
   have the same number of RDNs, for each RDN in DN1 there is a matching
   RDN in DN2, and the matching RDNs appear in the same order in both
   DNs.  A distinguished name DN1 is within the subtree defined by the
   distinguished name DN2 if DN1 contains at least as many RDNs as DN2,
   and DN1 and DN2 are a match when trailing RDNs in DN1 are ignored.
-/
/-- 7.1: "A distinguished name DN1 is within the subtree defined by the
distinguished name DN2 if DN1 contains at least as many RDNs as DN2, and DN1
and DN2 are a match when trailing RDNs in DN1 are ignored." -/
def DnWithin (M : NameMatching) (n c : DName) : Prop :=
  c.length ≤ n.length ∧ DnMatch M (n.take c.length) c

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   The name constraints extension, which MUST be used only in a CA
   certificate, indicates a name space within which all subject names in
   subsequent certificates in a certification path MUST be located.
   Restrictions apply to the subject distinguished name and apply to
   subject alternative names.  Restrictions apply only when the
   specified name form is present.  If no name of the type is in the
   certificate, the certificate is acceptable.

RFC 5280 4.2.1.10:
   Restrictions of the form directoryName MUST be applied to the subject
   field in the certificate (when the certificate includes a non-empty
   subject field) and to any names of type directoryName in the
   subjectAltName extension.  Restrictions of the form x400Address MUST
   be applied to any names of type x400Address in the subjectAltName
   extension.

RFC 5280 4.2.1.10:
   Additional rules for encoding and processing name constraints are
   specified in Section 7.

RFC 5280 4.2.1.10:
   The syntax and semantics for name constraints for otherName,
   ediPartyName, and registeredID are not defined by this specification,
   however, syntax and semantics for name constraints for other name
   forms may be specified in other documents.
-/
/-- Name `g` lies in the subtree whose base is `c` (minimum zero, maximum
absent). A name and a base of different forms never match: "Restrictions
apply only when the specified name form is present" (4.2.1.10). A URI
matches through its host; a URI without a fully qualified host matches no
URI constraint (and is rejected by `NameConstraintsMustReject`). -/
def Within (M : NameMatching) : GeneralName → GeneralName → Prop
  | .dNSName n, .dNSName c => DnsWithin n.codes c.codes
  | .rfc822Name n, .rfc822Name c => Rfc822Within n.codes c.codes
  | .uniformResourceIdentifier n, .uniformResourceIdentifier c =>
    ∃ h, UriFqdnHost n.codes h ∧ HostWithin h c.codes
  | .iPAddress n, .iPAddress c => IpWithin n c
  | .directoryName n, .directoryName c => DnWithin M n c
  | g, c =>
    g.form = c.form ∧
    (g.form = .otherName ∨ g.form = .x400Address ∨ g.form = .ediPartyName ∨ g.form = .registeredID) ∧
    M.otherWithin g c

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   Within this profile, the minimum and maximum fields are not used with
   any name forms, thus, the minimum MUST be zero, and maximum MUST be
   absent.  However, if an application encounters a critical name
   constraints extension that specifies other values for minimum or
   maximum for a name form that appears in a subsequent certificate, the
   application MUST either process these fields or reject the
   certificate.

RFC 5280 4.2.1.10:
      GeneralSubtree ::= SEQUENCE {
           base                    GeneralName,
           minimum         [0]     BaseDistance DEFAULT 0,
           maximum         [1]     BaseDistance OPTIONAL }

      BaseDistance ::= INTEGER (0..MAX)
-/
def GeneralSubtree.Unbounded (t : GeneralSubtree) : Prop := t.minimum = 0 ∧ t.maximum = none

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   Within this profile, the minimum and maximum fields are not used with
   any name forms, thus, the minimum MUST be zero, and maximum MUST be
   absent.  However, if an application encounters a critical name
   constraints extension that specifies other values for minimum or
   maximum for a name form that appears in a subsequent certificate, the
   application MUST either process these fields or reject the
   certificate.
-/
/-- Name `g` lies in subtree `t`. -/
def SubtreeWithin (M : NameMatching) (g : GeneralName) (t : GeneralSubtree) : Prop :=
  (t.Unbounded ∧ Within M g t.base) ∨ (¬ t.Unbounded ∧ M.boundedWithin g t)

/-! #### Internationalized mail addresses (RFC 9549 2.2, RFC 9598 3, 5, 6)

RFC 9598 places an address whose local part is not ASCII in an
SmtpUTF8Mailbox otherName, and its section 6 updates the RFC 5280 name
constraints "to extend rfc822Name name constraints to SmtpUTF8Mailbox
subjectAltNames" (RFC 9598 6); RFC 9549 2.2 "allows name constraints to
apply to email addresses in rfc822Name and SmtpUTF8Mailbox". An application
follows that profile when it processes the SmtpUTF8Mailbox otherName at
`.constraint` (`Recognition.SmtpUtf8Aware`, RFC 9598 6's
"SmtpUTF8Mailbox-aware path validators"); otherwise RFC 5280 4.2.1.10 and
7.5 alone apply, with their particular-mailbox branch (`Rfc822Within`). -/

/- RFC text (verbatim):
RFC 9598 6:
   This section updates Section 4.2.1.10 of [RFC5280] to extend
   rfc822Name name constraints to SmtpUTF8Mailbox subjectAltNames.
   SmtpUTF8Mailbox-aware path validators will apply name constraint
   comparison to the subject distinguished name and both forms of
   subject alternative names, rfc822Name and SmtpUTF8Mailbox.
-/
/-- The application follows RFC 9598 for mail name constraints. -/
def Recognition.SmtpUtf8Aware (R : Recognition) : Prop :=
  R.processesOtherName .constraint oidSmtpUTF8Mailbox = true

/- No RFC rule: decidability of the test above -/
instance (R : Recognition) : Decidable R.SmtpUtf8Aware :=
  inferInstanceAs (Decidable (_ = true))

/- RFC text (verbatim):
RFC 9549 2.2:
   This update removes the ability to include constraints for a
   particular mailbox.  This capability was not used, and removing it
   allows name constraints to apply to email addresses in rfc822Name and
   SmtpUTF8Mailbox [RFC8398] within otherName.

RFC 9598 6:
   This section updates Section 4.2.1.10 of [RFC5280] to extend
   rfc822Name name constraints to SmtpUTF8Mailbox subjectAltNames.
   SmtpUTF8Mailbox-aware path validators will apply name constraint
   comparison to the subject distinguished name and both forms of
   subject alternative names, rfc822Name and SmtpUTF8Mailbox.

RFC 9598 6:
   Both rfc822Name and SmtpUTF8Mailbox subject alternative names
   represent the same underlying email address namespace.  Since legacy
   Certification Authorities (CAs) constrained to issue certificates for
   a specific set of domains would lack corresponding UTF-8 constraints,
   [RFC9549] updates, modifies, and extends rfc822Name name constraints
   defined in [RFC5280] to cover SmtpUTF8Mailbox subject alternative
   names.  This ensures that the introduction of SmtpUTF8Mailbox does
   not violate existing name constraints.  Since it is not valid to
   include non-ASCII UTF-8 characters in the Local-part of rfc822Name
   name constraints, and since name constraints that include a Local-
   part are rarely, if at all, used in practice, name constraints
   updated in [RFC9549] allow the forms that represent all addresses at
   a host, or all mailboxes in a domain and deprecates rfc822Name name
   constraints that represent a particular mailbox.  That is, rfc822Name
   constraints with a Local-part SHOULD NOT be used.
-/
/-- The Internet mail address name `g` gives mail name constraints: every
rfc822Name, and an SmtpUTF8Mailbox when the application follows RFC 9598. -/
def Recognition.MailAddress (R : Recognition) (g : GeneralName) : Option (List Nat) :=
  match g with
  | .rfc822Name s => some s.codes
  | _ =>
    match g.smtpUtf8Mailbox? with
    | some c => if R.SmtpUtf8Aware then some c.codes else none
    | none => none

/- RFC text (verbatim):
RFC 9598 6:
   This section updates Section 4.2.1.10 of [RFC5280] to extend
   rfc822Name name constraints to SmtpUTF8Mailbox subjectAltNames.
   SmtpUTF8Mailbox-aware path validators will apply name constraint
   comparison to the subject distinguished name and both forms of
   subject alternative names, rfc822Name and SmtpUTF8Mailbox.
-/
/-- The name form whose constraints apply to `g`: rfc822Name for a mail
address (RFC 9598 6), otherwise its own form (4.2.1.10). -/
def Recognition.ConstraintForm (R : Recognition) (g : GeneralName) : NameForm :=
  if (R.MailAddress g).isSome then .rfc822Name else g.form

/- RFC text (verbatim):
RFC 9598 6:
   Constraint comparison with SmtpUTF8Mailbox subjectAltName starts with
   the setup steps defined in Section 5.  Setup converts the inputs of
   the comparison (which is one of a subject distinguished name, an
   rfc822Name, or an SmtpUTF8Mailbox subjectAltName, and one of an
   rfc822Name name constraint) to constraint comparison form.  For both
   the name constraint and the subject, this will convert all A-labels
   and NR-LDH labels to lowercase.  Strip the Local-part and "@"
   separator from each rfc822Name and SmtpUTF8Mailbox, which leaves just
   the domain part.  After setup, follow the comparison steps defined in
   Section 4.2.1.10 of [RFC5280] as follows.  If the resulting name
   constraint domain starts with a "." character, then for the name
   constraint to match, a suffix of the resulting subject alternative
   name domain MUST match the name constraint (including the leading
   ".") octet for octet.  If the resulting name constraint domain does
   not start with a "." character, then for the name constraint to
   match, the entire resulting subject alternative name domain MUST
   match the name constraint octet for octet.
-/
/-- RFC 9598 6, step 2: "Strip the Local-part and "@" separator from each
rfc822Name and SmtpUTF8Mailbox, which leaves just the domain part." `d` is
what follows the last "@", or all of `s` when it has none. -/
def MailDomainPart (s d : List Nat) : Prop :=
  (∃ lp, s = lp ++ [64] ++ d ∧ 64 ∉ d) ∨ (64 ∉ s ∧ d = s)

/- RFC text (verbatim):
RFC 9598 6:
   Both rfc822Name and SmtpUTF8Mailbox subject alternative names
   represent the same underlying email address namespace.  Since legacy
   Certification Authorities (CAs) constrained to issue certificates for
   a specific set of domains would lack corresponding UTF-8 constraints,
   [RFC9549] updates, modifies, and extends rfc822Name name constraints
   defined in [RFC5280] to cover SmtpUTF8Mailbox subject alternative
   names.  This ensures that the introduction of SmtpUTF8Mailbox does
   not violate existing name constraints.  Since it is not valid to
   include non-ASCII UTF-8 characters in the Local-part of rfc822Name
   name constraints, and since name constraints that include a Local-
   part are rarely, if at all, used in practice, name constraints
   updated in [RFC9549] allow the forms that represent all addresses at
   a host, or all mailboxes in a domain and deprecates rfc822Name name
   constraints that represent a particular mailbox.  That is, rfc822Name
   constraints with a Local-part SHOULD NOT be used.

RFC 9598 6:
   Constraint comparison with SmtpUTF8Mailbox subjectAltName starts with
   the setup steps defined in Section 5.  Setup converts the inputs of
   the comparison (which is one of a subject distinguished name, an
   rfc822Name, or an SmtpUTF8Mailbox subjectAltName, and one of an
   rfc822Name name constraint) to constraint comparison form.  For both
   the name constraint and the subject, this will convert all A-labels
   and NR-LDH labels to lowercase.  Strip the Local-part and "@"
   separator from each rfc822Name and SmtpUTF8Mailbox, which leaves just
   the domain part.  After setup, follow the comparison steps defined in
   Section 4.2.1.10 of [RFC5280] as follows.  If the resulting name
   constraint domain starts with a "." character, then for the name
   constraint to match, a suffix of the resulting subject alternative
   name domain MUST match the name constraint (including the leading
   ".") octet for octet.  If the resulting name constraint domain does
   not start with a "." character, then for the name constraint to
   match, the entire resulting subject alternative name domain MUST
   match the name constraint octet for octet.

RFC 9598 3:
   This document further refines internationalized Mailbox ABNF rules as
   described in [RFC6531] and calls this SmtpUTF8Mailbox.  In
   SmtpUTF8Mailbox, labels that include non-ASCII characters MUST be
   stored in A-label (rather than U-label) form [RFC5890].  This
   restriction reduces complexity for implementations of the
   certification path validation algorithm defined in Section 6 of
   [RFC5280].  In SmtpUTF8Mailbox, domain labels that solely use ASCII
   characters (meaning neither A- nor U-labels) SHALL use NR-LDH
   restrictions as specified by Section 2.3.1 of [RFC5890].  NR-LDH
   stands for "Non-Reserved Letters Digits Hyphen" and is the set of LDH
   labels that do not have "--" characters in the third and forth
   character positions, which excludes "tagged domain names" such as
   A-labels.  To facilitate octet-for-octet comparisons of
   SmtpUTF8Mailbox values, all NR-LDH and A-label labels that constitute
   the domain part SHALL only be encoded with lowercase letters.
   Consistent with the treatment of rfc822Name in [RFC5280],
   SmtpUTF8Mailbox is an envelope Mailbox and has no phrase (such as a
   common name) before it, has no comment (text surrounded in
   parentheses) after it, and is not surrounded by "<" and ">"
   characters.
-/
/-- An RFC 9598 application: mail constraint `c` is satisfied by mail
address `n`, local parts stripped from both (RFC 9598 6, step 2). With a
leading "." "a suffix of the resulting subject alternative name domain MUST
match the name constraint (including the leading ".")", otherwise "the
entire resulting subject alternative name domain MUST match the name
constraint octet for octet", after step 1 lowercases the A-labels and
NR-LDH labels of both (`HostWithin` compares case-insensitively). The
address's domain is in A-labels and NR-LDH labels (RFC 9598 3, 4; RFC 9549
2.5), the `MailDomain` syntax; a domain in U-labels matches nothing. The
local part is not compared: a constraint for "a particular mailbox" is
removed by RFC 9549 2.2 and "SHOULD NOT be used" (RFC 9598 6). -/
def MailWithin9598 (n c : List Nat) : Prop :=
  ∃ lp d cd, n = lp ++ [64] ++ d ∧ lp ≠ [] ∧ 64 ∉ d ∧ MailDomain d ∧
    MailDomainPart c cd ∧ HostWithin d cd

/- RFC text (verbatim):
RFC 9598 6:
   This section updates Section 4.2.1.10 of [RFC5280] to extend
   rfc822Name name constraints to SmtpUTF8Mailbox subjectAltNames.
   SmtpUTF8Mailbox-aware path validators will apply name constraint
   comparison to the subject distinguished name and both forms of
   subject alternative names, rfc822Name and SmtpUTF8Mailbox.

RFC 9598 6:
   Constraint comparison with SmtpUTF8Mailbox subjectAltName starts with
   the setup steps defined in Section 5.  Setup converts the inputs of
   the comparison (which is one of a subject distinguished name, an
   rfc822Name, or an SmtpUTF8Mailbox subjectAltName, and one of an
   rfc822Name name constraint) to constraint comparison form.  For both
   the name constraint and the subject, this will convert all A-labels
   and NR-LDH labels to lowercase.  Strip the Local-part and "@"
   separator from each rfc822Name and SmtpUTF8Mailbox, which leaves just
   the domain part.  After setup, follow the comparison steps defined in
   Section 4.2.1.10 of [RFC5280] as follows.  If the resulting name
   constraint domain starts with a "." character, then for the name
   constraint to match, a suffix of the resulting subject alternative
   name domain MUST match the name constraint (including the leading
   ".") octet for octet.  If the resulting name constraint domain does
   not start with a "." character, then for the name constraint to
   match, the entire resulting subject alternative name domain MUST
   match the name constraint octet for octet.
-/
/-- Name `g` lies in subtree `t`, for application `R`: in an RFC 9598
application a mail address and an rfc822Name subtree compare by
`MailWithin9598`; every other pair, and every pair in an application that
does not follow RFC 9598, by `SubtreeWithin`. -/
def Recognition.InSubtree (R : Recognition) (M : NameMatching) (g : GeneralName)
    (t : GeneralSubtree) : Prop :=
  match R.MailAddress g, t.base with
  | some n, .rfc822Name c =>
    if R.SmtpUtf8Aware then
      (t.Unbounded ∧ MailWithin9598 n c.codes) ∨ (¬ t.Unbounded ∧ M.boundedWithin g t)
    else SubtreeWithin M g t
  | _, _ => SubtreeWithin M g t

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   Applications conforming to this profile MUST be able to process name
   constraints that are imposed on the directoryName name form and
   SHOULD be able to process name constraints that are imposed on the
   rfc822Name, uniformResourceIdentifier, dNSName, and iPAddress name
   forms.  If a name constraints extension that is marked as critical
   imposes constraints on a particular name form, and an instance of
   that name form appears in the subject field or subjectAltName
   extension of a subsequent certificate, then the application MUST
   either process the constraint or reject the certificate.

RFC 5280 4.2.1.10:
   Within this profile, the minimum and maximum fields are not used with
   any name forms, thus, the minimum MUST be zero, and maximum MUST be
   absent.  However, if an application encounters a critical name
   constraints extension that specifies other values for minimum or
   maximum for a name form that appears in a subsequent certificate, the
   application MUST either process these fields or reject the
   certificate.
-/
/-- The application processes subtree `t`: its name form (4.2.1.10, at
`.constraint` in `Recognition`) and, when it has a minimum other than zero
or a maximum, those fields. -/
def Recognition.ProcessesSubtree (R : Recognition) (t : GeneralSubtree) : Prop :=
  R.ProcessesName .constraint t.base ∧ (t.Unbounded ∨ R.processesSubtreeBounds = true)

/- RFC text (verbatim):
RFC 5280 4.1.2.6:
   Legacy implementations exist where an electronic mail address is
   embedded in the subject distinguished name as an emailAddress
   attribute [RFC2985].  The attribute value for emailAddress is of type
   IA5String to permit inclusion of the character '@', which is not part
   of the PrintableString character set.  emailAddress attribute values
   are not case-sensitive (e.g., "subscriber@example.com" is the same as
   "SUBSCRIBER@EXAMPLE.COM").

RFC 5280 4.2.1.10:
   Legacy implementations exist where an electronic mail address is
   embedded in the subject distinguished name in an attribute of type
   emailAddress (Section 4.1.2.6).  When constraints are imposed on the
   rfc822Name name form, but the certificate does not include a subject
   alternative name, the rfc822Name constraint MUST be applied to the
   attribute of type emailAddress in the subject distinguished name.
   The ASN.1 syntax for emailAddress and the corresponding OID are
   supplied in Appendix A.
-/
/-- The emailAddress attribute values in the subject (4.1.2.6). -/
def Parsed.SubjectEmail (q : Parsed) (c : Bytes) : Prop :=
  ∃ r ∈ q.tbs.subject, ∃ a ∈ r, a.type = oidEmailAddress ∧ a.value = Str.der ⟨.ia5, c⟩

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   The name constraints extension, which MUST be used only in a CA
   certificate, indicates a name space within which all subject names in
   subsequent certificates in a certification path MUST be located.
   Restrictions apply to the subject distinguished name and apply to
   subject alternative names.  Restrictions apply only when the
   specified name form is present.  If no name of the type is in the
   certificate, the certificate is acceptable.

RFC 5280 4.2.1.10:
   Legacy implementations exist where an electronic mail address is
   embedded in the subject distinguished name in an attribute of type
   emailAddress (Section 4.1.2.6).  When constraints are imposed on the
   rfc822Name name form, but the certificate does not include a subject
   alternative name, the rfc822Name constraint MUST be applied to the
   attribute of type emailAddress in the subject distinguished name.
   The ASN.1 syntax for emailAddress and the corresponding OID are
   supplied in Appendix A.

RFC 5280 4.2.1.10:
   Restrictions of the form directoryName MUST be applied to the subject
   field in the certificate (when the certificate includes a non-empty
   subject field) and to any names of type directoryName in the
   subjectAltName extension.  Restrictions of the form x400Address MUST
   be applied to any names of type x400Address in the subjectAltName
   extension.

RFC 9598 6:
   This section updates Section 4.2.1.10 of [RFC5280] to extend
   rfc822Name name constraints to SmtpUTF8Mailbox subjectAltNames.
   SmtpUTF8Mailbox-aware path validators will apply name constraint
   comparison to the subject distinguished name and both forms of
   subject alternative names, rfc822Name and SmtpUTF8Mailbox.
-/
/-- The names of certificate `q` that name constraints apply to (4.2.1.10):
"Restrictions apply to the subject distinguished name and apply to subject
alternative names". The subject is a directoryName when non-empty
("Restrictions of the form directoryName MUST be applied to the subject
field in the certificate (when the certificate includes a non-empty
subject field) and to any names of type directoryName in the
subjectAltName extension"); every subjectAltName entry is one, of its own
form (so "Restrictions of the form x400Address MUST be applied to any names
of type x400Address in the subjectAltName extension"); and without a
subjectAltName each emailAddress of the subject is an rfc822Name ("When
constraints are imposed on the rfc822Name name form, but the certificate
does not include a subject alternative name, the rfc822Name constraint MUST
be applied to the attribute of type emailAddress in the subject
distinguished name"). -/
def Parsed.ConstrainedName (q : Parsed) (g : GeneralName) : Prop :=
  (q.tbs.subject ≠ [] ∧ g = .directoryName q.tbs.subject) ∨
  q.SubjectAltName g ∨
  (¬ q.HasOid oidSubjectAltName ∧ ∃ c, q.SubjectEmail c ∧ g = .rfc822Name c)

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   Applications conforming to this profile MUST be able to process name
   constraints that are imposed on the directoryName name form and
   SHOULD be able to process name constraints that are imposed on the
   rfc822Name, uniformResourceIdentifier, dNSName, and iPAddress name
   forms.  If a name constraints extension that is marked as critical
   imposes constraints on a particular name form, and an instance of
   that name form appears in the subject field or subjectAltName
   extension of a subsequent certificate, then the application MUST
   either process the constraint or reject the certificate.

RFC 9598 6:
   This section updates Section 4.2.1.10 of [RFC5280] to extend
   rfc822Name name constraints to SmtpUTF8Mailbox subjectAltNames.
   SmtpUTF8Mailbox-aware path validators will apply name constraint
   comparison to the subject distinguished name and both forms of
   subject alternative names, rfc822Name and SmtpUTF8Mailbox.
-/
/-- `q` holds a name of form `f` that name constraints apply to, for
application `R`: a name of that form, or a mail address whose rfc822Name
constraints apply (RFC 9598 6, `Recognition.ConstraintForm`). -/
def Parsed.HasConstrainedForm (R : Recognition) (q : Parsed) (f : NameForm) : Prop :=
  ∃ g, q.ConstrainedName g ∧ (g.form = f ∨ R.ConstraintForm g = f)

/- RFC text (verbatim):
RFC 5280 6.1:
   A certificate is self-issued if the same DN appears in the subject
   and issuer fields (the two DNs are the same if they match according
   to the rules specified in Section 7.1).  In general, the issuer and
   subject of the certificates that make up a path are different for
   each certificate.  However, a CA may issue a certificate to itself to
   support key rollover or changes in certificate policies.  These
   self-issued certificates are not counted when evaluating path length
   or name constraints.

RFC 5280 4.1.2.4:
   Certificate users MUST be prepared to process the issuer
   distinguished name and subject distinguished name (Section 4.1.2.6)
   fields to perform name chaining for certification path validation
   (Section 6).  Name chaining is performed by matching the issuer
   distinguished name in one certificate with the subject name in a CA
   certificate.  Rules for comparing distinguished names are specified
   in Section 7.1.  If the names in the issuer and subject field in a
   certificate match according to the rules specified in Section 7.1,
   then the certificate is self-issued.
-/
/-- 6.1: "A certificate is self-issued if the same DN appears in the subject
and issuer fields (the two DNs are the same if they match according to the
rules specified in Section 7.1)." -/
def Parsed.SelfIssued (M : NameMatching) (q : Parsed) : Prop := DnMatch M q.tbs.issuer q.tbs.subject

/- RFC text (verbatim):
RFC 5280 4.2.1.9:
   The pathLenConstraint field is meaningful only if the cA boolean is
   asserted and the key usage extension, if present, asserts the
   keyCertSign bit (Section 4.2.1.3).  In this case, it gives the
   maximum number of non-self-issued intermediate certificates that may
   follow this certificate in a valid certification path.  (Note: The
   last certificate in the certification path is not an intermediate
   certificate, and is not included in this limit.  Usually, the last
   certificate is an end entity certificate, but it can be a CA
   certificate.)  A pathLenConstraint of zero indicates that no non-
   self-issued intermediate CA certificates may follow in a valid
   certification path.  Where it appears, the pathLenConstraint field
   MUST be greater than or equal to zero.  Where pathLenConstraint does
   not appear, no limit is imposed.
-/
/-- 4.2.1.9: the path length limit counts non-self-issued intermediate
certificates after this CA, excluding the final certificate even when it
is itself a CA. `following` is the actual suffix of the path in order;
an empty suffix has no intermediate certificates. Absence of a limit
imposes no bound. -/
def PathLenAllows (M : NameMatching) (ca : Parsed) (following : List Parsed) : Prop :=
  ∀ n, ca.HasV (.basicConstraints true (some n)) →
    (¬ ca.keyUsagePresent ∨ ca.keyUsageBit bitKeyCertSign) →
      ((following.take (following.length - 1)).filter (fun q => ¬ q.SelfIssued M)).length ≤ n

/- RFC text (verbatim):
RFC 5280 4.2.1.14:
   The inhibit anyPolicy extension can be used in certificates issued to
   CAs.  The inhibit anyPolicy extension indicates that the special
   anyPolicy OID, with the value { 2 5 29 32 0 }, is not considered an
   explicit match for other certificate policies except when it appears
   in an intermediate self-issued CA certificate.  The value indicates
   the number of additional non-self-issued certificates that may appear
   in the path before anyPolicy is no longer permitted.  For example, a
   value of one indicates that anyPolicy may be processed in
   certificates issued by the subject of this certificate, but not in
   additional certificates in the path.
-/
/-- 4.2.1.14: a value n permits anyPolicy in the first n additional
non-self-issued certificates. Intermediate self-issued CA certificates
do not consume this allowance and are exempt from inhibition. `before`
is the path segment after the constraining CA and before `q`. -/
def InhibitAnyPolicyAllows (M : NameMatching) (ca : Parsed) (before : List Parsed)
    (q : Parsed) (final : Bool) : Prop :=
  (q.isCA ∧ q.SelfIssued M ∧ final = false) ∨
    ∀ n, ca.HasV (.inhibitAnyPolicy n) →
      (before.filter (fun p => ¬ p.SelfIssued M)).length < n

/- RFC text (verbatim):
RFC 5280 4.2.1.11:
   If the inhibitPolicyMapping field is present, the value indicates the
   number of additional certificates that may appear in the path before
   policy mapping is no longer permitted.  For example, a value of one
   indicates that policy mapping may be processed in certificates issued
   by the subject of this certificate, but not in additional
   certificates in the path.
-/
/-- 4.2.1.11: inhibitPolicyMapping counts additional certificates before
policy mappings cease to be permitted. This states the field's meaning
for a position in the path; the full policy-tree algorithm is section 6. -/
def PolicyMappingAllowed (ca : Parsed) (additionalBefore : Nat) : Prop :=
  ∀ req n, ca.HasV (.policyConstraints req (some n)) → additionalBefore < n

/- RFC text (verbatim):
RFC 5280 4.2.1.11:
   If the requireExplicitPolicy field is present, the value of
   requireExplicitPolicy indicates the number of additional certificates
   that may appear in the path before an explicit policy is required for
   the entire path.  When an explicit policy is required, it is
   necessary for all certificates in the path to contain an acceptable
   policy identifier in the certificate policies extension.  An
   acceptable policy identifier is the identifier of a policy required
   by the user of the certification path or the identifier of a policy
   that has been declared equivalent through policy mapping.
-/
/-- 4.2.1.11: requireExplicitPolicy requires an acceptable policy for the
entire path once its allowance of additional certificates is exhausted.
Acceptability is a user requirement or equivalence through policy
mapping, not a discretionary permission to ignore the field. -/
def ExplicitPolicyRequired (ca : Parsed) (additionalCertificates : Nat) : Prop :=
  ∃ n inh, ca.HasV (.policyConstraints (some n) inh) ∧ n ≤ additionalCertificates

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   The name constraints extension, which MUST be used only in a CA
   certificate, indicates a name space within which all subject names in
   subsequent certificates in a certification path MUST be located.
   Restrictions apply to the subject distinguished name and apply to
   subject alternative names.  Restrictions apply only when the
   specified name form is present.  If no name of the type is in the
   certificate, the certificate is acceptable.

RFC 5280 4.2.1.10:
   Restrictions are defined in terms of permitted or excluded name
   subtrees.  Any name matching a restriction in the excludedSubtrees
   field is invalid regardless of information appearing in the
   permittedSubtrees.  Conforming CAs MUST mark this extension as
   critical and SHOULD NOT impose name constraints on the x400Address,
   ediPartyName, or registeredID name forms.  Conforming CAs MUST NOT
   issue certificates where name constraints is an empty sequence.  That
   is, either the permittedSubtrees field or the excludedSubtrees MUST
   be present.

RFC 5280 4.2.1.10:
   Applications conforming to this profile MUST be able to process name
   constraints that are imposed on the directoryName name form and
   SHOULD be able to process name constraints that are imposed on the
   rfc822Name, uniformResourceIdentifier, dNSName, and iPAddress name
   forms.  If a name constraints extension that is marked as critical
   imposes constraints on a particular name form, and an instance of
   that name form appears in the subject field or subjectAltName
   extension of a subsequent certificate, then the application MUST
   either process the constraint or reject the certificate.

RFC 5280 4.2.1.10:
   Within this profile, the minimum and maximum fields are not used with
   any name forms, thus, the minimum MUST be zero, and maximum MUST be
   absent.  However, if an application encounters a critical name
   constraints extension that specifies other values for minimum or
   maximum for a name form that appears in a subsequent certificate, the
   application MUST either process these fields or reject the
   certificate.

RFC 5280 4.2.1.10:
   For URIs, the constraint applies to the host part of the name.  The
   constraint MUST be specified as a fully qualified domain name and MAY
   specify a host or a domain.  Examples would be "host.example.com" and
   ".example.com".  When the constraint begins with a period, it MAY be
   expanded with one or more labels.  That is, the constraint
   ".example.com" is satisfied by both host.example.com and
   my.host.example.com.  However, the constraint ".example.com" is not
   satisfied by "example.com".  When the constraint does not begin with
   a period, it specifies a host.  If a constraint is applied to the
   uniformResourceIdentifier name form and a subsequent certificate
   includes a subjectAltName extension with a uniformResourceIdentifier
   that does not include an authority component with a host name
   specified as a fully qualified domain name (e.g., if the URI either
   does not include an authority component or includes an authority
   component in which the host name is specified as an IP address), then
   the application MUST reject the certificate.

RFC 9598 6:
   This section updates Section 4.2.1.10 of [RFC5280] to extend
   rfc822Name name constraints to SmtpUTF8Mailbox subjectAltNames.
   SmtpUTF8Mailbox-aware path validators will apply name constraint
   comparison to the subject distinguished name and both forms of
   subject alternative names, rfc822Name and SmtpUTF8Mailbox.
-/
/-- The subtrees of name constraints with permitted `pe` and excluded `ex`,
in an extension of criticality `crit`, require rejecting certificate `q`
(4.2.1.10), for an application with recognition `R` and comparisons `M`:

* a critical extension constrains a name form the application does not
  process, and `q` holds a name of that form ("If a name constraints
  extension that is marked as critical imposes constraints on a particular
  name form, and an instance of that name form appears in the subject field
  or subjectAltName extension of a subsequent certificate, then the
  application MUST either process the constraint or reject the
  certificate");
* a critical extension has a subtree with a minimum other than zero or a
  maximum, the application does not process them, and `q` holds a name of
  that subtree's form ("the application MUST either process these fields
  or reject the certificate");
* a name of `q` lies in a processed excluded subtree ("Any name matching a
  restriction in the excludedSubtrees field is invalid regardless of
  information appearing in the permittedSubtrees");
* a name of `q` has a form for which processed permitted subtrees exist and
  lies in none of them (all subject names "MUST be located" in the name
  space the constraints indicate; "Restrictions apply only when the
  specified name form is present" (RFC 5280 4.2.1.10));
* for an application that follows RFC 9598, an SmtpUTF8Mailbox is a mail
  address under the rfc822Name subtrees in the two items above
  (`Recognition.ConstraintForm`, `Recognition.InSubtree`);
* a processed URI constraint exists and a subjectAltName URI of `q` has no
  authority with a fully qualified host ("then the application MUST reject
  the certificate"). -/
def SubtreesMustReject (R : Recognition) (M : NameMatching) (crit : Bool)
    (pe ex : Option (List GeneralSubtree)) (q : Parsed) : Prop :=
  let InAny := fun (t : GeneralSubtree) =>
    (∃ ts, pe = some ts ∧ t ∈ ts) ∨ (∃ ts, ex = some ts ∧ t ∈ ts)
  (crit = true ∧ ∃ t, InAny t ∧ ¬ R.ProcessesName .constraint t.base ∧
    q.HasConstrainedForm R t.base.form) ∨
  (crit = true ∧ R.processesSubtreeBounds = false ∧
    ∃ t, InAny t ∧ ¬ t.Unbounded ∧ q.HasConstrainedForm R t.base.form) ∨
  (∃ ts t g, ex = some ts ∧ t ∈ ts ∧ R.ProcessesSubtree t ∧ q.ConstrainedName g ∧
    R.InSubtree M g t) ∨
  (∃ ts g, pe = some ts ∧ q.ConstrainedName g ∧
    (∃ t ∈ ts, R.ProcessesSubtree t ∧ t.base.form = R.ConstraintForm g) ∧
    ¬ ∃ t ∈ ts, R.ProcessesSubtree t ∧ t.base.form = R.ConstraintForm g ∧ R.InSubtree M g t) ∨
  ((∃ t, InAny t ∧ R.ProcessesSubtree t ∧ t.base.form = .uniformResourceIdentifier) ∧
    ∃ gs s, q.HasV (.subjectAltName gs) ∧ GeneralName.uniformResourceIdentifier s ∈ gs ∧
      ¬ ∃ h, UriFqdnHost s.codes h)

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   The name constraints extension, which MUST be used only in a CA
   certificate, indicates a name space within which all subject names in
   subsequent certificates in a certification path MUST be located.
   Restrictions apply to the subject distinguished name and apply to
   subject alternative names.  Restrictions apply only when the
   specified name form is present.  If no name of the type is in the
   certificate, the certificate is acceptable.

RFC 5280 4.2.1.10:
   Name constraints are not applied to self-issued certificates (unless
   the certificate is the final certificate in the path).  (This could
   prevent CAs that use name constraints from employing self-issued
   certificates to implement key rollover.)
-/
/-- Certificate `q`, which follows CA certificate `ca` in a path, must be
rejected under `ca`'s name constraints. `final` says whether `q` is the
last certificate of the path: "Name constraints are not applied to
self-issued certificates (unless the certificate is the final certificate
in the path)" (4.2.1.10). -/
def NameConstraintsMustReject (R : Recognition) (M : NameMatching) (ca q : Parsed) (final : Bool) : Prop :=
  ¬ (q.SelfIssued M ∧ final = false) ∧
  ∃ crit pe ex, ca.Has crit (.nameConstraints pe ex) ∧ SubtreesMustReject R M crit pe ex q

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   The name constraints extension, which MUST be used only in a CA
   certificate, indicates a name space within which all subject names in
   subsequent certificates in a certification path MUST be located.
   Restrictions apply to the subject distinguished name and apply to
   subject alternative names.  Restrictions apply only when the
   specified name form is present.  If no name of the type is in the
   certificate, the certificate is acceptable.
-/
/-- Otherwise `q` is acceptable under `ca`'s name constraints: "If no name of
the type is in the certificate, the certificate is acceptable" (4.2.1.10),
and every name it holds lies in the permitted subtrees of its form and in
no excluded subtree. -/
def NameConstraintsAllow (R : Recognition) (M : NameMatching) (ca q : Parsed) (final : Bool) : Prop :=
  ¬ NameConstraintsMustReject R M ca q final

/-! ### What a distribution point denotes (4.2.1.13, 4.2.1.15) -/

/- RFC text (verbatim):
RFC 5280 4.2.1.13:
   When the distributionPoint field is present, it contains either a
   SEQUENCE of general names or a single value, nameRelativeToCRLIssuer.
   If the DistributionPointName contains multiple values, each name
   describes a different mechanism to obtain the same CRL.  For example,
   the same CRL could be available for retrieval through both LDAP and
   HTTP.

RFC 5280 4.2.1.13:
   If the distributionPoint field contains a directoryName, the entry
   for that directoryName contains the current CRL for the associated
   reasons and the CRL is issued by the associated cRLIssuer.  The CRL
   may be stored in either the certificateRevocationList or
   authorityRevocationList attribute.  The CRL is to be obtained by the
   application from whatever directory server is locally configured.
   The protocol the application uses to access the directory (e.g., DAP
   or LDAP) is a local matter.

RFC 5280 4.2.1.13:
   If the DistributionPointName contains a general name of type URI, the
   following semantics MUST be assumed: the URI is a pointer to the
   current CRL for the associated reasons and will be issued by the
   associated cRLIssuer.  When the HTTP or FTP URI scheme is used, the
   URI MUST point to a single DER encoded CRL as specified in
   [RFC2585].  HTTP server implementations accessed via the URI SHOULD
   specify the media type application/pkix-crl in the content-type
   header field of the response.  When the LDAP URI scheme [RFC4516] is
   used, the URI MUST include a <dn> field containing the distinguished
   name of the entry holding the CRL, MUST include a single <attrdesc>
   that contains an appropriate attribute description for the attribute
   that holds the CRL [RFC4523], and SHOULD include a <host>
   (e.g., <ldap://ldap.example.com/cn=example%20CA,dc=example,dc=com?
   certificateRevocationList;binary>).  Omitting the <host> (e.g.,
   <ldap:///cn=CA,dc=example,dc=com?authorityRevocationList;binary>) has
   the effect of relying on whatever a priori knowledge the client might
   have to contact an appropriate server.  When present,
   DistributionPointName SHOULD include at least one LDAP or HTTP URI.

RFC 5280 4.2.1.15:
   The same syntax is used for this extension and the
   cRLDistributionPoints extension, and is described in Section
   4.2.1.13.  The same conventions apply to both extensions.
-/
/-- The meaning of one DistributionPoint of cRLDistributionPoints (the
complete CRL) or freshestCRL (the delta CRL; "The same conventions apply to
both extensions", 4.2.1.15). Each name in `names` is a way to obtain the
same CRL ("each name describes a different mechanism to obtain the same
CRL"): for a directoryName "the entry for that directoryName contains the
current CRL for the associated reasons and the CRL is issued by the
associated cRLIssuer", and for a URI "the following semantics MUST be
assumed: the URI is a pointer to the current CRL for the associated reasons
and will be issued by the associated cRLIssuer" (4.2.1.13). -/
structure CrlSource where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     When the distributionPoint field is present, it contains either a
     SEQUENCE of general names or a single value, nameRelativeToCRLIssuer.
     If the DistributionPointName contains multiple values, each name
     describes a different mechanism to obtain the same CRL.  For example,
     the same CRL could be available for retrieval through both LDAP and
     HTTP.

  RFC 5280 4.2.1.13:
     The cRLIssuer identifies the entity that signs and issues the CRL.
     If present, the cRLIssuer MUST only contain the distinguished name
     (DN) from the issuer field of the CRL to which the DistributionPoint
     is pointing.  The encoding of the name in the cRLIssuer field MUST be
     exactly the same as the encoding in issuer field of the CRL.  If the
     cRLIssuer field is included and the DN in that field does not
     correspond to an X.500 or LDAP directory entry where CRL is located,
     then conforming CAs MUST include the distributionPoint field.
  -/
  /-- The distribution point name; empty when distributionPoint is absent
  (then the cRLIssuer names the directory entry where the CRL is located,
  an issuer fact, `IssuanceContext.crlIssuerIsDirectoryEntry`). -/
  names : List GeneralName
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     If the DistributionPoint omits the reasons field, the CRL MUST
     include revocation information for all reasons.  This profile
     RECOMMENDS against segmenting CRLs by reason code.  When a conforming
     CA includes a cRLDistributionPoints extension in a certificate, it
     MUST include at least one DistributionPoint that points to a CRL that
     covers the certificate for all reasons.

  RFC 5280 4.2.1.13:
     ReasonFlags ::= BIT STRING {
          unused                  (0),
          keyCompromise           (1),
          cACompromise            (2),
          affiliationChanged      (3),
          superseded              (4),
          cessationOfOperation    (5),
          certificateHold         (6),
          privilegeWithdrawn      (7),
          aACompromise            (8) }
  -/
  /-- The reason codes (ReasonFlags bits 1 to 8) the CRL covers. -/
  reasons : Nat → Prop
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     The cRLIssuer identifies the entity that signs and issues the CRL.
     If present, the cRLIssuer MUST only contain the distinguished name
     (DN) from the issuer field of the CRL to which the DistributionPoint
     is pointing.  The encoding of the name in the cRLIssuer field MUST be
     exactly the same as the encoding in issuer field of the CRL.  If the
     cRLIssuer field is included and the DN in that field does not
     correspond to an X.500 or LDAP directory entry where CRL is located,
     then conforming CAs MUST include the distributionPoint field.
  -/
  /-- The names of "the entity that signs and issues the CRL". -/
  crlIssuer : List GeneralName

/- RFC text (verbatim):
RFC 5280 4.2.1.13:
   When the distributionPoint field is present, it contains either a
   SEQUENCE of general names or a single value, nameRelativeToCRLIssuer.
   If the DistributionPointName contains multiple values, each name
   describes a different mechanism to obtain the same CRL.  For example,
   the same CRL could be available for retrieval through both LDAP and
   HTTP.

RFC 5280 4.2.1.13:
   If the DistributionPointName contains the single value
   nameRelativeToCRLIssuer, the value provides a distinguished name
   fragment.  The fragment is appended to the X.500 distinguished name
   of the CRL issuer to obtain the distribution point name.  If the
   cRLIssuer field in the DistributionPoint is present, then the name
   fragment is appended to the distinguished name that it contains;
   otherwise, the name fragment is appended to the certificate issuer
   distinguished name.  Conforming CAs SHOULD NOT use
   nameRelativeToCRLIssuer to specify distribution point names.  The
   DistributionPointName MUST NOT use the nameRelativeToCRLIssuer
   alternative when cRLIssuer contains more than one distinguished name.
-/
/-- The distribution point name of `d` in certificate `p` (4.2.1.13): a
fullName is its general names; "If the DistributionPointName contains the
single value nameRelativeToCRLIssuer, the value provides a distinguished
name fragment. The fragment is appended to the X.500 distinguished name of
the CRL issuer to obtain the distribution point name. If the cRLIssuer
field in the DistributionPoint is present, then the name fragment is
appended to the distinguished name that it contains; otherwise, the name
fragment is appended to the certificate issuer distinguished name." The
fragment becomes the last (least significant) RDN. A cRLIssuer without
exactly one distinguished name gives a relative name no meaning (it breaks
`CertRule.crlIssuerNotDirectoryName` or
`CertRule.relativeNameWithSeveralCrlIssuers`). -/
def Parsed.DistributionPointNames (p : Parsed) (d : DistributionPoint) (names : List GeneralName) : Prop :=
  match d.distributionPoint with
  | none => names = []
  | some (.fullName gs) => names = gs
  | some (.nameRelativeToCRLIssuer r) =>
    (d.cRLIssuer = none ∧ names = [.directoryName (p.tbs.issuer ++ [r])]) ∨
    (∃ gs n, d.cRLIssuer = some gs ∧ GeneralName.directoryName n ∈ gs ∧
      (∀ m, GeneralName.directoryName m ∈ gs → m = n) ∧ names = [.directoryName (n ++ [r])])

/- RFC text (verbatim):
RFC 5280 4.2.1.13:
   The cRLDistributionPoints extension is a SEQUENCE of
   DistributionPoint.  A DistributionPoint consists of three fields,
   each of which is optional: distributionPoint, reasons, and cRLIssuer.
   While each of these fields is optional, a DistributionPoint MUST NOT
   consist of only the reasons field; either distributionPoint or
   cRLIssuer MUST be present.  If the certificate issuer is not the CRL
   issuer, then the cRLIssuer field MUST be present and contain the Name
   of the CRL issuer.  If the certificate issuer is also the CRL issuer,
   then conforming CAs MUST omit the cRLIssuer field and MUST include
   the distributionPoint field.

RFC 5280 4.2.1.13:
   If the DistributionPoint omits the reasons field, the CRL MUST
   include revocation information for all reasons.  This profile
   RECOMMENDS against segmenting CRLs by reason code.  When a conforming
   CA includes a cRLDistributionPoints extension in a certificate, it
   MUST include at least one DistributionPoint that points to a CRL that
   covers the certificate for all reasons.

RFC 5280 4.2.1.15:
   The same syntax is used for this extension and the
   cRLDistributionPoints extension, and is described in Section
   4.2.1.13.  The same conventions apply to both extensions.
-/
/-- Distribution point `d` of certificate `p` means `m` (4.2.1.13): its
names as above; "If the DistributionPoint omits the reasons field, the CRL
MUST include revocation information for all reasons", otherwise the
asserted reasons; the CRL issuer is cRLIssuer when present, and otherwise
the certificate issuer ("If the certificate issuer is not the CRL issuer,
then the cRLIssuer field MUST be present and contain the Name of the CRL
issuer"). -/
def Parsed.DistributionPointMeans (p : Parsed) (d : DistributionPoint) (m : CrlSource) : Prop :=
  p.DistributionPointNames d m.names ∧
  (∀ i, m.reasons i ↔
    1 ≤ i ∧ i ≤ 8 ∧ (d.reasons = none ∨ ∃ r, d.reasons = some r ∧ r.getD i false = true)) ∧
  m.crlIssuer = d.cRLIssuer.getD [.directoryName p.tbs.issuer]

/-! ### The validity period (4.1.2.5) -/

/- RFC text (verbatim):
RFC 5280 4.1.2.5:
   The validity period for a certificate is the period of time from
   notBefore through notAfter, inclusive.
-/
/-- "The validity period for a certificate is the period of time from
notBefore through notAfter, inclusive" (4.1.2.5): the certificate is
within its validity period at time `t` (Greenwich Mean Time). -/
def Parsed.InValidityPeriod (p : Parsed) (t : DateTime) : Prop :=
  DateTime.Le p.tbs.validity.notBefore.dateTime t ∧ DateTime.Le t p.tbs.validity.notAfter.dateTime

/- RFC text (verbatim):
RFC 5280 4.1.2.5:
   To indicate that a certificate has no well-defined expiration date,
   the notAfter SHOULD be assigned the GeneralizedTime value of
   99991231235959Z.
-/
/-- "To indicate that a certificate has no well-defined expiration date,
the notAfter SHOULD be assigned the GeneralizedTime value of
99991231235959Z" (4.1.2.5). -/
def Parsed.NoWellDefinedExpiration (p : Parsed) : Prop :=
  p.tbs.validity.notAfter = .gen ⟨9999, 12, 31, 23, 59, 59, []⟩

/-! ## Part 6. Parser and encoder contracts -/

/- No RFC rule: names the reason a parser gives; `Justified` says when each is allowed -/
inductive Rejection where
  /- RFC text (verbatim):
  RFC 5280 4.1:
     The X.509 v3 certificate basic syntax is as follows.  For signature
     calculation, the data that is to be signed is encoded using the ASN.1
     distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
     tag, length, value encoding system for each element.
  -/
  /-- Not the DER encoding of a Certificate. -/
  | notDer
  /- RFC text (verbatim):
  RFC 5280 4.2:
     The extensions defined for X.509 v3 certificates provide methods for
     associating additional attributes with users or public keys and for
     managing relationships between CAs.  The X.509 v3 certificate format
     also allows communities to define private extensions to carry
     information unique to those communities.  Each extension in a
     certificate is designated as either critical or non-critical.  A
     certificate-using system MUST reject the certificate if it encounters
     a critical extension it does not recognize or a critical extension
     that contains information that it cannot process.  A non-critical
     extension MAY be ignored if it is not recognized, but MUST be
     processed if it is recognized.  The following sections present
     recommended extensions used within Internet certificates and standard
     locations for information.  Communities may elect to use additional
     extensions; however, caution ought to be exercised in adopting any
     critical extensions in certificates that might prevent use in a
     general context.

  RFC 5280 4.2:
     Each extension includes an OID and an ASN.1 structure.  When an
     extension appears in a certificate, the OID appears as the field
     extnID and the corresponding ASN.1 DER encoded structure is the value
     of the octet string extnValue.  A certificate MUST NOT include more
     than one instance of a particular extension.  For example, a
     certificate may contain only one authority key identifier extension
     (Section 4.2.1.1).  An extension includes the boolean critical, with
     a default value of FALSE.  The text for each extension specifies the
     acceptable values for the critical field for CAs conforming to this
     profile.
  -/
  /-- A recognized extension whose value is not the DER encoding of its type. -/
  | malformedExtension (oid : Oid)
  /- No RFC rule: a mandatory rejection; its rule carries its RFC text -/
  | mandatory (m : MandatoryReject)
  /- No RFC rule: a broken certificate rule; its rule carries its RFC text -/
  | rule (r : CertRule)
  /- No RFC rule: a refusal the RFC allows; its constructor carries its RFC text -/
  | choice (c : Choice)
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.1:
   The X.509 v3 certificate basic syntax is as follows.  For signature
   calculation, the data that is to be signed is encoded using the ASN.1
   distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
   tag, length, value encoding system for each element.
-/
/-- The input is the encoding of the certificate `c`. -/
def Denotes (input : Bytes) (c : Certificate) : Prop := c.Syntax ∧ c.der.encode = input

/- RFC text (verbatim):
RFC 5280 4.2.2.1:
   Conforming applications that support HTTP or FTP for accessing
   certificates MUST be able to accept individual DER encoded
   certificates and SHOULD be able to accept "certs-only" CMS messages.

RFC 5280 4.2.2.2:
   Conforming applications that support HTTP or FTP for accessing
   certificates MUST be able to accept individual DER encoded
   certificates and SHOULD be able to accept "certs-only" CMS messages.
-/
/-- 4.2.2.1 and 4.2.2.2: applications supporting HTTP or FTP certificate
retrieval must accept individual DER certificates as a transfer format.
This decodes the transferred certificate; trust and profile acceptance
remain separate (`ParserSpec` and path validation). CMS support is a
SHOULD, so this contract does not require it. -/
def CertificateRetrievalSpec (supports : AccessTransport → Prop)
    (read : AccessTransport → Bytes → Option Certificate) : Prop :=
  ∀ transport, (transport = .http ∨ transport = .ftp) → supports transport →
    ∀ c, c.Syntax → read transport c.der.encode = some c

/- RFC text (verbatim):
RFC 5280 4.2:
   The extensions defined for X.509 v3 certificates provide methods for
   associating additional attributes with users or public keys and for
   managing relationships between CAs.  The X.509 v3 certificate format
   also allows communities to define private extensions to carry
   information unique to those communities.  Each extension in a
   certificate is designated as either critical or non-critical.  A
   certificate-using system MUST reject the certificate if it encounters
   a critical extension it does not recognize or a critical extension
   that contains information that it cannot process.  A non-critical
   extension MAY be ignored if it is not recognized, but MUST be
   processed if it is recognized.  The following sections present
   recommended extensions used within Internet certificates and standard
   locations for information.  Communities may elect to use additional
   extensions; however, caution ought to be exercised in adopting any
   critical extensions in certificates that might prevent use in a
   general context.
-/
/-- When a rejection is allowed. -/
def Justified (R : Recognition) (input : Bytes) : Rejection → Prop
  | .notDer => ¬ ∃ c, Denotes input c
  | .malformedExtension o =>
    ∃ c, Denotes input c ∧ o ∈ R.oids ∧
      ∃ e ∈ c.tbsCertificate.extensions.getD [], e.extnID = o ∧ ¬ ∃ v, ExtDecodes o e.extnValue v
  | .mandatory m => ∃ p : Parsed, p.Valid R ∧ p.encode = input ∧ p.Must R m
  | .rule r =>
    ∃ p : Parsed, (p.Valid R ∨ p.Valid Recognition.full) ∧ p.encode = input ∧ p.Violates r
  | .choice ch => ∃ p : Parsed, p.Valid R ∧ p.encode = input ∧ p.Uses R ch

/- RFC text (verbatim):
RFC 5280 4.2:
   The extensions defined for X.509 v3 certificates provide methods for
   associating additional attributes with users or public keys and for
   managing relationships between CAs.  The X.509 v3 certificate format
   also allows communities to define private extensions to carry
   information unique to those communities.  Each extension in a
   certificate is designated as either critical or non-critical.  A
   certificate-using system MUST reject the certificate if it encounters
   a critical extension it does not recognize or a critical extension
   that contains information that it cannot process.  A non-critical
   extension MAY be ignored if it is not recognized, but MUST be
   processed if it is recognized.  The following sections present
   recommended extensions used within Internet certificates and standard
   locations for information.  Communities may elect to use additional
   extensions; however, caution ought to be exercised in adopting any
   critical extensions in certificates that might prevent use in a
   general context.

RFC 5280 4.1.2.1:
   Implementations SHOULD be prepared to accept any version certificate.
   At a minimum, conforming implementations MUST recognize version 3
   certificates.

RFC 5280 4.1.2.2:
   Given the uniqueness requirements above, serial numbers can be
   expected to contain long integers.  Certificate users MUST be able to
   handle serialNumber values up to 20 octets.  Conforming CAs MUST NOT
   use serialNumber values longer than 20 octets.

RFC 5280 4.1.2.5:
   CAs conforming to this profile MUST always encode certificate
   validity dates through the year 2049 as UTCTime; certificate validity
   dates in 2050 or later MUST be encoded as GeneralizedTime.
   Conforming applications MUST be able to process validity dates that
   are encoded in either UTCTime or GeneralizedTime.
-/
/-- A certificate parser for recognition set `R`:

* every accepted input is the DER encoding of the returned value, which is
  valid and triggers no mandatory rejection;
* every rejection is justified;
* every certificate that is valid, triggers no mandatory rejection, breaks
  no `CertRule` under either the local or full decoding and uses no refusable form is accepted with exactly its
  value. A `CaOnlyRule` is not among the conditions: a certificate that
  breaks only a CA-only rule must be accepted. -/
def ParserSpec (R : Recognition) (parse : Bytes → Except Rejection Parsed) : Prop :=
  (∀ input p, parse input = .ok p → p.Valid R ∧ p.encode = input ∧ ∀ m, ¬ p.Must R m) ∧
  (∀ input r, parse input = .error r → Justified R input r) ∧
  (∀ p, p.Valid R → (∀ m, ¬ p.Must R m) →
    (∀ q : Parsed, (q.Valid R ∨ q.Valid Recognition.full) → q.encode = p.encode → ∀ r, ¬ q.Violates r) →
    (∀ ch, ¬ p.Uses R ch) →
    parse p.encode = .ok p)

/- No RFC rule: the conjunction of the rule sets above; each rule carries its RFC text -/
/-- A certificate a conforming CA may issue: every section 4.2 extension
decodes to its type (`Recognition.full`, so the CA's obligations never
depend on what a relying party recognizes), it breaks no MUST of sections
4.1 and 4.2 checkable from the certificate (`CertRule` and the CA-only
`CaOnlyRule`), and none that needs the issuer's own facts (`IssuanceRule`,
which includes every extnValue being a DER value). The choices (wildcards,
leap seconds, other qualifiers) remain open to the issuer except where a
rule closes them. -/
def Conforming (ctx : IssuanceContext) (p : Parsed) : Prop :=
  p.Valid Recognition.full ∧ (∀ r, ¬ p.Violates r) ∧ (∀ r, ¬ p.ViolatesCaOnly r) ∧
    (∀ r, ¬ p.ViolatesIssuance ctx r)

/- RFC text (verbatim):
RFC 5280 4.1:
   The X.509 v3 certificate basic syntax is as follows.  For signature
   calculation, the data that is to be signed is encoded using the ASN.1
   distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
   tag, length, value encoding system for each element.
-/
/-- A certificate issuer's encoder, given the facts only the issuer knows:
it produces exactly the DER encoding of every conforming certificate and
nothing for any other (one that breaks an encoder-side MUST or MUST NOT of
sections 4.1 and 4.2: a serial number that is not positive or is longer
than 20 octets, a duplicate extension, a wrong criticality, an empty name
constraints or policy constraints, keyCertSign without cA, a
GeneralizedTime before 2050, a unique identifier, a malformed alternative
name, an extnValue that is not DER, and the rest of `CertRule`,
`CaOnlyRule` and `IssuanceRule`). -/
def EncoderSpec (encode : IssuanceContext → Parsed → Option Bytes) : Prop :=
  ∀ ctx p, (encode ctx p = some p.encode ↔ Conforming ctx p) ∧ (∀ b, encode ctx p = some b → b = p.encode)

/-! ## RFC examples

Certificate components from RFC 5280 Appendix C are compared with their
published DER lengths and bytes. These check the spec's name, time and
extension encodings; they do not assert cryptographic validity of the
historical sample signatures.
-/

/- RFC text (verbatim):
RFC 5280 Appendix C.1:
C.1.  RSA Self-Signed Certificate

   This appendix contains an annotated hex dump of a 578 byte version 3
   certificate.  The certificate contains the following information:

   (a)  the serial number is 17;
   (b)  the certificate is signed with RSA and the SHA-1 hash algorithm;
   (c)  the issuer's distinguished name is
        cn=Example CA,dc=example,dc=com;
   (d)  the subject's distinguished name is
        cn=Example CA,dc=example,dc=com;
   (e)  the certificate was issued on April 30, 2004 and expired on
        April 30, 2005;
   (f)  the certificate contains a 1024-bit RSA public key;
   (g)  the certificate contains a subject key identifier extension
        generated using method (1) of Section 4.2.1.2; and
   (h)  the certificate is a CA certificate (as indicated through the
        basic constraints extension).
-/
private def exampleCaName : DName :=
  [[⟨oidDomainComponent, Str.der ⟨.ia5, "com".toUTF8.toList⟩⟩],
   [⟨oidDomainComponent, Str.der ⟨.ia5, "example".toUTF8.toList⟩⟩],
   [⟨oidAtCommonName, Str.der ⟨.printable, "Example CA".toUTF8.toList⟩⟩]]

/-- RFC 5280 Appendix C.1 and C.2: the complete sixty-seven-octet CA DN. -/
example : exampleCaName.der.encode =
    [0x30, 0x43,
     0x31, 0x13, 0x30, 0x11, 0x06, 0x0A, 0x09, 0x92, 0x26, 0x89, 0x93,
     0xF2, 0x2C, 0x64, 0x01, 0x19, 0x16, 0x03, 0x63, 0x6F, 0x6D,
     0x31, 0x17, 0x30, 0x15, 0x06, 0x0A, 0x09, 0x92, 0x26, 0x89, 0x93,
     0xF2, 0x2C, 0x64, 0x01, 0x19, 0x16, 0x07, 0x65, 0x78, 0x61, 0x6D,
     0x70, 0x6C, 0x65,
     0x31, 0x13, 0x30, 0x11, 0x06, 0x03, 0x55, 0x04, 0x03, 0x13, 0x0A,
     0x45, 0x78, 0x61, 0x6D, 0x70, 0x6C, 0x65, 0x20, 0x43, 0x41] := by
  decide +kernel

/-- RFC 5280 Appendix C.1: serial seventeen, RSA exponent 65537, and
validity from April 30, 2004 to April 30, 2005 at 14:25:34 UTC. -/
example : (intDer 17).encode = [0x02, 0x01, 0x11] ∧
    (intDer 65537).encode = [0x02, 0x03, 0x01, 0x00, 0x01] ∧
    (Validity.der ⟨.utc ⟨2004, 4, 30, 14, 25, 34, []⟩,
      .utc ⟨2005, 4, 30, 14, 25, 34, []⟩⟩).encode =
      [0x30, 0x1E, 0x17, 0x0D] ++ "040430142534Z".toUTF8.toList ++
      [0x17, 0x0D] ++ "050430142534Z".toUTF8.toList := by
  decide +kernel

/-- RFC 5280 Appendix C.1: critical keyCertSign/cRLSign and CA constraints. -/
example :
    (Extension.der ⟨oidKeyUsage, true,
      (ExtValue.keyUsage [false, false, false, false, false, true, true]).der.encode⟩).encode =
      [0x30, 0x0E, 0x06, 0x03, 0x55, 0x1D, 0x0F, 0x01, 0x01, 0xFF,
       0x04, 0x04, 0x03, 0x02, 0x01, 0x06] ∧
    (Extension.der ⟨oidBasicConstraints, true,
      (ExtValue.basicConstraints true none).der.encode⟩).encode =
      [0x30, 0x0F, 0x06, 0x03, 0x55, 0x1D, 0x13, 0x01, 0x01, 0xFF,
       0x04, 0x05, 0x30, 0x03, 0x01, 0x01, 0xFF] := by
  decide +kernel

/-- RFC 5280 Appendix C.2: the mailbox SAN in the RSA end-entity example. -/
example : (ExtValue.subjectAltName [.rfc822Name "end.entity@example.com".toUTF8.toList]).der.encode =
    [0x30, 0x18, 0x81, 0x16] ++ "end.entity@example.com".toUTF8.toList := by
  decide +kernel

/-- RFC 5280 Appendix C.3: subject and issuer URI SANs in the DSA example. -/
example :
    (ExtValue.subjectAltName [.uniformResourceIdentifier
      "http://www.example.com/users/DSAendentity.html".toUTF8.toList]).der.encode =
      [0x30, 0x30, 0x86, 0x2E] ++ "http://www.example.com/users/DSAendentity.html".toUTF8.toList ∧
    (ExtValue.issuerAltName [.uniformResourceIdentifier
      "http://www.example.com".toUTF8.toList]).der.encode =
      [0x30, 0x18, 0x86, 0x16] ++ "http://www.example.com".toUTF8.toList := by
  decide +kernel

/-- RFC 5280 section 4.2.1.10: 192.0.2.0/24 as address and mask octets. -/
example :
    (GeneralName.iPAddress [192, 0, 2, 0, 255, 255, 255, 0]).der.encode =
      [0x87, 0x08, 192, 0, 2, 0, 255, 255, 255, 0] := by
  decide +kernel

end


/-! ### Mail name constraints across rfc822Name and SmtpUTF8Mailbox (RFC 9598 6)

For an application that follows RFC 9598, an rfc822Name constraint for
the host "example.com" admits both an rfc822Name and an SmtpUTF8Mailbox at
that host, and admits neither form at "other.example". As a permitted
subtree it rejects a certificate whose only such name is outside it; as an
excluded subtree it rejects one whose name is inside it. -/

namespace MailExamples

/- No RFC rule: a test value for the examples below -/
/-- "example.com", "user", "other.example" and the UTF-8 octets of
"δοκιμή". -/
def hostCodes : List Nat := [101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109]
/- No RFC rule: a test value for the examples below -/
def userCodes : List Nat := [117, 115, 101, 114]
/- No RFC rule: a test value for the examples below -/
def otherCodes : List Nat := [111, 116, 104, 101, 114, 46, 101, 120, 97, 109, 112, 108, 101]
/- No RFC rule: a test value for the examples below -/
def greekCodes : List Nat := [206, 180, 206, 191, 206, 186, 206, 185, 206, 188, 206, 174]

/- No RFC rule: a test value for the examples below -/
def bytesOf (l : List Nat) : Bytes := l.map UInt8.ofNat

/- No RFC rule: a test value for the examples below -/
def host : Bytes := bytesOf hostCodes
/- No RFC rule: a test value for the examples below -/
def asciiInside : Bytes := bytesOf (userCodes ++ [64] ++ hostCodes)
/- No RFC rule: a test value for the examples below -/
def utf8Inside : Bytes := bytesOf (greekCodes ++ [64] ++ hostCodes)
/- No RFC rule: a test value for the examples below -/
def asciiOutside : Bytes := bytesOf (userCodes ++ [64] ++ otherCodes)
/- No RFC rule: a test value for the examples below -/
def utf8Outside : Bytes := bytesOf (greekCodes ++ [64] ++ otherCodes)

theorem codes_bytesOf (l : List Nat) (small : ∀ c ∈ l, c < 256) : (bytesOf l).codes = l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [bytesOf, Bytes.codes, List.map_cons, List.map_map] at ih ⊢
    rw [ih (fun x hx => small x (List.mem_cons_of_mem _ hx))]
    simp [Nat.mod_eq_of_lt (small c (List.mem_cons_self ..))]

/- No RFC rule: a test value for the examples below -/
def smtp (b : Bytes) : GeneralName :=
  .otherName oidSmtpUTF8Mailbox (.prim (Tag.univ Asn1Spec.StringKind.utf8.tagNumber) b)
/- No RFC rule: a test value for the examples below -/
def subtree : GeneralSubtree := ⟨.rfc822Name host, 0, none⟩

theorem mailAddress_rfc822 (R : Recognition) (b : Bytes) :
    R.MailAddress (.rfc822Name b) = some b.codes := rfl

theorem mailAddress_smtp (R : Recognition) (aware : R.SmtpUtf8Aware) (b : Bytes) :
    R.MailAddress (smtp b) = some b.codes := by
  simp [Recognition.MailAddress, GeneralName.smtpUtf8Mailbox?, smtp, aware]

theorem constraintForm_smtp (R : Recognition) (aware : R.SmtpUtf8Aware) (b : Bytes) :
    R.ConstraintForm (smtp b) = .rfc822Name := by
  simp [Recognition.ConstraintForm, mailAddress_smtp R aware]

/-- For an RFC 9598 application, a mail address and the unbounded
rfc822Name subtree compare by `MailWithin9598`. -/
theorem inSubtree_mail (R : Recognition) (M : NameMatching) (g : GeneralName) (n : List Nat)
    (aware : R.SmtpUtf8Aware) (addr : R.MailAddress g = some n) :
    R.InSubtree M g subtree ↔ MailWithin9598 n hostCodes := by
  unfold Recognition.InSubtree
  rw [addr]
  simp [subtree, aware, GeneralSubtree.Unbounded, host,
    codes_bytesOf hostCodes (by decide)]

/-- "example.com" is an RFC 5321 domain. -/
theorem host_domain : MailDomain hostCodes := by
  refine Or.inl ⟨[[101, 120, 97, 109, 112, 108, 101], [99, 111, 109]], by decide, ?_, rfl⟩
  simp [SubDomain, isLdh, isLetDig, isAlpha, isUpper, isLower, isDigit]

theorem within (lp : List Nat) (nonempty : lp ≠ []) :
    MailWithin9598 (lp ++ [64] ++ hostCodes) hostCodes :=
  ⟨lp, hostCodes, hostCodes, rfl, nonempty, by decide, host_domain, Or.inr ⟨by decide, rfl⟩,
    Or.inr ⟨by decide, rfl⟩⟩

/-- Against a host constraint, the address's last `c.length` octets must
equal the constraint, ignoring ASCII case. -/
theorem mailWithin_host_suffix {n c : List Nat} (noAt : 64 ∉ c) (noDot : c.head? ≠ some 46)
    (h : MailWithin9598 n c) : CiEq (n.drop (n.length - c.length)) c := by
  obtain ⟨lp, d, cd, rfl, -, -, -, part, inside⟩ := h
  obtain ⟨clp, rfl, -⟩ | ⟨-, rfl⟩ := part
  · exact absurd (by simp) noAt
  · obtain ⟨r, rfl, -⟩ | ⟨-, same⟩ := inside
    · exact absurd rfl noDot
    · have length : d.length = cd.length := by
        simpa using congrArg List.length same
      have drop : (lp ++ [64] ++ d).drop ((lp ++ [64] ++ d).length - cd.length) = d := by
        have prefixLength : (lp ++ [64] ++ d).length - cd.length = (lp ++ [64]).length := by
          simp only [List.length_append, List.length_singleton]
          omega
        rw [prefixLength, List.drop_left]
      rw [drop]
      exact same

theorem outside (lp : List Nat) : ¬ MailWithin9598 (lp ++ [64] ++ otherCodes) hostCodes := by
  intro h
  have suffix := mailWithin_host_suffix (by decide) (by decide) h
  have drop : (lp ++ [64] ++ otherCodes).drop ((lp ++ [64] ++ otherCodes).length - hostCodes.length) =
      [104, 101, 114, 46, 101, 120, 97, 109, 112, 108, 101] := by
    simp [otherCodes, hostCodes, List.drop_append]
  rw [drop] at suffix
  simp [CiEq, hostCodes, foldCase, isUpper] at suffix

/-- The pair: both forms inside, neither form outside. -/
theorem paired (R : Recognition) (M : NameMatching) (aware : R.SmtpUtf8Aware) :
    R.InSubtree M (.rfc822Name asciiInside) subtree ∧
    R.InSubtree M (smtp utf8Inside) subtree ∧
    ¬ R.InSubtree M (.rfc822Name asciiOutside) subtree ∧
    ¬ R.InSubtree M (smtp utf8Outside) subtree := by
  rw [inSubtree_mail R M _ _ aware (mailAddress_rfc822 R _),
    inSubtree_mail R M _ _ aware (mailAddress_smtp R aware _),
    inSubtree_mail R M _ _ aware (mailAddress_rfc822 R _),
    inSubtree_mail R M _ _ aware (mailAddress_smtp R aware _)]
  simp only [asciiInside, utf8Inside, asciiOutside, utf8Outside]
  rw [codes_bytesOf _ (by decide), codes_bytesOf _ (by decide), codes_bytesOf _ (by decide),
    codes_bytesOf _ (by decide)]
  exact ⟨within _ (by decide), within _ (by decide), outside _, outside _⟩

/-- Permitted: a certificate holding an SmtpUTF8Mailbox outside every
processed rfc822Name subtree must be rejected, by the mail subtree alone. -/
theorem smtp_outside_permitted_rejected (R : Recognition) (M : NameMatching) (crit : Bool)
    (ex : Option (List GeneralSubtree)) (q : Parsed) (aware : R.SmtpUtf8Aware)
    (processed : R.ProcessesSubtree subtree)
    (holds : q.ConstrainedName (smtp utf8Outside)) :
    SubtreesMustReject R M crit (some [subtree]) ex q := by
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨[subtree], smtp utf8Outside, rfl, holds,
    ⟨subtree, List.mem_singleton_self _, processed, ?_⟩, ?_⟩)))
  · rw [constraintForm_smtp R aware]
    rfl
  · rintro ⟨t, member, -, -, inside⟩
    rw [List.mem_singleton] at member
    subst member
    exact (paired R M aware).2.2.2 inside

/-- Excluded: a certificate holding an SmtpUTF8Mailbox inside a processed
excluded rfc822Name subtree must be rejected. -/
theorem smtp_inside_excluded_rejected (R : Recognition) (M : NameMatching) (crit : Bool)
    (pe : Option (List GeneralSubtree)) (q : Parsed) (aware : R.SmtpUtf8Aware)
    (processed : R.ProcessesSubtree subtree)
    (holds : q.ConstrainedName (smtp utf8Inside)) :
    SubtreesMustReject R M crit pe (some [subtree]) q :=
  Or.inr (Or.inr (Or.inl ⟨[subtree], subtree, smtp utf8Inside, rfl, List.mem_singleton_self _,
    processed, holds, (paired R M aware).2.1⟩))

end MailExamples

end X509Spec

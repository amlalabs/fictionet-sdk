import Asn1.Spec.Ber
import Asn1.Spec.Same
import Charsets.Iso2022
import Charsets.PrepFacts
import Charsets.Repertoire

section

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


end

end X509Spec

end

import X509.Spec.ProtoSpec.DerContent
import X509.Spec.ProtoSpec.DerTime
import X509.Spec.ProtoSpec.Mailbox
import X509.Spec.ProtoSpec.Uri
import X509.Spec.ProtoSpec.LdapCore
import X509.Spec.ProtoSpec.LdapFilter
import X509.Spec.ProtoSpec.CertCore
import X509.Spec.ProtoSpec.CertTbs
import X509.Spec.ProtoSpec.ExtOids
import X509.Spec.ProtoSpec.ExtNaming
import X509.Spec.ProtoSpec.GeneralName
import X509.Spec.ProtoSpec.OrAddress
import X509.Spec.ProtoSpec.ExtValues
import X509.Spec.ProtoSpec.ExtValueType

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

import Charsets.PrepFacts
import Charsets.Iso2022
import Charsets.Repertoire

/-
X.509 certificate specification, written from RFC 5280 sections 4.1 and 4.2.

## MUST table

Names are in `X509Spec` unless qualified. `Parsed.Violates` states the
certificate-local issuer rules, `Parsed.ViolatesIssuance` the rules needing
issuer facts, and `Parsed.Must` the mandatory receiver rejections. Their
respective constructors identify individual rules. `Conforming` and
`EncoderSpec` require every issuer rule; `ParserSpec` preserves the RFC's
distinction between issuer duties and mandatory receiver rejections.
Section 6.1 path validation lives in `X509PathSpec`. CRL syntax in section
5 and pre-storage IDN/IRI conversion are outside the scope stated below.

| RFC 5280 section | Mandatory rule | Definition |
| --- | --- | --- |
| 4.1, Appendix A | A certificate is the complete DER Certificate sequence, with the declared explicit tags, optional fields and defaults. | `Certificate.Syntax`, `Certificate.der`, `Denotes`, `Der.WF` |
| 4.1.1.2, 4.1.2.3 | Inner and outer signature algorithm identifiers agree. | `Parsed.Violates`, `CertRule.signatureAlgorithmMismatch` |
| 4.1.2.1 | Extensions require v3; unique identifiers require v2 or v3; receivers recognize v3. | `Parsed.Violates`, `CertRule.extensionsNotV3`, `CertRule.uniqueIdentifierOutsideV2V3`, `Parsed.Uses`, `ParserSpec` |
| 4.1.2.2 | Serial number is positive, at most twenty octets for an issuer, and supported through twenty octets by a user. | `Parsed.Violates`, `CertRule.serialNotPositive`, `CertRule.serialTooLong`, `intContent`, `ParserSpec` |
| 4.1.2.2 | A CA never reuses a serial number for distinct certificates. | `Parsed.ViolatesIssuance`, `IssuanceRule.serialNumberReused` |
| 4.1.2.4 | Issuer is a nonempty distinguished name with the declared attribute syntaxes. | `Parsed.Violates`, `CertRule.issuerEmpty`, `AttributeValueOk`, `DName.Syntax` |
| 4.1.2.4, 4.1.2.6 | DirectoryStrings use PrintableString or UTF8String except for the stated legacy exceptions. | `Parsed.ViolatesIssuance`, `IssuanceRule.directoryStringEncoding`, `IssuanceContext.LegacyAttribute`, `IssuanceContext.SubjectLegacyAttribute` |
| 4.1.2.4, 4.1.2.6 | Receive the mandatory country, organization, organizational unit, DN qualifier, state, common name, serial number and domainComponent attributes. | `AttributeValueOk`, `directoryStringBound`, `ParserSpec` |
| 4.1.2.4, 4.1.2.6, 7.1 | Process subject and issuer DNs for name chaining with the required matching rules. | `DnMatch`, `RdnMatch`, `AtvMatch`, `NameMatching.valueMatch`, `Parsed.SelfIssued` |
| 4.1.2.5 | Issuers use UTCTime through 2049, GeneralizedTime thereafter; users process either form. | `Parsed.ViolatesCaOnly`, `CaOnlyRule.validityNotUtcBefore2050`, `Time.Syntax`, `ParserSpec` |
| 4.1.2.5 | No valid path remains once early certificate status maintenance has ended. | `Parsed.ViolatesIssuance`, `IssuanceRule.statusMaintenanceEndedWithValidPath` |
| 4.1.2.5.1 | UTCTime uses UTC Z and seconds; years 50..99 mean 1950..1999 and 00..49 mean 2000..2049. | `UtcOk`, `utcContent`, `DateTime`, `Time.Syntax` |
| 4.1.2.5.2 | GeneralizedTime uses UTC Z and seconds, without fractions. | `GenOk`, `genContent`, `Parsed.Violates`, `CertRule.fractionalSeconds` |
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
| 4.2.1.4 | Interpret critical policy qualifiers or reject; anyPolicy has only the defined qualifier types. | `Parsed.Must`, `MandatoryReject.uninterpretableCriticalPolicyQualifier`, `Parsed.Violates`, `CertRule.anyPolicyOtherQualifier` |
| 4.2.1.4 | Do not issue explicitText as VisibleString or BMPString. | `Parsed.Violates`, `CertRule.explicitTextEncoding` |
| 4.2.1.5 | Do not map policies to or from anyPolicy. | `Parsed.Violates`, `CertRule.policyMappingAnyPolicy` |
| 4.2.1.6 | The CA verifies every SAN identity; mailbox identities use rfc822Name and are not disguised as DNS names. | `Parsed.ViolatesIssuance`, `IssuanceRule.subjectAlternativeNameUnverified`, `IssuanceRule.mailboxIdentityWrongForm`, `IssuanceRule.dnsNameRepresentsMailbox` |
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
| 7.1, via 4.2.1.10 | Support PrintableString and UTF8String, six-step LDAP string preparation, caseIgnoreMatch, insignificant spaces and DN/RDN comparison. | `NameMatching.transcode`, `NameMatching.stringMatch`, `NameMatching.valueMatch`, `DnMatch`, `RdnMatch`, `Charsets.prepare` |
| 7.2, 7.3, 7.5, via 4.2.1.10 | DNS/domainComponent and mailbox domains compare case-insensitively; DNS constraints compare labels. | `CiEq`, `DnsWithin`, `NameMatching.valueMatch`, `Rfc822Within` |
| RFC 9549 2.2; RFC 9598 6 | An application that processes SmtpUTF8Mailbox applies rfc822Name constraints to it and to rfc822Name by domain, local parts stripped. | `oidSmtpUTF8Mailbox`, `Recognition.SmtpUtf8Aware`, `Recognition.MailAddress`, `Recognition.ConstraintForm`, `MailWithin9598`, `Recognition.InSubtree`, `SubtreesMustReject` |
| Appendix A.1 | ORAddress upper bounds are mandatory. | `ORAddressSyntax`, `BuiltInStandardAttributesOk`, `ExtensionAttributesOk` |
| Appendix B | PrintableString excludes @ and underscore; named bits omit trailing zero bits; support OIDs through twenty arcs and values through 2^28-1. | `strChars`, `Charsets.IsPrintable`, `NoTrailingZero`, `OidValid`, `oidContent` |
| RFC 1034 section 3.5; RFC 1123 section 2.1 | DNS names obey the label grammar, including digit-leading host labels. | `DnsLabel`, `DnsSubdomain` |
| RFC 2821 section 4.1.2 | Mailboxes obey local-part and domain syntax. | `Mailbox`, `LocalPart`, `MailDomain` |
| RFC 3986 sections 2, 3 | URIs obey absolute URI, authority, path, query, fragment and escaping syntax. | `Uri3986`, `Uri5280`, `Authority`, `HierPart` |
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
  below. The unresolved dependencies listed below prevent treating this
  file as a complete conformance specification yet.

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
  RFC 4491. Here parameters are any single DER value and keys are bit
  strings.
* Issuer state is an input, not a scope exclusion. `IssuanceContext`
  describes actual issued certificates, CRLs, verified names, allocations,
  retrieved resources and valid paths. `IssuanceRule` checks serial and DN
  uniqueness, subject/issuer encoding, key identifier linkage, SAN
  verification, resource contents and retirement after status maintenance.
  These relations must describe the actual world, not selected subsets.
* Certification path validation (section 6.1) is in `X509PathSpec`.
  The usage restrictions that sections 4.2.1.3, 4.2.1.9 and
  4.2.1.12 place on a single certificate are kept (`MayVerifyCertSignatures`,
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
  Outside the current definitions: the IDN and IRI conversions of 7.2 to
  7.5, which act on names before they are stored in a certificate.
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
* VideotexString, GraphicString, GeneralString and ObjectDescriptor
  contents inside open types: any octets are taken. Entries of the
  International Register that `Charsets.Iso2022` does not hold define
  these types, so reading them takes the register as a parameter, which
  this spec does not have. No field of RFC 5280 has one of these types.
  TeletexString is read in full (`teletexChars`).
* Inside open types (ANY: algorithm parameters, attribute values of
  unknown types, otherName values, unknown policy qualifiers): the DER
  value rules are enforced for every universal type RFC 5280 uses; for a
  universal SET the spec accepts either SET ordering (strictly increasing
  tags, X.690 10.3, since SET components have distinct tags) or SET OF
  ordering (by encoding, X.690 11.6), since the open type does not say
  which it is. REAL, RELATIVE-OID, EXTERNAL, EMBEDDED PDV and CHARACTER
  STRING have content/shape checks, and reserved universal tags are
  excluded using the X.680 (2002) tag assignments.
* Extensions defined outside RFC 5280: a parser that recognizes one is
  outside this spec; here every extension not in `knownExtensionOids` is
  unrecognized.
-/

namespace X509Spec

open Classical

noncomputable section

/-! ## Bytes and characters -/

abbrev Bytes := List UInt8

def Bytes.codes (b : Bytes) : List Nat := b.map UInt8.toNat

def isUpper (c : Nat) : Prop := 65 ≤ c ∧ c ≤ 90
def isLower (c : Nat) : Prop := 97 ≤ c ∧ c ≤ 122
def isAlpha (c : Nat) : Prop := isUpper c ∨ isLower c
def isDigit (c : Nat) : Prop := 48 ≤ c ∧ c ≤ 57
def isHexDig (c : Nat) : Prop := isDigit c ∨ (65 ≤ c ∧ c ≤ 70) ∨ (97 ≤ c ∧ c ≤ 102)
def isLetDig (c : Nat) : Prop := isAlpha c ∨ isDigit c
def isLdh (c : Nat) : Prop := isLetDig c ∨ c = 45

/-- ASCII case folding for ABNF literal strings, which are case-insensitive
(RFC 2234 section 2.3). -/
def foldCase (c : Nat) : Nat := if isUpper c then c + 32 else c

def CiEq (a b : List Nat) : Prop := a.map foldCase = b.map foldCase

/-- Decimal value of a digit string. -/
def decValue (s : List Nat) : Nat := s.foldl (fun acc c => acc * 10 + (c - 48)) 0

/-! ## Part 1. DER (X.690), the encoding RFC 5280 section 4.1 requires

"For signature calculation, the data that is to be signed is encoded using
the ASN.1 distinguished encoding rules (DER) [X.690]" (section 4.1). A
certificate is exactly the DER encoding of a `Certificate` value. -/

/-- Minimal base-128 digits, most significant first (X.690 8.1.2.4.2 and
8.19.2: the leading octet of a subidentifier or tag number is never 0x80). -/
def base128 (n : Nat) : List Nat :=
  if _h : n < 128 then [n] else base128 (n / 128) ++ [n % 128]
termination_by n
decreasing_by omega

/-- Set bit 8 on every base-128 digit but the last (X.690 8.1.2.4.2, 8.19.2). -/
def setHigh : List Nat → List Nat
  | [] => []
  | [d] => [d]
  | d :: ds => (d + 128) :: setHigh ds

/-- Minimal big-endian base-256 digits of a positive length (X.690 8.1.3.5,
10.1: no leading zero octet in the long form). -/
def be256 (n : Nat) : List Nat :=
  if _h : n < 256 then [n] else be256 (n / 256) ++ [n % 256]
termination_by n
decreasing_by omega

/-- Fixed-width big-endian encoding of `v` in `k` octets. -/
def fixedBE (k v : Nat) : List Nat :=
  (List.range k).reverse.map (fun i => v / 256 ^ i % 256)

inductive TagClass where
  | universal
  | application
  | context
  | priv
  deriving DecidableEq, Repr

structure Tag where
  cls : TagClass
  num : Nat
  deriving DecidableEq, Repr

def TagClass.bits : TagClass → Nat
  | .universal => 0x00
  | .application => 0x40
  | .context => 0x80
  | .priv => 0xC0

def TagClass.rank : TagClass → Nat
  | .universal => 0
  | .application => 1
  | .context => 2
  | .priv => 3

/-- Identifier octets (X.690 8.1.2): low-tag-number form for tag numbers up
to 30, high-tag-number form with minimal base-128 digits from 31 on. -/
def identOctets (t : Tag) (constructed : Bool) : List Nat :=
  let lead := t.cls.bits + (if constructed then 0x20 else 0)
  if t.num ≤ 30 then [lead + t.num]
  else (lead + 31) :: setHigh (base128 t.num)

/-- Length octets (X.690 8.1.3, 10.1): definite form only; short form below
128; otherwise the long form with the fewest octets. -/
def lengthOctets (n : Nat) : List Nat :=
  if n < 128 then [n] else (0x80 + (be256 n).length) :: be256 n

/-- X.690 8.1.3.5 c): the long-form initial octet 0xFF is reserved, so at
most 126 subsequent length octets. -/
def LengthEncodable (n : Nat) : Prop := n < 128 ∨ (be256 n).length ≤ 126

def tlv (t : Tag) (constructed : Bool) (content : Bytes) : Bytes :=
  (identOctets t constructed ++ lengthOctets content.length).map UInt8.ofNat ++ content

/-- A DER value: primitive (content octets) or constructed (a list of
values). The primitive/constructed bit comes from the constructor. -/
inductive Der where
  | prim (t : Tag) (content : Bytes)
  | cons (t : Tag) (children : List Der)
  deriving Repr

def Der.tag : Der → Tag
  | .prim t _ => t
  | .cons t _ => t

mutual
def Der.encode : Der → Bytes
  | .prim t c => tlv t false c
  | .cons t cs => tlv t true (Der.encodeAll cs)

def Der.encodeAll : List Der → Bytes
  | [] => []
  | d :: ds => Der.encode d ++ Der.encodeAll ds
end

def tU (n : Nat) : Tag := ⟨.universal, n⟩
def tC (n : Nat) : Tag := ⟨.context, n⟩

/-! ### Content octets of the universal types -/

/-- Minimal two's complement, big-endian (X.690 8.3.2: the first nine bits
are never all zero or all one). -/
def intBytes (v : Int) : List Nat :=
  if h : -128 ≤ v ∧ v < 128 then [(v % 256).toNat]
  else intBytes (v / 256) ++ [(v % 256).toNat]
termination_by v.natAbs
decreasing_by omega

def intContent (v : Int) : Bytes := (intBytes v).map UInt8.ofNat

/-- BOOLEAN content (X.690 8.2, 11.1: TRUE is 0xFF in DER). -/
def boolContent (b : Bool) : Bytes := if b then [0xFF] else [0x00]

def bitsValue (bs : List Bool) : Nat :=
  bs.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0

/-- BIT STRING content (X.690 8.6, 11.2.1): one octet giving the number of
unused bits, then the bits, first bit in bit 8 of the first octet, unused
bits zero. The empty bit string is the single octet 0x00. -/
def bitContent (bs : List Bool) : Bytes :=
  let unused := (8 - bs.length % 8) % 8
  let padded := bs ++ List.replicate unused false
  (unused :: fixedBE ((bs.length + 7) / 8) (bitsValue padded)).map UInt8.ofNat

/-- A bit string of a type with a named bit list has no trailing zero bits
in DER (X.690 11.2.2). -/
def NoTrailingZero (bs : List Bool) : Prop := bs.getLast? ≠ some false

/-- An OBJECT IDENTIFIER, as its arcs. -/
abbrev Oid := List Nat

/-- X.690 8.19.4: at least two arcs; the first is 0, 1 or 2; under 0 and 1
the second is below 40. -/
def OidValid : Oid → Prop
  | a :: b :: _ => a ≤ 2 ∧ (a < 2 → b < 40)
  | _ => False

def oidSubids : Oid → List Nat
  | a :: b :: r => (40 * a + b) :: r
  | o => o

/-- OBJECT IDENTIFIER content (X.690 8.19): subidentifiers in minimal
base-128, the first combining the first two arcs. -/
def oidContent (o : Oid) : Bytes :=
  ((oidSubids o).flatMap (fun s => setHigh (base128 s))).map UInt8.ofNat

/-! ### Character string types (X.680 clause 41, RFC 3629) -/

inductive StrKind where
  | utf8
  | numeric
  | printable
  | teletex
  | ia5
  | visible
  | universal
  | bmp
  deriving DecidableEq, Repr

def StrKind.tagNum : StrKind → Nat
  | .utf8 => 12
  | .numeric => 18
  | .printable => 19
  | .teletex => 20
  | .ia5 => 22
  | .visible => 26
  | .universal => 28
  | .bmp => 30

def StrKind.ofTagNum : Nat → Option StrKind
  | 12 => some .utf8
  | 18 => some .numeric
  | 19 => some .printable
  | 20 => some .teletex
  | 22 => some .ia5
  | 26 => some .visible
  | 28 => some .universal
  | 30 => some .bmp
  | _ => none

/-- PrintableString repertoire (X.680 41.4): A-Z a-z 0-9 space ' ( ) + , - . / : = ? -/
def isPrintableChar (c : Nat) : Prop :=
  isAlpha c ∨ isDigit c ∨ c ∈ [32, 39, 40, 41, 43, 44, 45, 46, 47, 58, 61, 63]

abbrev utf8Tail (t : Nat) : Prop := 0x80 ≤ t ∧ t ≤ 0xBF

/-- The characters of a well-formed UTF-8 string (RFC 3629 section 4: no
overlong forms, no surrogates, nothing above U+10FFFF), or none. Every scalar
value is accepted, whichever version of Unicode assigned it: the UTF8String
of DirectoryString (RFC 5280 4.1.2.4) is defined in Appendix A.1 with "The
content of this type conforms to RFC 3629", and RFC 3629 section 3 defines
UTF-8 for U+0000 to U+10FFFF without the surrogates. -/
def utf8Decode : List Nat → Option (List Nat)
  | [] => some []
  | b :: rest =>
    if b < 0x80 then (utf8Decode rest).map (b :: ·)
    else match rest with
      | [] => none
      | t1 :: r1 =>
        if 0xC2 ≤ b ∧ b ≤ 0xDF ∧ utf8Tail t1 then
          (utf8Decode r1).map (((b - 0xC0) * 64 + (t1 - 0x80)) :: ·)
        else match r1 with
          | [] => none
          | t2 :: r2 =>
            if ((b = 0xE0 ∧ 0xA0 ≤ t1 ∧ t1 ≤ 0xBF) ∨ (0xE1 ≤ b ∧ b ≤ 0xEC ∧ utf8Tail t1) ∨
                (b = 0xED ∧ 0x80 ≤ t1 ∧ t1 ≤ 0x9F) ∨ (0xEE ≤ b ∧ b ≤ 0xEF ∧ utf8Tail t1)) ∧
               utf8Tail t2 then
              (utf8Decode r2).map
                (((b - 0xE0) * 4096 + (t1 - 0x80) * 64 + (t2 - 0x80)) :: ·)
            else match r2 with
              | [] => none
              | t3 :: r3 =>
                if ((b = 0xF0 ∧ 0x90 ≤ t1 ∧ t1 ≤ 0xBF) ∨ (0xF1 ≤ b ∧ b ≤ 0xF3 ∧ utf8Tail t1) ∨
                    (b = 0xF4 ∧ 0x80 ≤ t1 ∧ t1 ≤ 0x8F)) ∧ utf8Tail t2 ∧ utf8Tail t3
                then
                  (utf8Decode r3).map
                    (((b - 0xF0) * 262144 + (t1 - 0x80) * 4096 + (t2 - 0x80) * 64 +
                      (t3 - 0x80)) :: ·)
                else none

/-- Number of characters of a well-formed UTF-8 string, or none. -/
def utf8Count (s : List Nat) : Option Nat := (utf8Decode s).map List.length

/-- BMPString: UCS-2 code units, big-endian, from ISO/IEC 10646-1:2000,
the edition cited by X.680 (2002) 2.2 and 37.15 (RFC 5280's X.680 reference).
Allocated and private use positions only; X.690 (2002) 8.21.8. -/
def ucs2Decode : List Nat → Option (List Nat)
  | [] => some []
  | a :: b :: r =>
    if Charsets.IsBmp2000 (a * 256 + b) then (ucs2Decode r).map ((a * 256 + b) :: ·)
    else none
  | _ => none

/-- UniversalString: UCS-4 positions, big-endian, from ISO/IEC 10646-1:2000
(X.680 (2002) 37.6, 37.7; X.690 (2002) 8.21.7). This includes that edition's
private use groups above 10FFFF. RFC 4518 preparation prohibits those
positions, so acceptance as a string does not imply a successful comparison. -/
def ucs4Decode : List Nat → Option (List Nat)
  | [] => some []
  | a :: b :: c :: d :: r =>
    let u := ((a * 256 + b) * 256 + c) * 256 + d
    if Charsets.IsUcs2000 u then (ucs4Decode r).map (u :: ·) else none
  | _ => none

/-- The cited edition admits private use in the BMP and in the upper
groups, but not unallocated positions, surrogates or plane endings. A
character added in Unicode 3.2 remains valid UTF-8 under RFC 3629. -/
example :
    ucs2Decode [0xE0, 0x00] = some [0xE000] ∧
    ucs2Decode [0x02, 0x20] = none ∧
    ucs2Decode [0xD8, 0x00] = none ∧
    ucs2Decode [0xFF, 0xFE] = none ∧
    ucs4Decode [0x00, 0xE0, 0x00, 0x00] = some [0xE00000] ∧
    ucs4Decode [0x60, 0x00, 0x00, 0x00] = some [0x60000000] ∧
    ucs4Decode [0x00, 0x01, 0x00, 0x00] = none ∧
    ucs4Decode [0x60, 0x00, 0xFF, 0xFF] = none ∧
    utf8Decode [0xC8, 0xA0] = some [0x0220] ∧
    Charsets.prepare .caseIgnore [0xE00000] = none := by
  decide +kernel

/-- TeletexString (X.690 8.23.5 and 11.4; 8.21.5 and 11.4 in the 2002
edition): the characters the contents code in DER, or none when the contents
are not the DER coding of a TeletexString value. The contents are read with
the ISO/IEC 2022 reader of `Charsets.Iso2022`, over the register entries
that define the type (X.680 Table 8) and from the assumed designations of
X.690 Table 3. A character is SPACE, DELETE, a graphic character of one of
the sets, a control function or a control sequence; designations and shifts
are not characters. The characters meet the T.61 and ISO/IEC 6937
combination rules, and the contents are the one coding X.690 11.4 leaves. -/
def teletexChars (c : Bytes) : Option (List Charsets.Iso2022.Elem) :=
  match Charsets.Iso2022.teletex.reads Charsets.Iso2022.held .gl c.codes with
  | some es =>
    if Charsets.Iso2022.combining es = true ∧
        Charsets.Iso2022.derCoding Charsets.Iso2022.held Charsets.Iso2022.teletex
          Charsets.Iso2022.teletex.initial es = some c.codes
    then some es else none
  | none => none

/-- `teletexChars` gives the value that the contents code in DER. -/
theorem teletexChars_eq_some_iff (c : Bytes) (es : List Charsets.Iso2022.Elem) :
    teletexChars c = some es ↔
      Charsets.Iso2022.Der Charsets.Iso2022.held Charsets.Iso2022.teletex c.codes es := by
  unfold teletexChars Charsets.Iso2022.Der
  constructor
  · intro h
    split at h
    · next es' he =>
      split at h
      · next hc =>
        cases h
        exact ⟨he, hc.1, hc.2⟩
      · cases h
    · cases h
  · rintro ⟨he, hcomb, hder⟩
    rw [he]
    simp [hcomb, hder]

/-- The characters of a string of the given kind as numbers, or none when
the content is not in the type's repertoire. The characters of a
TeletexString are not numbers; they are `teletexChars`. -/
noncomputable def strCodes (k : StrKind) (c : Bytes) : Option (List Nat) :=
  let n := c.codes
  match k with
  | .utf8 => utf8Decode n
  | .numeric => if ∀ x ∈ n, isDigit x ∨ x = 32 then some n else none
  | .printable => if ∀ x ∈ n, isPrintableChar x then some n else none
  | .teletex => none
  | .ia5 => if ∀ x ∈ n, x < 128 then some n else none
  | .visible => if ∀ x ∈ n, 32 ≤ x ∧ x ≤ 126 then some n else none
  | .universal => ucs4Decode n
  | .bmp => ucs2Decode n

/-- Character count of a string of the given kind, or none when the content
is not in the type's repertoire. SIZE constraints count characters. -/
noncomputable def strChars (k : StrKind) (c : Bytes) : Option Nat :=
  match k with
  | .teletex => (teletexChars c).map List.length
  | _ => (strCodes k c).map List.length

/-- A TeletexString of four octets with one character: ESC 2/8 7/6
designates entry 103 as G0, and 2/1 is its inverted exclamation mark. The
same octets after a designation of entry 102, which is G0 from the start
(X.690 Table 3), are not DER (X.690 11.4), so they are not TeletexString
contents in a certificate. -/
example : (teletexChars [0x1B, 0x28, 0x76, 0x21]).map List.length = some 1 ∧
    teletexChars [0x1B, 0x28, 0x75, 0x1B, 0x28, 0x76, 0x21] = none := by decide +kernel

/-- A character string value: its type and its content octets. -/
structure Str where
  kind : StrKind
  content : Bytes
  deriving Repr

def Str.der (s : Str) : Der := .prim (tU s.kind.tagNum) s.content

/-- The string's characters lie in its type's repertoire and number between
`lo` and `hi` (`hi = none` is MAX). -/
def Str.SizeIn (s : Str) (lo : Nat) (hi : Option Nat) : Prop :=
  ∃ n, strChars s.kind s.content = some n ∧ lo ≤ n ∧ (∀ h, hi = some h → n ≤ h)

/-! ### UTCTime and GeneralizedTime (X.690 11.7, 11.8; RFC 5280 4.1.2.5) -/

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

def isLeapYear (y : Nat) : Prop := y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0)

noncomputable def daysIn (y m : Nat) : Nat :=
  if m = 2 then (if isLeapYear y then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- A calendar date and time of day, Gregorian. Seconds may be 60 (a leap
second, allowed by ISO 8601 which both time types follow); applications may
refuse it (`Choice.leapSecond`). Fractional digits omit trailing zeros
(X.690 11.7.3). -/
def DateTime.Valid (d : DateTime) : Prop :=
  1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ daysIn d.year d.month ∧
  d.hour ≤ 23 ∧ d.minute ≤ 59 ∧ d.second ≤ 60 ∧
  (∀ x ∈ d.frac, x ≤ 9) ∧ d.frac.getLast? ≠ some 0

def digits2 (n : Nat) : List Nat := [48 + n / 10 % 10, 48 + n % 10]
def digits4 (n : Nat) : List Nat := [48 + n / 1000 % 10, 48 + n / 100 % 10, 48 + n / 10 % 10, 48 + n % 10]

/-- UTCTime in DER: YYMMDDHHMMSSZ (X.690 11.8; RFC 5280 4.1.2.5.1). YY of
50 or more means 19YY, below 50 means 20YY, so the year is 1950..2049. -/
def utcContent (d : DateTime) : Bytes :=
  (digits2 (d.year % 100) ++ digits2 d.month ++ digits2 d.day ++ digits2 d.hour ++
    digits2 d.minute ++ digits2 d.second ++ [90]).map UInt8.ofNat

def UtcOk (d : DateTime) : Prop := d.Valid ∧ 1950 ≤ d.year ∧ d.year ≤ 2049 ∧ d.frac = []

/-- GeneralizedTime in DER: YYYYMMDDHHMMSS[.f+]Z with the point option "."
and no trailing zeros (X.690 11.7). -/
def genContent (d : DateTime) : Bytes :=
  (digits4 d.year ++ digits2 d.month ++ digits2 d.day ++ digits2 d.hour ++
    digits2 d.minute ++ digits2 d.second ++
    (if d.frac = [] then [] else 46 :: d.frac.map (· + 48)) ++ [90]).map UInt8.ofNat

def GenOk (d : DateTime) : Prop := d.Valid ∧ d.year ≤ 9999

/-! ### Ordering rules for SET OF (X.690 11.6) -/

def lexLe : List Nat → List Nat → Prop
  | [], _ => True
  | _ :: _, [] => False
  | x :: xs, y :: ys => x < y ∨ (x = y ∧ lexLe xs ys)

/-- X.690 11.6: SET OF components ascend as octet strings, the shorter
padded at its end with zero octets. -/
def derSetLe (a b : Bytes) : Prop :=
  let n := max a.length b.length
  lexLe (a.codes ++ List.replicate (n - a.length) 0) (b.codes ++ List.replicate (n - b.length) 0)

/-- X.690 10.3: SET components in DER ascend by tag (universal, application,
context-specific, private; then tag number). X.680 requires the components
of a SET to have distinct tags, so the order is strict. -/
def tagLt (a b : Tag) : Prop :=
  a.cls.rank < b.cls.rank ∨ (a.cls.rank = b.cls.rank ∧ a.num < b.num)

/-- Every adjacent pair is ordered. -/
def Chain {α : Type} (r : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => r a b ∧ Chain r (b :: rest)

def SetOfOrdered (cs : List Der) : Prop := Chain derSetLe (cs.map Der.encode)

/-! ### Well-formed DER values (any type)

Rules that hold for every DER value whatever its ASN.1 type. A typed value
in this spec is also required to be well formed, so these rules apply to
every TLV of a certificate, including open-type (ANY) contents. -/

/-- X.690 8.1.2.5 and 10.2: universal types whose encoding is constructed. -/
def universalConstructed (n : Nat) : Prop := n ∈ [8, 11, 16, 17, 29]

/-- X.690 8.5 and 11.3: canonical REAL contents, including the zero and
special values, minimal binary exponent and odd mantissa with base two
and scaling zero, or normalized decimal NR3. -/
def RealContent (c : Bytes) : Prop :=
  c = [] ∨ c ∈ [[0x40], [0x41]] ∨
  (∃ (negative : Bool) (exponent : Int) (mantissa : Nat),
    0 < mantissa ∧ mantissa % 2 = 1 ∧
    let eb := intContent exponent
    let k := eb.length
    k ≤ 255 ∧
    c = [UInt8.ofNat (128 + (if negative then 64 else 0) + (if k ≤ 3 then k - 1 else 3))] ++
      (if k ≤ 3 then [] else [UInt8.ofNat k]) ++ eb ++ (be256 mantissa).map UInt8.ofNat) ∨
  (∃ sign digits expSign expDigits,
    c.codes = [3] ++ sign ++ digits ++ [46, 69] ++ expSign ++ expDigits ∧
    (sign = [] ∨ sign = [45]) ∧ digits ≠ [] ∧ (∀ d ∈ digits, isDigit d) ∧
    digits.head? ≠ some 48 ∧ digits.getLast? ≠ some 48 ∧
    ((expSign = [43] ∧ expDigits = [48]) ∨
      ((expSign = [] ∨ expSign = [45]) ∧ expDigits ≠ [] ∧
        expDigits.head? ≠ some 48 ∧ ∀ d ∈ expDigits, isDigit d)))

/-- X.690 8.20: RELATIVE-OID uses nonempty, minimal base-128 arc
encodings, without the first-two-arc packing of OBJECT IDENTIFIER. -/
def RelativeOidContent (c : Bytes) : Prop :=
  ∃ arcs : List Nat, arcs ≠ [] ∧
    c = (arcs.flatMap (fun n => setHigh (base128 n))).map UInt8.ofNat

def UniversalPrimOk (n : Nat) (c : Bytes) : Prop :=
  match n with
  | 0 => False                                          -- end-of-contents, BER only
  | 1 => c = boolContent true ∨ c = boolContent false   -- 11.1
  | 2 => ∃ v, intContent v = c                          -- 8.3.2
  | 3 => ∃ bs, bitContent bs = c                        -- 8.6, 11.2.1
  | 5 => c = []                                         -- 8.8
  | 6 => ∃ o, OidValid o ∧ oidContent o = c             -- 8.19
  | 9 => RealContent c                                  -- 8.5, 11.3
  | 10 => ∃ v, intContent v = c                         -- 8.4
  | 13 => RelativeOidContent c                          -- 8.20
  | 23 => ∃ d, UtcOk d ∧ utcContent d = c               -- 11.8
  | 24 => ∃ d, GenOk d ∧ genContent d = c               -- 11.7
  | n =>
    if universalConstructed n then False
    else match StrKind.ofTagNum n with
      | some k => strChars k c ≠ none
      | none => n ∈ [4, 7, 21, 25, 27]

/-- X.690 8.18: EXTERNAL carries optional references and descriptor,
followed by exactly one encoding alternative. Implicit BIT STRING
contents obey the same unused-bit rules as a universal BIT STRING. -/
def ExternalComps (cs : List Der) : Prop :=
  ∃ direct indirect descriptor encoding,
    cs = direct ++ indirect ++ descriptor ++ [encoding] ∧
    (direct ≠ [] ∨ indirect ≠ []) ∧
    (direct = [] ∨ ∃ o, OidValid o ∧ direct = [.prim (tU 6) (oidContent o)]) ∧
    (indirect = [] ∨ ∃ i, indirect = [.prim (tU 2) (intContent i)]) ∧
    (descriptor = [] ∨ ∃ b, descriptor = [.prim (tU 7) b]) ∧
    ((∃ v, encoding = .cons (tC 0) [v]) ∨
     (∃ b, encoding = .prim (tC 1) b) ∨
     (∃ bs, encoding = .prim (tC 2) (bitContent bs)))

/-- X.680 (2002) 33.5 and 40.5, X.690 8.17 and 8.22: the automatically
tagged identification CHOICE shared by EMBEDDED PDV and CHARACTER STRING.
The outer identification tag is explicit because it tags a CHOICE. -/
def PdvIdentification (d : Der) : Prop :=
  (∃ a b, OidValid a ∧ OidValid b ∧
    d = .cons (tC 0) [.prim (tC 0) (oidContent a), .prim (tC 1) (oidContent b)]) ∨
  (∃ o, OidValid o ∧ d = .prim (tC 1) (oidContent o)) ∨
  (∃ i, d = .prim (tC 2) (intContent i)) ∨
  (∃ i o, OidValid o ∧
    d = .cons (tC 3) [.prim (tC 0) (intContent i), .prim (tC 1) (oidContent o)]) ∨
  (∃ o, OidValid o ∧ d = .prim (tC 4) (oidContent o)) ∨
  d = .prim (tC 5) []

/-- X.680 (2002) 33.5 and 40.5 prohibit data-value-descriptor in these
two types; the automatically assigned data/string-value tag is [2]. -/
def PdvComps (cs : List Der) : Prop :=
  ∃ identification content,
    cs = [.cons (tC 0) [identification], .prim (tC 2) content] ∧ PdvIdentification identification

def ConsOk (t : Tag) (cs : List Der) : Prop :=
  t.cls = .universal →
    universalConstructed t.num ∧
    (t.num = 17 → SetOfOrdered cs ∨ Chain tagLt (cs.map Der.tag)) ∧
    (t.num = 8 → ExternalComps cs) ∧
    (t.num = 11 ∨ t.num = 29 → PdvComps cs)

inductive Der.WF : Der → Prop
  | prim {t : Tag} {c : Bytes} :
      LengthEncodable c.length →
      (t.cls = .universal → UniversalPrimOk t.num c) →
      Der.WF (.prim t c)
  | cons {t : Tag} {cs : List Der} :
      LengthEncodable (Der.encodeAll cs).length →
      (∀ d ∈ cs, Der.WF d) →
      ConsOk t cs →
      Der.WF (.cons t cs)

/-- A byte string is one well-formed DER value. -/
def IsDerValue (b : Bytes) : Prop := ∃ d, Der.WF d ∧ d.encode = b

/-! ### Typed helpers -/

def seqDer (cs : List Der) : Der := .cons (tU 16) cs
def setDer (cs : List Der) : Der := .cons (tU 17) cs
def intDer (v : Int) : Der := .prim (tU 2) (intContent v)
def boolDer (b : Bool) : Der := .prim (tU 1) (boolContent b)
def oidDer (o : Oid) : Der := .prim (tU 6) (oidContent o)
def octetsDer (b : Bytes) : Der := .prim (tU 4) b
def bitsDer (bs : List Bool) : Der := .prim (tU 3) (bitContent bs)

def optDer {α : Type} (x : Option α) (f : α → Der) : List Der :=
  match x with
  | some a => [f a]
  | none => []

/-! ## Part 2. Name syntaxes imported by section 4.2.1.6 -/

/-- RFC 1034 3.5, as changed by RFC 1123 2.1: a label starts and ends with
a letter or digit, has letters, digits and hyphens inside, and is at most
63 characters. -/
def DnsLabel (l : List Nat) : Prop :=
  1 ≤ l.length ∧ l.length ≤ 63 ∧ (∀ c ∈ l, isLdh c) ∧
  (∀ c, l.head? = some c → isLetDig c) ∧ (∀ c, l.getLast? = some c → isLetDig c)

/-- <subdomain> of RFC 1034 3.5: labels joined by dots; the whole name is
at most 255 octets in wire form (RFC 1034 3.1). -/
def DnsSubdomain (s : List Nat) : Prop :=
  ∃ labels : List (List Nat), labels ≠ [] ∧ (∀ l ∈ labels, DnsLabel l) ∧
    s = [46].intercalate labels ∧ (labels.map (fun l => l.length + 1)).sum + 1 ≤ 255

/-- "preferred name syntax" (RFC 1034 3.5): <domain> ::= <subdomain> | " ". -/
def DnsPreferred (s : List Nat) : Prop := s = [32] ∨ DnsSubdomain s

/-- A star may replace a run of characters in a wildcard name. RFC 5280
4.2.1.6 does not impose TLS's whole-leftmost-label convention. This
relation describes possible expansions, not application name matching. -/
inductive StarExpansion : List Nat → List Nat → Prop
  | nil : StarExpansion [] []
  | literal {c : Nat} {ps ns : List Nat} :
      c ≠ 42 → StarExpansion ps ns → StarExpansion (c :: ps) (c :: ns)
  | star {ps ns run : List Nat} :
      StarExpansion ps ns → StarExpansion (42 :: ps) (run ++ ns)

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

/-- atext (RFC 2822 3.2.4). -/
def isAtext (c : Nat) : Prop :=
  isAlpha c ∨ isDigit c ∨
  c ∈ [33, 35, 36, 37, 38, 39, 42, 43, 45, 47, 61, 63, 94, 95, 96, 123, 124, 125, 126]

def Atom (a : List Nat) : Prop := a ≠ [] ∧ ∀ c ∈ a, isAtext c

def DotString (s : List Nat) : Prop :=
  ∃ atoms : List (List Nat), atoms ≠ [] ∧ (∀ a ∈ atoms, Atom a) ∧ s = [46].intercalate atoms

def isQtext (c : Nat) : Prop := c = 33 ∨ (35 ≤ c ∧ c ≤ 91) ∨ (93 ≤ c ∧ c ≤ 126)

/-- A run of characters from `ok` and quoted pairs (backslash, then a
character 32..126). -/
inductive Quoted (ok : Nat → Prop) : List Nat → Prop
  | nil : Quoted ok []
  | char {c : Nat} {r : List Nat} : ok c → Quoted ok r → Quoted ok (c :: r)
  | pair {c : Nat} {r : List Nat} : 32 ≤ c → c ≤ 126 → Quoted ok r → Quoted ok (92 :: c :: r)

def QuotedString (s : List Nat) : Prop := ∃ inner, s = 34 :: inner ++ [34] ∧ Quoted isQtext inner

def LocalPart (s : List Nat) : Prop := DotString s ∨ QuotedString s

/-- sub-domain = Let-dig [Ldh-str] (RFC 2821 4.1.2, 4.1.3). -/
def SubDomain (s : List Nat) : Prop :=
  s ≠ [] ∧ (∀ c ∈ s, isLdh c) ∧ (∀ c, s.head? = some c → isLetDig c) ∧
  (∀ c, s.getLast? = some c → isLetDig c)

/-- Snum = 1*3DIGIT, value 0..255 (RFC 2821 4.1.3). -/
def Snum (s : List Nat) : Prop := 1 ≤ s.length ∧ s.length ≤ 3 ∧ (∀ c ∈ s, isDigit c) ∧ decValue s ≤ 255

def IPv4AddressLiteral (s : List Nat) : Prop :=
  ∃ a b c d, Snum a ∧ Snum b ∧ Snum c ∧ Snum d ∧ s = a ++ [46] ++ b ++ [46] ++ c ++ [46] ++ d

def H16 (g : List Nat) : Prop := 1 ≤ g.length ∧ g.length ≤ 4 ∧ ∀ c ∈ g, isHexDig c

/-- `s` is the groups `gs` joined by colons. -/
def HexGroups (s : List Nat) (gs : List (List Nat)) : Prop :=
  (∀ g ∈ gs, H16 g) ∧ s = [58].intercalate gs

/-- IPv6-addr of RFC 2821 4.1.3. -/
def IPv6Addr2821 (s : List Nat) : Prop :=
  (∃ gs, gs.length = 8 ∧ HexGroups s gs) ∨
  (∃ a b ga gb, s = a ++ [58, 58] ++ b ∧ HexGroups a ga ∧ HexGroups b gb ∧
     ga.length ≤ 6 ∧ gb.length ≤ 6 ∧ ga.length + gb.length ≤ 6) ∨
  (∃ a v4 gs, s = a ++ [58] ++ v4 ∧ gs.length = 6 ∧ HexGroups a gs ∧ IPv4AddressLiteral v4) ∨
  (∃ a b v4 ga gb, s = a ++ [58, 58] ++ b ++ v4 ∧ HexGroups a ga ∧
     ((gb = [] ∧ b = []) ∨ (gb ≠ [] ∧ ∃ b', b = b' ++ [58] ∧ HexGroups b' gb)) ∧
     ga.length ≤ 4 ∧ gb.length ≤ 4 ∧ ga.length + gb.length ≤ 4 ∧ IPv4AddressLiteral v4)

/-- Ldh-str = *( ALPHA / DIGIT / "-" ) Let-dig -/
def LdhStr (s : List Nat) : Prop :=
  s ≠ [] ∧ (∀ c ∈ s, isLdh c) ∧ (∀ c, s.getLast? = some c → isLetDig c)

/-- dtext without controls (RFC 2822 3.4.1, with the RFC 2821 rule). -/
def isDtext (c : Nat) : Prop := (33 ≤ c ∧ c ≤ 90) ∨ (94 ≤ c ∧ c ≤ 126)

def AddressLiteral (s : List Nat) : Prop :=
  IPv4AddressLiteral s ∨
  (∃ tag a, s = tag ++ a ∧ CiEq tag [73, 80, 118, 54, 58] ∧ IPv6Addr2821 a) ∨
  (∃ tag d, s = tag ++ [58] ++ d ∧ LdhStr tag ∧ ¬ CiEq tag [73, 80, 118, 54] ∧
    d ≠ [] ∧ Quoted isDtext d)

/-- Domain = (sub-domain 1*("." sub-domain)) / address-literal -/
def MailDomain (s : List Nat) : Prop :=
  (∃ subs : List (List Nat), 2 ≤ subs.length ∧ (∀ x ∈ subs, SubDomain x) ∧ s = [46].intercalate subs) ∨
  (∃ lit, s = 91 :: lit ++ [93] ∧ AddressLiteral lit)

/-- Mailbox = Local-part "@" Domain -/
def Mailbox (s : List Nat) : Prop := ∃ lp d, s = lp ++ [64] ++ d ∧ LocalPart lp ∧ MailDomain d

/-! ### RFC 3986 URI (the uniformResourceIdentifier syntax, RFC 5280 4.2.1.6) -/

def isUnreserved (c : Nat) : Prop := isAlpha c ∨ isDigit c ∨ c ∈ [45, 46, 95, 126]
def isSubDelim (c : Nat) : Prop := c ∈ [33, 36, 38, 39, 40, 41, 42, 43, 44, 59, 61]

/-- *( ok / pct-encoded ) -/
inductive PctRun (ok : Nat → Prop) : List Nat → Prop
  | nil : PctRun ok []
  | char {c : Nat} {r : List Nat} : ok c → PctRun ok r → PctRun ok (c :: r)
  | pct {h1 h2 : Nat} {r : List Nat} : isHexDig h1 → isHexDig h2 → PctRun ok r → PctRun ok (37 :: h1 :: h2 :: r)

def isPcharPlain (c : Nat) : Prop := isUnreserved c ∨ isSubDelim c ∨ c = 58 ∨ c = 64

def Segment (s : List Nat) : Prop := PctRun isPcharPlain s
def SegmentNz (s : List Nat) : Prop := s ≠ [] ∧ Segment s

def slashSegments (segs : List (List Nat)) : List Nat := segs.flatMap (fun g => 47 :: g)

def PathAbempty (s : List Nat) : Prop := ∃ segs, (∀ g ∈ segs, Segment g) ∧ s = slashSegments segs

def PathAbsolute (s : List Nat) : Prop :=
  s = [47] ∨ ∃ first segs, SegmentNz first ∧ (∀ g ∈ segs, Segment g) ∧ s = 47 :: first ++ slashSegments segs

def PathRootless (s : List Nat) : Prop :=
  ∃ first segs, SegmentNz first ∧ (∀ g ∈ segs, Segment g) ∧ s = first ++ slashSegments segs

def Scheme (s : List Nat) : Prop :=
  ∃ c r, s = c :: r ∧ isAlpha c ∧ ∀ x ∈ r, isAlpha x ∨ isDigit x ∨ x ∈ [43, 45, 46]

/-- dec-octet: 0..255 without leading zeros. -/
def DecOctet (s : List Nat) : Prop :=
  Snum s ∧ (s.length = 1 ∨ ∀ c, s.head? = some c → c ≠ 48)

def IPv4address (s : List Nat) : Prop :=
  ∃ a b c d, DecOctet a ∧ DecOctet b ∧ DecOctet c ∧ DecOctet d ∧ s = a ++ [46] ++ b ++ [46] ++ c ++ [46] ++ d

/-- The part of an IPv6address after "::" (or the whole address without
one): nothing, h16 groups, or h16 groups ending in an IPv4address, which
counts as two groups. `n` is the group count. -/
def V6Tail (s : List Nat) (n : Nat) : Prop :=
  (s = [] ∧ n = 0) ∨
  (∃ gs, gs ≠ [] ∧ HexGroups s gs ∧ n = gs.length) ∨
  (∃ v4, IPv4address v4 ∧ s = v4 ∧ n = 2) ∨
  (∃ a gs v4, gs ≠ [] ∧ HexGroups a gs ∧ IPv4address v4 ∧ s = a ++ [58] ++ v4 ∧ n = gs.length + 2)

/-- IPv6address of RFC 3986 3.2.2: its nine alternatives say exactly that
there are eight groups without "::", or at most seven with one "::", where
a trailing IPv4address counts as two groups and follows the "::" if any. -/
def IPv6address (s : List Nat) : Prop :=
  (s ≠ [] ∧ V6Tail s 8) ∨
  (∃ a ga b n, s = a ++ [58, 58] ++ b ∧ HexGroups a ga ∧ V6Tail b n ∧ ga.length + n ≤ 7)

/-- IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" ) -/
def IPvFuture (s : List Nat) : Prop :=
  ∃ v h r, s = [v] ++ h ++ [46] ++ r ∧ foldCase v = 118 ∧ h ≠ [] ∧ (∀ c ∈ h, isHexDig c) ∧
    r ≠ [] ∧ ∀ c ∈ r, isUnreserved c ∨ isSubDelim c ∨ c = 58

def IPLiteral (s : List Nat) : Prop := ∃ inner, s = 91 :: inner ++ [93] ∧ (IPv6address inner ∨ IPvFuture inner)

def RegName (s : List Nat) : Prop := PctRun (fun c => isUnreserved c ∨ isSubDelim c) s

def UriHost (s : List Nat) : Prop := IPLiteral s ∨ IPv4address s ∨ RegName s

/-- authority = [ userinfo "@" ] host [ ":" port ], with the host further
restricted by `hostOk`. -/
def Authority (hostOk : List Nat → Prop) (s : List Nat) : Prop :=
  ∃ ui h pt, s = ui ++ h ++ pt ∧
    (ui = [] ∨ ∃ u, ui = u ++ [64] ∧ PctRun (fun c => isUnreserved c ∨ isSubDelim c ∨ c = 58) u) ∧
    UriHost h ∧ hostOk h ∧
    (pt = [] ∨ ∃ p, pt = 58 :: p ∧ ∀ c ∈ p, isDigit c)

def HierPart (hostOk : List Nat → Prop) (s : List Nat) : Prop :=
  (∃ a p, s = [47, 47] ++ a ++ p ∧ Authority hostOk a ∧ PathAbempty p) ∨
  PathAbsolute s ∨ PathRootless s ∨ s = []

def QueryOrFragment (s : List Nat) : Prop := PctRun (fun c => isPcharPlain c ∨ c = 47 ∨ c = 63) s

/-- URI = scheme ":" hier-part [ "?" query ] [ "#" fragment ] (RFC 3986 3).
`ssp` is the scheme-specific part: hier-part with its query. -/
def UriWith (hostOk : List Nat → Prop) (s : List Nat) (ssp : List Nat) : Prop :=
  ∃ sch h q f, s = sch ++ [58] ++ h ++ q ++ f ∧ ssp = h ++ q ∧ Scheme sch ∧ HierPart hostOk h ∧
    (q = [] ∨ ∃ q', q = 63 :: q' ∧ QueryOrFragment q') ∧
    (f = [] ∨ ∃ f', f = 35 :: f' ∧ QueryOrFragment f')

def Uri3986 (s : List Nat) : Prop := ∃ ssp, UriWith (fun _ => True) s ssp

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

/-- RFC 4512 1.4: keychar = ALPHA / DIGIT / HYPHEN -/
def isKeychar (c : Nat) : Prop := isAlpha c ∨ isDigit c ∨ c = 45

/-- RFC 4512 1.4: keystring = leadkeychar *keychar; descr = keystring -/
def Keystring (s : List Nat) : Prop := ∃ c r, s = c :: r ∧ isAlpha c ∧ ∀ x ∈ r, isKeychar x

/-- RFC 4512 1.4: number = DIGIT / ( LDIGIT 1*DIGIT ) -/
def LdapNumber (s : List Nat) : Prop :=
  (∃ d, s = [d] ∧ isDigit d) ∨ (∃ d r, s = d :: r ∧ 49 ≤ d ∧ d ≤ 57 ∧ r ≠ [] ∧ ∀ x ∈ r, isDigit x)

/-- RFC 4512 1.4: numericoid = number 1*( DOT number ) -/
def NumericOid (s : List Nat) : Prop :=
  ∃ ns : List (List Nat), 2 ≤ ns.length ∧ (∀ n ∈ ns, LdapNumber n) ∧ s = [46].intercalate ns

/-- RFC 4512 1.4: oid = descr / numericoid -/
def LdapOid (s : List Nat) : Prop := Keystring s ∨ NumericOid s

/-- RFC 4512 2.5: attributedescription = attributetype options;
attributetype = oid; options = *( SEMI option ); option = 1*keychar -/
def AttributeDescription (s : List Nat) : Prop :=
  ∃ (t : List Nat) (opts : List (List Nat)), s = t ++ opts.flatMap (fun o => 59 :: o) ∧ LdapOid t ∧
    ∀ o ∈ opts, o ≠ [] ∧ ∀ c ∈ o, isKeychar c

/-- RFC 4511 4.5.1.8: attributeSelector = attributedescription / selectorspecial;
noattrs = "1.1"; alluserattrs = "*" -/
def AttributeSelector (s : List Nat) : Prop := AttributeDescription s ∨ s = [49, 46, 49] ∨ s = [42]

/-- RFC 4514 3: LUTF1 = %x01-1F / %x21 / %x24-2A / %x2D-3A / %x3D / %x3F-5B / %x5D-7F -/
def isLutf1 (c : Nat) : Prop :=
  (1 ≤ c ∧ c ≤ 0x1F) ∨ c = 0x21 ∨ (0x24 ≤ c ∧ c ≤ 0x2A) ∨ (0x2D ≤ c ∧ c ≤ 0x3A) ∨ c = 0x3D ∨
  (0x3F ≤ c ∧ c ≤ 0x5B) ∨ (0x5D ≤ c ∧ c ≤ 0x7F)

/-- RFC 4514 3: TUTF1 = %x01-1F / %x21 / %x23-2A / %x2D-3A / %x3D / %x3F-5B / %x5D-7F -/
def isTutf1 (c : Nat) : Prop :=
  (1 ≤ c ∧ c ≤ 0x1F) ∨ c = 0x21 ∨ (0x23 ≤ c ∧ c ≤ 0x2A) ∨ (0x2D ≤ c ∧ c ≤ 0x3A) ∨ c = 0x3D ∨
  (0x3F ≤ c ∧ c ≤ 0x5B) ∨ (0x5D ≤ c ∧ c ≤ 0x7F)

/-- RFC 4514 3: SUTF1 = %x01-21 / %x23-2A / %x2D-3A / %x3D / %x3F-5B / %x5D-7F -/
def isSutf1 (c : Nat) : Prop :=
  (1 ≤ c ∧ c ≤ 0x21) ∨ (0x23 ≤ c ∧ c ≤ 0x2A) ∨ (0x2D ≤ c ∧ c ≤ 0x3A) ∨ c = 0x3D ∨
  (0x3F ≤ c ∧ c ≤ 0x5B) ∨ (0x5D ≤ c ∧ c ≤ 0x7F)

/-- RFC 4514 3: pair = ESC ( ESC / special / hexpair );
special = escaped / SPACE / SHARP / EQUALS;
escaped = DQUOTE / PLUS / COMMA / SEMI / LANGLE / RANGLE -/
def DnPair (p : List Nat) : Prop :=
  (∃ c, p = [92, c] ∧ c ∈ [92, 34, 43, 44, 59, 60, 62, 32, 35, 61]) ∨
  (∃ h1 h2, p = [92, h1, h2] ∧ isHexDig h1 ∧ isHexDig h2)

/-- RFC 4514 3: string = [ ( leadchar / pair ) [ *( stringchar / pair )
( trailchar / pair ) ] ], with leadchar = LUTF1 / UTFMB, trailchar =
TUTF1 / UTFMB, stringchar = SUTF1 / UTFMB. The string is UTF-8 (RFC 4514
3), so once the whole string is well-formed UTF-8 every octet of a UTFMB
character (0x80 and above) may stand in any position. Each token is one
octet or one pair. -/
def DnString (s : List Nat) : Prop :=
  utf8Count s ≠ none ∧
  ∃ toks : List (List Nat), s = toks.flatten ∧ ∀ (i : Nat) (tok : List Nat), toks[i]? = some tok →
    DnPair tok ∨ ∃ c, tok = [c] ∧
      (128 ≤ c ∨
        ((i = 0 → isLutf1 c) ∧ (0 < i → i + 1 = toks.length → isTutf1 c) ∧
         (0 < i → i + 1 < toks.length → isSutf1 c)))

/-- RFC 4514 3: hexstring = SHARP 1*hexpair -/
def DnHexstring (s : List Nat) : Prop :=
  ∃ hs, s = 35 :: hs ∧ hs ≠ [] ∧ hs.length % 2 = 0 ∧ ∀ c ∈ hs, isHexDig c

/-- RFC 4514 3: attributeTypeAndValue = attributeType EQUALS attributeValue;
attributeType = descr / numericoid; attributeValue = string / hexstring -/
def DnAttributeTypeAndValue (s : List Nat) : Prop :=
  ∃ t v, s = t ++ [61] ++ v ∧ LdapOid t ∧ (DnString v ∨ DnHexstring v)

/-- RFC 4514 3: relativeDistinguishedName = attributeTypeAndValue
*( PLUS attributeTypeAndValue ) -/
def DnRdn (s : List Nat) : Prop :=
  ∃ atvs : List (List Nat), atvs ≠ [] ∧ (∀ a ∈ atvs, DnAttributeTypeAndValue a) ∧ s = [43].intercalate atvs

/-- RFC 4514 3: distinguishedName = [ relativeDistinguishedName
*( COMMA relativeDistinguishedName ) ] -/
def DistinguishedNameString (s : List Nat) : Prop :=
  s = [] ∨ ∃ rdns : List (List Nat), rdns ≠ [] ∧ (∀ r ∈ rdns, DnRdn r) ∧ s = [44].intercalate rdns

/-- RFC 4515 3: UTF1SUBSET = %x01-27 / %x2B-5B / %x5D-7F -/
def isUtf1Subset (c : Nat) : Prop := (1 ≤ c ∧ c ≤ 0x27) ∨ (0x2B ≤ c ∧ c ≤ 0x5B) ∨ (0x5D ≤ c ∧ c ≤ 0x7F)

/-- RFC 4515 3: valueencoding = 0*(normal / escaped); normal = UTF1SUBSET /
UTFMB; escaped = ESC HEX HEX. UTFMB octets are checked by the UTF-8 rule
on the whole filter (`LdapFilter`). -/
inductive ValueEncoding : List Nat → Prop
  | nil : ValueEncoding []
  | normal {c : Nat} {r : List Nat} : (isUtf1Subset c ∨ 128 ≤ c) → ValueEncoding r → ValueEncoding (c :: r)
  | escaped {h1 h2 : Nat} {r : List Nat} :
      isHexDig h1 → isHexDig h2 → ValueEncoding r → ValueEncoding (92 :: h1 :: h2 :: r)

/-- RFC 4515 3: any = ASTERISK *(assertionvalue ASTERISK) -/
def FilterAny (s : List Nat) : Prop :=
  ∃ vs : List (List Nat), s = 42 :: vs.flatMap (fun v => v ++ [42]) ∧ ∀ v ∈ vs, ValueEncoding v

/-- RFC 4515 3: dnattrs = COLON "dn" (case-insensitive literal) -/
def FilterDnAttrs (s : List Nat) : Prop := ∃ d, s = 58 :: d ∧ CiEq d [100, 110]

/-- RFC 4515 3: matchingrule = COLON oid -/
def FilterMatchingRule (s : List Nat) : Prop := ∃ o, s = 58 :: o ∧ LdapOid o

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

/-- RFC 4515 3: filter = LPAREN filtercomp RPAREN; filtercomp = and / or /
not / item; and = AMPERSAND filterlist; or = VERTBAR filterlist; not =
EXCLAMATION filter; filterlist = 1*filter -/
inductive FilterSyntax : List Nat → Prop
  | item {s : List Nat} : FilterItem s → FilterSyntax (40 :: s ++ [41])
  | and {fs : List (List Nat)} :
      fs ≠ [] → (∀ f ∈ fs, FilterSyntax f) → FilterSyntax (40 :: 38 :: fs.flatten ++ [41])
  | or {fs : List (List Nat)} :
      fs ≠ [] → (∀ f ∈ fs, FilterSyntax f) → FilterSyntax (40 :: 124 :: fs.flatten ++ [41])
  | not {f : List Nat} : FilterSyntax f → FilterSyntax (40 :: 33 :: f ++ [41])

/-- RFC 4515 3: the filter is a UTF-8 string with the grammar above. -/
def LdapFilter (s : List Nat) : Prop := utf8Count s ≠ none ∧ FilterSyntax s

/-- RFC 3986 2.2: reserved = gen-delims / sub-delims -/
def isReserved (c : Nat) : Prop := c ∈ [58, 47, 63, 35, 91, 93, 64] ∨ isSubDelim c

def hexVal (c : Nat) : Nat := if isDigit c then c - 48 else if isUpper c then c - 55 else c - 87

/-- RFC 4516 2.1: "A generated LDAP URL MUST consist only of the restricted
set of characters included in one of the following three productions
defined in [RFC3986]: <reserved> <unreserved> <pct-encoded>". `raw`
percent-decodes to the octets `dec`. -/
inductive PctDecode : List Nat → List Nat → Prop
  | nil : PctDecode [] []
  | char {c : Nat} {r d : List Nat} :
      (isUnreserved c ∨ isReserved c) → PctDecode r d → PctDecode (c :: r) (c :: d)
  | pct {h1 h2 : Nat} {r d : List Nat} :
      isHexDig h1 → isHexDig h2 → PctDecode r d → PctDecode (37 :: h1 :: h2 :: r) ((hexVal h1 * 16 + hexVal h2) :: d)

/-- One field of an LDAP URL: no literal '?' ("It is the single Reserved
character '?' and occurs inside a <dn>, <filter>, or other element of an
LDAP URL", RFC 4516 2.1) and its decoded octets satisfy `ok`. -/
def LdapField (raw : List Nat) (ok : List Nat → Prop) : Prop :=
  63 ∉ raw ∧ ∃ d, PctDecode raw d ∧ ok d

/-- RFC 4516 2: extension = [EXCLAMATION] extype [EQUALS exvalue];
extype = oid; exvalue = LDAPString (UTF-8, RFC 4511 4.1.2; RFC 4516 2.1
allows NUL octets here only). -/
def LdapExtension (d : List Nat) : Prop :=
  ∃ bang t v, d = bang ++ t ++ v ∧ (bang = [] ∨ bang = [33]) ∧ LdapOid t ∧
    (v = [] ∨ ∃ x, v = 61 :: x ∧ utf8Count x ≠ none)

/-- RFC 4516 2: extensions = extension *(COMMA extension). A comma inside
an exvalue is percent-encoded (2.1), so the literal commas separate. -/
def LdapExtensions (raw : List Nat) : Prop :=
  63 ∉ raw ∧ ∃ parts : List (List Nat), parts ≠ [] ∧ raw = [44].intercalate parts ∧
    ∀ part ∈ parts, 44 ∉ part ∧ ∃ d, PctDecode part d ∧ LdapExtension d

/-- RFC 4516 2: the fields after <attributes>:
[QUESTION [scope] [QUESTION [filter] [QUESTION extensions]]];
scope = "base" / "one" / "sub". -/
def LdapAfterAttributes (q : List Nat) : Prop :=
  q = [] ∨ ∃ scRaw q3, q = 63 :: scRaw ++ q3 ∧
    LdapField scRaw (fun d => d = [] ∨ CiEq d [98, 97, 115, 101] ∨ CiEq d [111, 110, 101] ∨ CiEq d [115, 117, 98]) ∧
    (q3 = [] ∨ ∃ fRaw q4, q3 = 63 :: fRaw ++ q4 ∧ LdapField fRaw (fun d => d = [] ∨ LdapFilter d) ∧
      (q4 = [] ∨ ∃ eRaw, q4 = 63 :: eRaw ∧ LdapExtensions eRaw))

/-- RFC 4516 2: attributes = attrdesc *(COMMA attrdesc); attrdesc =
selector *(COMMA selector): one or more selectors separated by commas.
`sels` is the decoded list, `none` when the field is empty. -/
def LdapAttributesField (raw : List Nat) (sels : Option (List (List Nat))) : Prop :=
  63 ∉ raw ∧
  ((raw = [] ∧ sels = none) ∨
   ∃ (d : List Nat) (xs : List (List Nat)), raw ≠ [] ∧ PctDecode raw d ∧ xs ≠ [] ∧ (∀ x ∈ xs, AttributeSelector x) ∧
     d = [44].intercalate xs ∧ sels = some xs)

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

/-- The URI uses the LDAP scheme (scheme names are case-insensitive,
RFC 3986 3.1). -/
def UsesLdapScheme (s : List Nat) : Prop := ∃ sch r, s = sch ++ 58 :: r ∧ CiEq sch [108, 100, 97, 112]

/-! ## Part 3. Certificate structure (RFC 5280 4.1, Appendix A.1) -/

/-- AlgorithmIdentifier (4.1.1.2): parameters are ANY DEFINED BY algorithm. -/
structure AlgorithmIdentifier where
  algorithm : Oid
  parameters : Option Der
  deriving Repr

def AlgorithmIdentifier.der (a : AlgorithmIdentifier) : Der :=
  seqDer ([oidDer a.algorithm] ++ optDer a.parameters id)

/-- AttributeTypeAndValue (4.1.2.4): the value is ANY DEFINED BY type. -/
structure ATV where
  type : Oid
  value : Der
  deriving Repr

def ATV.der (a : ATV) : Der := seqDer [oidDer a.type, a.value]

/-- RelativeDistinguishedName ::= SET SIZE (1..MAX) OF AttributeTypeAndValue -/
abbrev RDN := List ATV

/-- Name ::= CHOICE { rdnSequence RDNSequence } (4.1.2.4). -/
abbrev DName := List RDN

def rdnDer (r : RDN) : Der := setDer (r.map ATV.der)
def DName.der (n : DName) : Der := seqDer (n.map rdnDer)

def RDN.Syntax (r : RDN) : Prop :=
  r ≠ [] ∧ (∀ a ∈ r, OidValid a.type) ∧ SetOfOrdered (r.map ATV.der)

def DName.Syntax (n : DName) : Prop := ∀ r ∈ n, RDN.Syntax r

/-- Time ::= CHOICE { utcTime UTCTime, generalTime GeneralizedTime } -/
inductive Time where
  | utc (d : DateTime)
  | gen (d : DateTime)
  deriving Repr

def Time.der : Time → Der
  | .utc d => .prim (tU 23) (utcContent d)
  | .gen d => .prim (tU 24) (genContent d)

def Time.Syntax : Time → Prop
  | .utc d => UtcOk d
  | .gen d => GenOk d

def Time.dateTime : Time → DateTime
  | .utc d => d
  | .gen d => d

structure Validity where
  notBefore : Time
  notAfter : Time
  deriving Repr

def Validity.der (v : Validity) : Der := seqDer [v.notBefore.der, v.notAfter.der]

structure SubjectPublicKeyInfo where
  algorithm : AlgorithmIdentifier
  subjectPublicKey : List Bool
  deriving Repr

def SubjectPublicKeyInfo.der (s : SubjectPublicKeyInfo) : Der :=
  seqDer [s.algorithm.der, bitsDer s.subjectPublicKey]

/-- Extension (4.1, 4.2): critical is BOOLEAN DEFAULT FALSE, so DER omits it
when false (X.690 11.5). extnValue holds the DER encoding of the
extension's own type. -/
structure Extension where
  extnID : Oid
  critical : Bool
  extnValue : Bytes
  deriving Repr

def Extension.der (e : Extension) : Der :=
  seqDer ([oidDer e.extnID] ++ (if e.critical then [boolDer true] else []) ++ [octetsDer e.extnValue])

/-- TBSCertificate (4.1, 4.1.2). `version` is the INTEGER value (v1 = 0,
v2 = 1, v3 = 2); [0] EXPLICIT Version DEFAULT v1, so DER omits it when 0. -/
structure TBSCertificate where
  version : Int
  serialNumber : Int
  signature : AlgorithmIdentifier
  issuer : DName
  validity : Validity
  subject : DName
  subjectPublicKeyInfo : SubjectPublicKeyInfo
  issuerUniqueID : Option (List Bool)
  subjectUniqueID : Option (List Bool)
  extensions : Option (List Extension)
  deriving Repr

def TBSCertificate.der (t : TBSCertificate) : Der :=
  seqDer (
    (if t.version = 0 then [] else [.cons (tC 0) [intDer t.version]]) ++
    [intDer t.serialNumber, t.signature.der, t.issuer.der, t.validity.der, t.subject.der,
      t.subjectPublicKeyInfo.der] ++
    optDer t.issuerUniqueID (fun b => .prim (tC 1) (bitContent b)) ++
    optDer t.subjectUniqueID (fun b => .prim (tC 2) (bitContent b)) ++
    optDer t.extensions (fun es => .cons (tC 3) [seqDer (es.map Extension.der)]))

/-- Certificate ::= SEQUENCE { tbsCertificate, signatureAlgorithm, signatureValue } -/
structure Certificate where
  tbsCertificate : TBSCertificate
  signatureAlgorithm : AlgorithmIdentifier
  signatureValue : List Bool
  deriving Repr

def Certificate.der (c : Certificate) : Der :=
  seqDer [c.tbsCertificate.der, c.signatureAlgorithm.der, bitsDer c.signatureValue]

/-- The value constraints of the ASN.1 types that the encoding itself does
not carry: valid OIDs, SIZE (1..MAX) on Extensions, the SET OF order of each
RDN, the time ranges, and DER well-formedness of every TLV (which covers the
open-type contents and string repertoires). -/
def Certificate.Syntax (c : Certificate) : Prop :=
  let t := c.tbsCertificate
  OidValid t.signature.algorithm ∧ OidValid c.signatureAlgorithm.algorithm ∧
  OidValid t.subjectPublicKeyInfo.algorithm.algorithm ∧
  t.issuer.Syntax ∧ t.subject.Syntax ∧
  t.validity.notBefore.Syntax ∧ t.validity.notAfter.Syntax ∧
  (∀ es, t.extensions = some es → es ≠ [] ∧ ∀ e ∈ es, OidValid e.extnID) ∧
  c.der.WF

/-! ## Part 4. Extensions (RFC 5280 4.2, Appendix A.2, implicit tagging) -/

def idCe (n : Nat) : Oid := [2, 5, 29, n]
def idPkix (rest : List Nat) : Oid := [1, 3, 6, 1, 5, 5, 7] ++ rest

def oidAuthorityKeyIdentifier : Oid := idCe 35
def oidSubjectKeyIdentifier : Oid := idCe 14
def oidKeyUsage : Oid := idCe 15
def oidCertificatePolicies : Oid := idCe 32
def oidPolicyMappings : Oid := idCe 33
def oidSubjectAltName : Oid := idCe 17
def oidIssuerAltName : Oid := idCe 18
def oidSubjectDirectoryAttributes : Oid := idCe 9
def oidBasicConstraints : Oid := idCe 19
def oidNameConstraints : Oid := idCe 30
def oidPolicyConstraints : Oid := idCe 36
def oidExtKeyUsage : Oid := idCe 37
def oidCrlDistributionPoints : Oid := idCe 31
def oidInhibitAnyPolicy : Oid := idCe 54
def oidFreshestCrl : Oid := idCe 46
def oidAuthorityInfoAccess : Oid := idPkix [1, 1]
def oidSubjectInfoAccess : Oid := idPkix [1, 11]

/-- anyPolicy (4.2.1.4) -/
def oidAnyPolicy : Oid := [2, 5, 29, 32, 0]
/-- id-qt-cps, id-qt-unotice (4.2.1.4) -/
def oidQtCps : Oid := idPkix [2, 1]
def oidQtUnotice : Oid := idPkix [2, 2]
/-- anyExtendedKeyUsage and id-kp purposes (4.2.1.12) -/
def oidAnyExtendedKeyUsage : Oid := [2, 5, 29, 37, 0]
def oidKpServerAuth : Oid := idPkix [3, 1]
def oidKpClientAuth : Oid := idPkix [3, 2]
def oidKpCodeSigning : Oid := idPkix [3, 3]
def oidKpEmailProtection : Oid := idPkix [3, 4]
def oidKpTimeStamping : Oid := idPkix [3, 8]
def oidKpOcspSigning : Oid := idPkix [3, 9]
/-- Access methods (4.2.2.1, 4.2.2.2) -/
def oidAdOcsp : Oid := idPkix [48, 1]
def oidAdCaIssuers : Oid := idPkix [48, 2]
def oidAdTimeStamping : Oid := idPkix [48, 3]
def oidAdCaRepository : Oid := idPkix [48, 5]

def knownExtensionOids : List Oid :=
  [oidAuthorityKeyIdentifier, oidSubjectKeyIdentifier, oidKeyUsage, oidCertificatePolicies,
   oidPolicyMappings, oidSubjectAltName, oidIssuerAltName, oidSubjectDirectoryAttributes,
   oidBasicConstraints, oidNameConstraints, oidPolicyConstraints, oidExtKeyUsage,
   oidCrlDistributionPoints, oidInhibitAnyPolicy, oidFreshestCrl, oidAuthorityInfoAccess,
   oidSubjectInfoAccess]

/-- "applications conforming to this profile MUST recognize the following
extensions" (4.2). -/
def mustRecognizeOids : List Oid :=
  [oidKeyUsage, oidCertificatePolicies, oidSubjectAltName, oidBasicConstraints,
   oidNameConstraints, oidPolicyConstraints, oidExtKeyUsage, oidInhibitAnyPolicy]

/-- The name forms of GeneralName (4.2.1.6). -/
inductive NameForm where
  | otherName
  | rfc822Name
  | dNSName
  | x400Address
  | directoryName
  | ediPartyName
  | uniformResourceIdentifier
  | iPAddress
  | registeredID
  deriving DecidableEq, Repr

/-- The policy qualifiers section 4.2.1.4 defines. -/
inductive QualifierKind where
  | cps
  | userNotice
  deriving DecidableEq, Repr

/-- The places in an extension where a GeneralName appears. -/
inductive NameSite where
  /-- subjectAltName and issuerAltName (4.2.1.6, 4.2.1.7). -/
  | altName
  /-- The base of a name constraint subtree (4.2.1.10). -/
  | constraint
  /-- A fullName of a DistributionPointName in cRLDistributionPoints or
  freshestCRL (4.2.1.13, 4.2.1.15). -/
  | distributionPoint
  /-- The cRLIssuer of a DistributionPoint in cRLDistributionPoints or
  freshestCRL (4.2.1.13, 4.2.1.15). -/
  | crlIssuer
  /-- authorityCertIssuer of authorityKeyIdentifier (4.2.1.1). -/
  | authorityCertIssuer
  /-- accessLocation of authorityInfoAccess or subjectInfoAccess (4.2.2.1,
  4.2.2.2). -/
  | accessLocation
  deriving DecidableEq, Repr

/-- What an implementation recognizes and can process: at least the
required extensions, and only ones this spec defines. Which of the others
it recognizes is the implementation's choice (authority and subject key
identifier and policy mappings SHOULD be recognized). Section 4.2 makes a
critical extension whose information the implementation "cannot process"
a mandatory rejection, so the record also says which name forms (at each
place a general name appears), constraints, qualifiers, access methods and
directory attribute types it processes. -/
structure Recognition where
  oids : List Oid
  required : ∀ o ∈ mustRecognizeOids, o ∈ oids
  defined : ∀ o ∈ oids, o ∈ knownExtensionOids
  /-- The implementation supports the inhibitPolicyMapping field, which
  conforming applications SHOULD (4.2.1.11). -/
  supportsInhibitPolicyMapping : Bool
  /-- "Applications that support the inhibitPolicyMapping field MUST also
  implement support for the policyMappings extension" (4.2.1.11). -/
  inhibitNeedsMappings : supportsInhibitPolicyMapping = true → oidPolicyMappings ∈ oids
  /-- The name forms it can process at each place a general name appears
  ("Other options exist, including completely local definitions", 4.2.1.6);
  for otherName, see `processesOtherName`. At `.constraint` these are the
  name forms whose name constraints it processes (4.2.1.10). -/
  processesNameForm : NameSite → NameForm → Bool
  /-- The otherName type-ids it can process at each place. -/
  processesOtherName : NameSite → Oid → Bool
  /-- "Applications conforming to this profile MUST be able to process name
  constraints that are imposed on the directoryName name form" (4.2.1.10).
  The rfc822Name, URI, dNSName and iPAddress forms are SHOULD. -/
  directoryNameConstraints : processesNameForm .constraint .directoryName = true
  /-- It processes nameRelativeToCRLIssuer in a DistributionPointName
  (4.2.1.13, 4.2.1.15). -/
  processesRelativeCrlName : Bool
  /-- The access methods it processes in authorityInfoAccess and
  subjectInfoAccess ("Additional access descriptors may be defined in other
  PKIX specifications", 4.2.2.1). -/
  processesAccessMethod : Oid → Bool
  /-- The attribute types it processes in subjectDirectoryAttributes
  (4.2.1.8). -/
  processesDirectoryAttribute : Oid → Bool
  /-- It processes subtree minimum and maximum values other than 0 and
  absent ("the application MUST either process these fields or reject the
  certificate", 4.2.1.10). -/
  processesSubtreeBounds : Bool
  /-- The policy qualifiers it interprets ("the path validation software
  MUST be able to interpret this extension (including the optional
  qualifier), or MUST reject the certificate", 4.2.1.4). -/
  interpretsQualifier : QualifierKind → Bool
  /-- 4.2.1.4 and Appendix A.2 allow additional locally defined policy
  qualifiers. Recognition of those qualifiers is also an implementation
  capability, not an unconditional reason to reject a critical policy. -/
  interpretsOtherQualifier : Oid → Bool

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
  interpretsQualifier := fun _ => true
  interpretsOtherQualifier := fun _ => true

/-! ### GeneralName (4.2.1.6) -/

/-- DirectoryString (4.1.2.4): one of five string types, SIZE (1..MAX). -/
def StrKind.isDirectoryString : StrKind → Prop
  | .teletex | .printable | .universal | .utf8 | .bmp => True
  | _ => False

/-- DisplayText (4.2.1.4): IA5String, VisibleString, BMPString or UTF8String. -/
def StrKind.isDisplayText : StrKind → Prop
  | .ia5 | .visible | .bmp | .utf8 => True
  | _ => False

def DirectoryStringSyntax (s : Str) : Prop := s.kind.isDirectoryString ∧ s.SizeIn 1 none

inductive GeneralName where
  /-- [0] OtherName: SEQUENCE { type-id OID, value [0] EXPLICIT ANY } -/
  | otherName (typeId : Oid) (value : Der)
  /-- [1] IA5String -/
  | rfc822Name (s : Bytes)
  /-- [2] IA5String -/
  | dNSName (s : Bytes)
  /-- [3] ORAddress (implicit): the components of its SEQUENCE, checked by
  `ORAddressSyntax` -/
  | x400Address (components : List Der)
  /-- [4] Name; explicit, since Name is a CHOICE -/
  | directoryName (n : DName)
  /-- [5] EDIPartyName: SEQUENCE { nameAssigner [0] DirectoryString OPTIONAL,
  partyName [1] DirectoryString }; the inner tags are explicit (CHOICE) -/
  | ediPartyName (nameAssigner : Option Str) (partyName : Str)
  /-- [6] IA5String -/
  | uniformResourceIdentifier (s : Bytes)
  /-- [7] OCTET STRING -/
  | iPAddress (b : Bytes)
  /-- [8] OBJECT IDENTIFIER -/
  | registeredID (o : Oid)
  deriving Repr

def GeneralName.der : GeneralName → Der
  | .otherName o v => .cons (tC 0) [oidDer o, .cons (tC 0) [v]]
  | .rfc822Name s => .prim (tC 1) s
  | .dNSName s => .prim (tC 2) s
  | .x400Address cs => .cons (tC 3) cs
  | .directoryName n => .cons (tC 4) [n.der]
  | .ediPartyName a p => .cons (tC 5) (optDer a (fun s => .cons (tC 0) [s.der]) ++ [.cons (tC 1) [p.der]])
  | .uniformResourceIdentifier s => .prim (tC 6) s
  | .iPAddress b => .prim (tC 7) b
  | .registeredID o => .prim (tC 8) (oidContent o)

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

/-- One component of a SEQUENCE (or of a SET listed in DER tag order). -/
inductive Comp where
  | req (P : Der → Prop)
  | opt (P : Der → Prop)

/-- The values `cs` are the components described, in order, each optional
one present or absent. -/
def SeqComps : List Comp → List Der → Prop
  | [], cs => cs = []
  | .req P :: ps, cs => ∃ d r, cs = d :: r ∧ P d ∧ SeqComps ps r
  | .opt P :: ps, cs => SeqComps ps cs ∨ ∃ d r, cs = d :: r ∧ P d ∧ SeqComps ps r

/-- A string of kind `k` under tag `t` with SIZE (lo..hi) in characters. -/
def StrAt (t : Tag) (k : StrKind) (lo hi : Nat) (d : Der) : Prop :=
  ∃ c, d = .prim t c ∧ Str.SizeIn ⟨k, c⟩ lo (some hi)

/-- A string of kind `k` under its universal tag with SIZE (lo..hi). -/
def UStr (k : StrKind) (lo hi : Nat) (d : Der) : Prop := StrAt (tU k.tagNum) k lo hi d

/-- SEQUENCE SIZE (lo..hi) OF, or SET SIZE (lo..hi) OF, element rule. -/
def SizeOf (lo hi : Nat) (P : Der → Prop) (cs : List Der) : Prop :=
  lo ≤ cs.length ∧ cs.length ≤ hi ∧ ∀ d ∈ cs, P d

/-- An INTEGER under tag `t` with a value in lo..hi. -/
def IntIn (t : Tag) (lo hi : Int) (d : Der) : Prop :=
  ∃ v, d = .prim t (intContent v) ∧ lo ≤ v ∧ v ≤ hi

/-- A choice between NumericString and PrintableString of the given sizes. -/
def NumOrPrint (nlo nhi plo phi : Nat) (d : Der) : Prop :=
  UStr .numeric nlo nhi d ∨ UStr .printable plo phi d

/-- CountryName ::= [APPLICATION 1] CHOICE { x121-dcc-code NumericString
(SIZE (ub-country-name-numeric-length = 3)), iso-3166-alpha2-code
PrintableString (SIZE (ub-country-name-alpha-length = 2)) }. Also the
type of PhysicalDeliveryCountryName, untagged. -/
def CountryChoice (d : Der) : Prop := NumOrPrint 3 3 2 2 d

/-- PersonalName and TeletexPersonalName: SET { surname [0] IMPLICIT
(SIZE (1..40)), given-name [1] IMPLICIT (SIZE (1..16)) OPTIONAL, initials
[2] IMPLICIT (SIZE (1..5)) OPTIONAL, generation-qualifier [3] IMPLICIT
(SIZE (1..3)) OPTIONAL }, strings of kind `k`. -/
def PersonalNameComps (k : StrKind) (cs : List Der) : Prop :=
  SeqComps [.req (StrAt (tC 0) k 1 40), .opt (StrAt (tC 1) k 1 16), .opt (StrAt (tC 2) k 1 5),
    .opt (StrAt (tC 3) k 1 3)] cs

/-- BuiltInStandardAttributes ::= SEQUENCE { country-name, administration-
domain-name, network-address [0] IMPLICIT, terminal-identifier [1]
IMPLICIT, private-domain-name [2], organization-name [3] IMPLICIT,
numeric-user-identifier [4] IMPLICIT, personal-name [5] IMPLICIT,
organizational-unit-names [6] IMPLICIT }, every component OPTIONAL. -/
def BuiltInStandardAttributesOk (d : Der) : Prop :=
  ∃ cs, d = seqDer cs ∧ SeqComps [
    -- CountryName ::= [APPLICATION 1] CHOICE
    .opt (fun x => ∃ v, x = .cons ⟨.application, 1⟩ [v] ∧ CountryChoice v),
    -- AdministrationDomainName ::= [APPLICATION 2] CHOICE { numeric
    -- NumericString (SIZE (0..16)), printable PrintableString (SIZE (0..16)) }
    .opt (fun x => ∃ v, x = .cons ⟨.application, 2⟩ [v] ∧ NumOrPrint 0 16 0 16 v),
    -- NetworkAddress ::= X121Address ::= NumericString (SIZE (1..16))
    .opt (StrAt (tC 0) .numeric 1 16),
    -- TerminalIdentifier ::= PrintableString (SIZE (1..24))
    .opt (StrAt (tC 1) .printable 1 24),
    -- PrivateDomainName ::= CHOICE { NumericString (SIZE (1..16)),
    -- PrintableString (SIZE (1..16)) }
    .opt (fun x => ∃ v, x = .cons (tC 2) [v] ∧ NumOrPrint 1 16 1 16 v),
    -- OrganizationName ::= PrintableString (SIZE (1..64))
    .opt (StrAt (tC 3) .printable 1 64),
    -- NumericUserIdentifier ::= NumericString (SIZE (1..32))
    .opt (StrAt (tC 4) .numeric 1 32),
    -- PersonalName
    .opt (fun x => ∃ ps, x = .cons (tC 5) ps ∧ PersonalNameComps .printable ps),
    -- OrganizationalUnitNames ::= SEQUENCE SIZE (1..4) OF PrintableString (SIZE (1..32))
    .opt (fun x => ∃ us, x = .cons (tC 6) us ∧ SizeOf 1 4 (UStr .printable 1 32) us)] cs

/-- A domain-defined attribute: SEQUENCE { type (SIZE (1..8)), value
(SIZE (1..128)) }, strings of kind `k`. -/
def DomainDefinedAttributeOk (k : StrKind) (d : Der) : Prop :=
  ∃ t v, d = seqDer [t, v] ∧ UStr k 1 8 t ∧ UStr k 1 128 v

/-- BuiltInDomainDefinedAttributes ::= SEQUENCE SIZE (1..4) OF
BuiltInDomainDefinedAttribute (PrintableString); also
TeletexDomainDefinedAttributes with TeletexString. -/
def DomainDefinedAttributesOk (k : StrKind) (d : Der) : Prop :=
  ∃ xs, d = seqDer xs ∧ SizeOf 1 4 (DomainDefinedAttributeOk k) xs

/-- PDSParameter ::= SET { printable-string PrintableString
(SIZE (1..30)) OPTIONAL, teletex-string TeletexString (SIZE (1..30)) OPTIONAL } -/
def PDSParameterOk (d : Der) : Prop :=
  ∃ cs, d = setDer cs ∧ SeqComps [.opt (UStr .printable 1 30), .opt (UStr .teletex 1 30)] cs

/-- UnformattedPostalAddress ::= SET { printable-address SEQUENCE SIZE
(1..6) OF PrintableString (SIZE (1..30)) OPTIONAL, teletex-string
TeletexString (SIZE (1..180)) OPTIONAL } -/
def UnformattedPostalAddressOk (d : Der) : Prop :=
  ∃ cs, d = setDer cs ∧
    SeqComps [.opt (fun x => ∃ ls, x = seqDer ls ∧ SizeOf 1 6 (UStr .printable 1 30) ls),
      .opt (UStr .teletex 1 180)] cs

/-- PresentationAddress ::= SEQUENCE { pSelector [0] EXPLICIT OCTET STRING
OPTIONAL, sSelector [1] EXPLICIT OCTET STRING OPTIONAL, tSelector [2]
EXPLICIT OCTET STRING OPTIONAL, nAddresses [3] EXPLICIT SET SIZE (1..MAX)
OF OCTET STRING }; the SET OF in DER order (X.690 11.6). -/
def PresentationAddressComps (cs : List Der) : Prop :=
  let octets : Der → Prop := fun x => ∃ b, x = octetsDer b
  SeqComps [.opt (fun x => ∃ o, x = .cons (tC 0) [o] ∧ octets o),
    .opt (fun x => ∃ o, x = .cons (tC 1) [o] ∧ octets o),
    .opt (fun x => ∃ o, x = .cons (tC 2) [o] ∧ octets o),
    .req (fun x => ∃ ns, x = .cons (tC 3) [setDer ns] ∧ ns ≠ [] ∧ (∀ n ∈ ns, octets n) ∧ SetOfOrdered ns)] cs

/-- ExtendedNetworkAddress ::= CHOICE { e163-4-address SEQUENCE { number
[0] IMPLICIT NumericString (SIZE (1..15)), sub-address [1] IMPLICIT
NumericString (SIZE (1..40)) OPTIONAL }, psap-address [0] IMPLICIT
PresentationAddress } -/
def ExtendedNetworkAddressOk (d : Der) : Prop :=
  (∃ cs, d = seqDer cs ∧ SeqComps [.req (StrAt (tC 0) .numeric 1 15), .opt (StrAt (tC 1) .numeric 1 40)] cs) ∨
  (∃ cs, d = .cons (tC 0) cs ∧ PresentationAddressComps cs)

/-- The value of an extension attribute, by its extension-attribute-type
(Appendix A.1, "Extension types and attribute values"). Types A.1 does not
define are ANY. -/
def ExtensionAttributeValueOk (n : Int) (v : Der) : Prop :=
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
  else if n = 23 then IntIn (tU 2) 0 256 v
  else True

/-- ExtensionAttribute ::= SEQUENCE { extension-attribute-type [0] IMPLICIT
INTEGER (0..ub-extension-attributes = 256), extension-attribute-value [1]
ANY DEFINED BY extension-attribute-type } -/
def ExtensionAttributeOk (d : Der) : Prop :=
  ∃ n v, d = seqDer [.prim (tC 0) (intContent n), .cons (tC 1) [v]] ∧ 0 ≤ n ∧ n ≤ 256 ∧
    ExtensionAttributeValueOk n v

/-- ExtensionAttributes ::= SET SIZE (1..256) OF ExtensionAttribute, in DER
SET OF order (X.690 11.6). -/
def ExtensionAttributesOk (d : Der) : Prop :=
  ∃ xs, d = setDer xs ∧ SizeOf 1 256 ExtensionAttributeOk xs ∧ SetOfOrdered xs

/-- ORAddress ::= SEQUENCE { built-in-standard-attributes,
built-in-domain-defined-attributes OPTIONAL, extension-attributes OPTIONAL } -/
def ORAddressSyntax (cs : List Der) : Prop :=
  SeqComps [.req BuiltInStandardAttributesOk, .opt (DomainDefinedAttributesOk .printable),
    .opt ExtensionAttributesOk] cs

def isIA5 (s : Bytes) : Prop := ∀ c ∈ s.codes, c < 128

def GeneralName.Syntax : GeneralName → Prop
  | .otherName o _ => OidValid o
  | .rfc822Name s => isIA5 s
  | .dNSName s => isIA5 s
  | .x400Address cs => ORAddressSyntax cs
  | .directoryName n => n.Syntax
  | .ediPartyName a p => (∀ s, a = some s → DirectoryStringSyntax s) ∧ DirectoryStringSyntax p
  | .uniformResourceIdentifier s => isIA5 s
  | .iPAddress _ => True
  | .registeredID o => OidValid o

/-- GeneralNames ::= SEQUENCE SIZE (1..MAX) OF GeneralName -/
def GeneralNamesSyntax (gs : List GeneralName) : Prop := gs ≠ [] ∧ ∀ g ∈ gs, g.Syntax

def generalNamesChildren (gs : List GeneralName) : List Der := gs.map GeneralName.der

/-! ### Extension value types -/

/-- PolicyQualifierInfo (4.2.1.4). `other` is a qualifier whose id is not
id-qt-cps or id-qt-unotice (Appendix A.2 allows augmenting the list). -/
structure NoticeReference where
  organization : Str
  noticeNumbers : List Int
  deriving Repr

inductive PolicyQualifier where
  | cps (uri : Bytes)
  | userNotice (noticeRef : Option NoticeReference) (explicitText : Option Str)
  | other (id : Oid) (qualifier : Der)
  deriving Repr

structure PolicyInformation where
  policyIdentifier : Oid
  policyQualifiers : Option (List PolicyQualifier)
  deriving Repr

structure GeneralSubtree where
  base : GeneralName
  minimum : Nat
  maximum : Option Nat
  deriving Repr

inductive DistributionPointName where
  | fullName (names : List GeneralName)
  | nameRelativeToCRLIssuer (rdn : RDN)
  deriving Repr

structure DistributionPoint where
  distributionPoint : Option DistributionPointName
  reasons : Option (List Bool)
  cRLIssuer : Option (List GeneralName)
  deriving Repr

structure AccessDescription where
  accessMethod : Oid
  accessLocation : GeneralName
  deriving Repr

/-- Attribute (Appendix A.1): SET OF AttributeValue, at least one value. -/
structure Attribute where
  type : Oid
  values : List Der
  deriving Repr

/-- The decoded value of each extension of sections 4.2.1 and 4.2.2. -/
inductive ExtValue where
  | authorityKeyIdentifier (keyIdentifier : Option Bytes) (authorityCertIssuer : Option (List GeneralName))
      (authorityCertSerialNumber : Option Int)
  | subjectKeyIdentifier (keyIdentifier : Bytes)
  /-- Bit i asserted iff `bits[i]` is true; bits 0..8 are digitalSignature,
  nonRepudiation, keyEncipherment, dataEncipherment, keyAgreement,
  keyCertSign, cRLSign, encipherOnly, decipherOnly. -/
  | keyUsage (bits : List Bool)
  | certificatePolicies (policies : List PolicyInformation)
  | policyMappings (pairs : List (Oid × Oid))
  | subjectAltName (names : List GeneralName)
  | issuerAltName (names : List GeneralName)
  | subjectDirectoryAttributes (attrs : List Attribute)
  | basicConstraints (cA : Bool) (pathLenConstraint : Option Nat)
  | nameConstraints (permitted : Option (List GeneralSubtree)) (excluded : Option (List GeneralSubtree))
  | policyConstraints (requireExplicitPolicy : Option Nat) (inhibitPolicyMapping : Option Nat)
  | extKeyUsage (purposes : List Oid)
  | cRLDistributionPoints (points : List DistributionPoint)
  | inhibitAnyPolicy (skipCerts : Nat)
  | freshestCRL (points : List DistributionPoint)
  | authorityInfoAccess (descriptions : List AccessDescription)
  | subjectInfoAccess (descriptions : List AccessDescription)
  deriving Repr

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

def NoticeReference.der (n : NoticeReference) : Der :=
  seqDer [n.organization.der, seqDer (n.noticeNumbers.map intDer)]

def PolicyQualifier.der : PolicyQualifier → Der
  | .cps u => seqDer [oidDer oidQtCps, Str.der ⟨.ia5, u⟩]
  | .userNotice r t => seqDer [oidDer oidQtUnotice, seqDer (optDer r NoticeReference.der ++ optDer t Str.der)]
  | .other o q => seqDer [oidDer o, q]

def PolicyInformation.der (p : PolicyInformation) : Der :=
  seqDer ([oidDer p.policyIdentifier] ++ optDer p.policyQualifiers (fun qs => seqDer (qs.map PolicyQualifier.der)))

/-- GeneralSubtree: minimum [0] BaseDistance DEFAULT 0, maximum [1] OPTIONAL. -/
def GeneralSubtree.der (s : GeneralSubtree) : Der :=
  seqDer ([s.base.der] ++ (if s.minimum = 0 then [] else [.prim (tC 0) (intContent s.minimum)]) ++
    optDer s.maximum (fun m => .prim (tC 1) (intContent m)))

def DistributionPointName.der : DistributionPointName → Der
  | .fullName gs => .cons (tC 0) (generalNamesChildren gs)
  | .nameRelativeToCRLIssuer r => .cons (tC 1) (r.map ATV.der)

/-- distributionPoint [0] is explicit (DistributionPointName is a CHOICE). -/
def DistributionPoint.der (d : DistributionPoint) : Der :=
  seqDer (optDer d.distributionPoint (fun n => .cons (tC 0) [n.der]) ++
    optDer d.reasons (fun r => .prim (tC 1) (bitContent r)) ++
    optDer d.cRLIssuer (fun g => .cons (tC 2) (generalNamesChildren g)))

def AccessDescription.der (a : AccessDescription) : Der := seqDer [oidDer a.accessMethod, a.accessLocation.der]

def ExtValue.der : ExtValue → Der
  | .authorityKeyIdentifier k i s =>
    seqDer (optDer k (fun k => .prim (tC 0) k) ++ optDer i (fun g => .cons (tC 1) (generalNamesChildren g)) ++
      optDer s (fun s => .prim (tC 2) (intContent s)))
  | .subjectKeyIdentifier k => octetsDer k
  | .keyUsage bs => bitsDer bs
  | .certificatePolicies ps => seqDer (ps.map PolicyInformation.der)
  | .policyMappings ms => seqDer (ms.map (fun m => seqDer [oidDer m.1, oidDer m.2]))
  | .subjectAltName gs => seqDer (generalNamesChildren gs)
  | .issuerAltName gs => seqDer (generalNamesChildren gs)
  | .subjectDirectoryAttributes as => seqDer (as.map (fun a => seqDer [oidDer a.type, setDer a.values]))
  | .basicConstraints ca pl => seqDer ((if ca then [boolDer true] else []) ++ optDer pl (fun n => intDer n))
  | .nameConstraints p e =>
    seqDer (optDer p (fun ts => .cons (tC 0) (ts.map GeneralSubtree.der)) ++
      optDer e (fun ts => .cons (tC 1) (ts.map GeneralSubtree.der)))
  | .policyConstraints r i =>
    seqDer (optDer r (fun n => .prim (tC 0) (intContent n)) ++ optDer i (fun n => .prim (tC 1) (intContent n)))
  | .extKeyUsage ps => seqDer (ps.map oidDer)
  | .cRLDistributionPoints ds => seqDer (ds.map DistributionPoint.der)
  | .inhibitAnyPolicy n => intDer n
  | .freshestCRL ds => seqDer (ds.map DistributionPoint.der)
  | .authorityInfoAccess as => seqDer (as.map AccessDescription.der)
  | .subjectInfoAccess as => seqDer (as.map AccessDescription.der)

def PolicyQualifier.Syntax : PolicyQualifier → Prop
  | .cps _ => True
  | .userNotice r t =>
    (∀ n, r = some n → n.organization.kind.isDisplayText ∧ n.organization.SizeIn 1 (some 200)) ∧
    (∀ s, t = some s → s.kind.isDisplayText ∧ s.SizeIn 1 none)
  | .other o _ => OidValid o ∧ o ≠ oidQtCps ∧ o ≠ oidQtUnotice

def DistributionPoint.Syntax (d : DistributionPoint) : Prop :=
  (∀ n, d.distributionPoint = some n →
    match n with
    | .fullName gs => GeneralNamesSyntax gs
    | .nameRelativeToCRLIssuer r => RDN.Syntax r) ∧
  (∀ r, d.reasons = some r → NoTrailingZero r) ∧
  (∀ gs, d.cRLIssuer = some gs → GeneralNamesSyntax gs)

def AccessDescription.Syntax (a : AccessDescription) : Prop := OidValid a.accessMethod ∧ a.accessLocation.Syntax

def GeneralSubtreesSyntax (ts : List GeneralSubtree) : Prop := ts ≠ [] ∧ ∀ t ∈ ts, t.base.Syntax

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
  | .keyUsage bs => NoTrailingZero bs
  | .certificatePolicies ps =>
    ps ≠ [] ∧ ∀ p ∈ ps, OidValid p.policyIdentifier ∧
      ∀ qs, p.policyQualifiers = some qs → qs ≠ [] ∧ ∀ q ∈ qs, q.Syntax
  | .policyMappings ms => ms ≠ [] ∧ ∀ m ∈ ms, OidValid m.1 ∧ OidValid m.2
  | .subjectAltName gs => GeneralNamesSyntax gs
  | .issuerAltName gs => GeneralNamesSyntax gs
  | .subjectDirectoryAttributes as =>
    as ≠ [] ∧ ∀ a ∈ as, OidValid a.type ∧ a.values ≠ [] ∧ SetOfOrdered a.values
  | .basicConstraints _ _ => True
  | .nameConstraints p e =>
    (∀ ts, p = some ts → GeneralSubtreesSyntax ts) ∧ (∀ ts, e = some ts → GeneralSubtreesSyntax ts)
  | .policyConstraints _ _ => True
  | .extKeyUsage ps => ps ≠ [] ∧ ∀ p ∈ ps, OidValid p
  | .cRLDistributionPoints ds => ds ≠ [] ∧ ∀ d ∈ ds, d.Syntax
  | .inhibitAnyPolicy _ => True
  | .freshestCRL ds => ds ≠ [] ∧ ∀ d ∈ ds, d.Syntax
  | .authorityInfoAccess as => as ≠ [] ∧ ∀ a ∈ as, a.Syntax
  | .subjectInfoAccess as => as ≠ [] ∧ ∀ a ∈ as, a.Syntax

/-- `bytes` is the extnValue of extension `oid` carrying `v`. -/
def ExtDecodes (oid : Oid) (bytes : Bytes) (v : ExtValue) : Prop :=
  v.oid = oid ∧ v.Syntax ∧ v.der.WF ∧ v.der.encode = bytes

/-! ### The decoded certificate -/

/-- The meaning of an extension's value: decoded when recognized, otherwise
opaque (only its octets, in `Extension.extnValue`). -/
inductive ExtnContent where
  | known (v : ExtValue)
  | opaque
  deriving Repr

/-- A decoded certificate: every field, plus one content per extension, in
order. -/
structure Parsed where
  cert : Certificate
  contents : List ExtnContent
  deriving Repr

def Parsed.tbs (p : Parsed) : TBSCertificate := p.cert.tbsCertificate

def Parsed.extensions (p : Parsed) : List Extension := p.tbs.extensions.getD []

def Parsed.pairs (p : Parsed) : List (Extension × ExtnContent) := p.extensions.zip p.contents

/-- Contents line up with the extensions: recognized ones decode, the rest
are opaque. -/
def ContentsMatch (R : Recognition) : List Extension → List ExtnContent → Prop
  | [], [] => True
  | e :: es, k :: ks =>
    (if e.extnID ∈ R.oids then ∃ v, k = .known v ∧ ExtDecodes e.extnID e.extnValue v else k = .opaque) ∧
    ContentsMatch R es ks
  | _, _ => False

/-- A decoded certificate that a DER certificate denotes under `R`. -/
def Parsed.Valid (R : Recognition) (p : Parsed) : Prop :=
  p.cert.Syntax ∧ ContentsMatch R p.extensions p.contents

def Parsed.encode (p : Parsed) : Bytes := p.cert.der.encode

/-! ### Lookups used by the rules -/

/-- The certificate carries extension value `v` with criticality `crit`. -/
def Parsed.Has (p : Parsed) (crit : Bool) (v : ExtValue) : Prop :=
  ∃ e, (e, ExtnContent.known v) ∈ p.pairs ∧ e.critical = crit

def Parsed.HasV (p : Parsed) (v : ExtValue) : Prop := ∃ crit, p.Has crit v

def Parsed.HasOid (p : Parsed) (o : Oid) : Prop := ∃ e ∈ p.extensions, e.extnID = o

/-- Some extension with this OID is marked critical. -/
def Parsed.CriticalOid (p : Parsed) (o : Oid) : Prop := ∃ e ∈ p.extensions, e.extnID = o ∧ e.critical = true

def Parsed.isCA (p : Parsed) : Prop := ∃ pl, p.HasV (.basicConstraints true pl)

def Parsed.keyUsagePresent (p : Parsed) : Prop := ∃ bs, p.HasV (.keyUsage bs)

/-- Key usage bit `i` is asserted. -/
def Parsed.keyUsageBit (p : Parsed) (i : Nat) : Prop := ∃ bs, p.HasV (.keyUsage bs) ∧ bs.getD i false = true

def bitKeyCertSign : Nat := 5
def bitCrlSign : Nat := 6

/-- The general names of the subjectAltName and issuerAltName extensions,
the two whose names section 4.2.1.6 constrains ("Issuer alternative name
MUST be encoded as in 4.2.1.6", 4.2.1.7). -/
def Parsed.AltName (p : Parsed) (g : GeneralName) : Prop :=
  ∃ gs, (p.HasV (.subjectAltName gs) ∨ p.HasV (.issuerAltName gs)) ∧ g ∈ gs

def Parsed.SubjectAltName (p : Parsed) (g : GeneralName) : Prop :=
  ∃ gs, p.HasV (.subjectAltName gs) ∧ g ∈ gs

def Parsed.Subtree (p : Parsed) (t : GeneralSubtree) : Prop :=
  ∃ pe ex, p.HasV (.nameConstraints pe ex) ∧ ((∃ ts, pe = some ts ∧ t ∈ ts) ∨ (∃ ts, ex = some ts ∧ t ∈ ts))

def Parsed.Policy (p : Parsed) (pi : PolicyInformation) : Prop :=
  ∃ ps, p.HasV (.certificatePolicies ps) ∧ pi ∈ ps

def Parsed.DistPoints (p : Parsed) (ds : List DistributionPoint) : Prop :=
  p.HasV (.cRLDistributionPoints ds) ∨ p.HasV (.freshestCRL ds)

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

def Parsed.ATVs (p : Parsed) (a : ATV) : Prop :=
  (∃ r ∈ p.tbs.issuer, a ∈ r) ∨ (∃ r ∈ p.tbs.subject, a ∈ r)

/-! ### Naming attributes (4.1.2.4, Appendix A.1) -/

def idAt (n : Nat) : Oid := [2, 5, 4, n]
def oidAtName : Oid := idAt 41
def oidAtSurname : Oid := idAt 4
def oidAtGivenName : Oid := idAt 42
def oidAtInitials : Oid := idAt 43
def oidAtGenerationQualifier : Oid := idAt 44
def oidAtCommonName : Oid := idAt 3
def oidAtLocalityName : Oid := idAt 7
def oidAtStateOrProvinceName : Oid := idAt 8
def oidAtOrganizationName : Oid := idAt 10
def oidAtOrganizationalUnitName : Oid := idAt 11
def oidAtTitle : Oid := idAt 12
def oidAtDnQualifier : Oid := idAt 46
def oidAtCountryName : Oid := idAt 6
def oidAtSerialNumber : Oid := idAt 5
def oidAtPseudonym : Oid := idAt 65
def oidDomainComponent : Oid := [0, 9, 2342, 19200300, 100, 1, 25]
def oidEmailAddress : Oid := [1, 2, 840, 113549, 1, 9, 1]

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

/-- The value has the syntax Appendix A.1 gives its attribute type. Types
outside the list are unconstrained (ANY). -/
def AttributeValueOk (type : Oid) (v : Der) : Prop :=
  (∀ ub, directoryStringBound type = some ub →
    ∃ s : Str, v = s.der ∧ s.kind.isDirectoryString ∧ s.SizeIn 1 (some ub)) ∧
  (type = oidAtCountryName → ∃ c, v = Str.der ⟨.printable, c⟩ ∧ Str.SizeIn ⟨.printable, c⟩ 2 (some 2)) ∧
  (type = oidAtSerialNumber → ∃ c, v = Str.der ⟨.printable, c⟩ ∧ Str.SizeIn ⟨.printable, c⟩ 1 (some 64)) ∧
  (type = oidAtDnQualifier → ∃ c, v = Str.der ⟨.printable, c⟩) ∧
  (type = oidDomainComponent → ∃ c, v = Str.der ⟨.ia5, c⟩) ∧
  (type = oidEmailAddress → ∃ c, v = Str.der ⟨.ia5, c⟩ ∧ Str.SizeIn ⟨.ia5, c⟩ 1 (some 255))

/-! ### IP address constraint shape (4.2.1.10) -/

def octetBits (b : Nat) : List Bool := (List.range 8).reverse.map (fun i => b / 2 ^ i % 2 = 1)

/-- A CIDR mask: ones, then zeros (RFC 4632). -/
def PrefixMask (m : Bytes) : Prop :=
  ∃ k, m.codes.flatMap octetBits = List.replicate k true ++ List.replicate (8 * m.length - k) false

/-! ## Part 5. The rules of sections 4.1 and 4.2 -/

/-- Each MUST or MUST NOT of sections 4.1 and 4.2 that can be checked from
the certificate alone and that the RFC does not require relying parties
to accept when broken. A conforming CA never issues a certificate that
breaks one; a parser may reject one that does. -/
inductive CertRule where
  /-- 4.1.1.2, 4.1.2.3: signatureAlgorithm MUST equal tbsCertificate.signature. -/
  | signatureAlgorithmMismatch
  /-- 4.1.2.2: the serial number MUST be a positive integer. -/
  | serialNotPositive
  /-- 4.1.2.2: CAs MUST NOT use serialNumber values longer than 20 octets. -/
  | serialTooLong
  /-- 4.1.2.4: the issuer field MUST contain a non-empty DN. -/
  | issuerEmpty
  /-- 4.1.2.5.2: GeneralizedTime MUST NOT include fractional seconds. -/
  | fractionalSeconds
  /-- 4.1.2.6, 4.2.1.6: an empty subject requires a critical subjectAltName. -/
  | emptySubjectWithoutCriticalSan
  /-- 4.1.2.6: a CA (basic constraints cA TRUE) has a non-empty subject. -/
  | caSubjectEmpty
  /-- 4.1.2.6: a CRL issuer (key usage cRLSign) has a non-empty subject. -/
  | crlIssuerSubjectEmpty
  /-- 4.1.2.8, 4.1 (ASN.1 comments): unique identifiers MUST NOT appear in v1. -/
  | uniqueIdentifierInV1
  /-- 4.1 ASN.1 and 4.1.2.8: unique identifiers appear only in v2 or v3,
  including when the INTEGER version is an otherwise unknown value. -/
  | uniqueIdentifierOutsideV2V3
  /-- 4.1.2.8: CAs MUST NOT generate certificates with unique identifiers. -/
  | uniqueIdentifierPresent
  /-- 4.1.2.1, 4.1.2.9: extensions appear only in v3. -/
  | extensionsNotV3
  /-- 4.2: a certificate MUST NOT include more than one instance of an extension. -/
  | duplicateExtension
  /-- 4.2.1.1: authority key identifier MUST be non-critical. -/
  | authorityKeyIdentifierCritical
  /-- Appendix A.2: authorityCertIssuer and authorityCertSerialNumber MUST both
  be present or both be absent. -/
  | authorityCertIssuerSerialUnpaired
  /-- 4.2.1.2: subject key identifier MUST be non-critical. -/
  | subjectKeyIdentifierCritical
  /-- 4.2.1.2: it MUST appear in all CA certificates (cA TRUE). -/
  | caWithoutSubjectKeyIdentifier
  /-- 4.2.1.3: at least one key usage bit MUST be set. -/
  | keyUsageEmpty
  /-- 4.2.1.3, 4.2.1.9: keyCertSign requires basic constraints cA TRUE. -/
  | keyCertSignWithoutCA
  /-- 4.2.1.9: a certificate whose key verifies certificate signatures
  (keyCertSign asserted) MUST mark basic constraints critical. -/
  | certSignerBasicConstraintsNotCritical
  /-- 4.2.1.9: pathLenConstraint only with cA TRUE and keyCertSign asserted. -/
  | pathLenWithoutCertSign
  /-- 4.2.1.4: a policy OID MUST NOT appear more than once. -/
  | duplicatePolicy
  /-- 4.2.1.4: qualifiers on anyPolicy are limited to CPS pointer and user notice. -/
  | anyPolicyOtherQualifier
  /-- 4.2.1.4: a CPS pointer is a URI, with RFC 3986 syntax. -/
  | cpsPointerNotUri
  /-- 4.2.1.4: explicitText MUST NOT be VisibleString or BMPString. -/
  | explicitTextEncoding
  /-- 4.2.1.4: "The explicitText field is a string with a maximum size of
  200 characters"; certificate users "SHOULD gracefully handle explicitText
  with more than 200 characters", so a longer one is a MAY-reject. -/
  | displayTextTooLong
  /-- 4.2.1.5: policies MUST NOT be mapped to or from anyPolicy. -/
  | policyMappingAnyPolicy
  /-- 4.2.1.6, 4.2.1.7: alternative names MUST NOT contain empty GeneralName fields. -/
  | altNameEmpty
  /-- 4.2.1.6: iPAddress is exactly 4 (IPv4) or 16 (IPv6) octets. -/
  | altNameIPAddressLength
  /-- 4.2.1.6: dNSName in preferred name syntax, and not " ". -/
  | altNameDnsSyntax
  /-- 4.2.1.6: rfc822Name is a Mailbox (RFC 2821 4.1.2). -/
  | altNameRfc822Syntax
  /-- 4.2.1.6: URI is an absolute RFC 3986 URI, scheme and scheme-specific part,
  FQDN or IP host when there is an authority. -/
  | altNameUriSyntax
  /-- 4.2.1.6 (via 4.1.2.4 and Appendix A.1): attribute values have their
  type's syntax; also in issuer and subject. -/
  | attributeValueSyntax
  /-- 4.2.1.8 and Appendix A.1: AttributeValue is defined by its type,
  including values in the subjectDirectoryAttributes extension. -/
  | directoryAttributeValueSyntax
  /-- 4.2.1.13 and 4.2.2: a URI distribution point or access location
  contains a URI. LDAP locations may omit the host, unlike SAN URIs. -/
  | locationUriSyntax
  /-- 4.2.1.8: subject directory attributes MUST be non-critical. -/
  | subjectDirectoryAttributesCritical
  /-- 4.2.1.10: name constraints only in a CA certificate. -/
  | nameConstraintsNotCA
  /-- 4.2.1.10: name constraints MUST be critical. -/
  | nameConstraintsNotCritical
  /-- 4.2.1.10: permittedSubtrees or excludedSubtrees MUST be present. -/
  | nameConstraintsEmpty
  /-- 4.2.1.10: minimum MUST be zero. -/
  | subtreeMinimumNonZero
  /-- 4.2.1.10: maximum MUST be absent. -/
  | subtreeMaximumPresent
  /-- 4.2.1.10: an iPAddress constraint is 8 (IPv4) or 32 (IPv6) octets, CIDR style. -/
  | subtreeIPAddressForm
  /-- 4.2.1.10: a URI constraint MUST be a fully qualified domain name (host) or
  a domain (leading period). -/
  | subtreeUriForm
  /-- 4.2.1.10: DNS constraints are DNS names, and mail constraints are
  a complete mailbox, a host, or a domain with a leading period. -/
  | subtreeDnsOrMailForm
  /-- 4.2.1.11: requireExplicitPolicy or inhibitPolicyMapping MUST be present. -/
  | policyConstraintsEmpty
  /-- 4.2.1.11: policy constraints MUST be critical. -/
  | policyConstraintsNotCritical
  /-- 4.2.1.13, 4.2.1.15: a distribution point MUST NOT consist of only reasons. -/
  | distributionPointOnlyReasons
  /-- 4.2.1.13: cRLIssuer MUST only contain a distinguished name. -/
  | crlIssuerNotDirectoryName
  /-- 4.2.1.13: nameRelativeToCRLIssuer MUST NOT be used when cRLIssuer holds
  more than one distinguished name. -/
  | relativeNameWithSeveralCrlIssuers
  /-- 4.2.1.13, 4.2.1.15: an LDAP URI in a DistributionPointName is an RFC
  4516 URL that "MUST include a <dn> field containing the distinguished name
  of the entry holding the CRL, MUST include a single <attrdesc>". The
  entry holding a CRL is a directory entry, so its DN is not the empty
  string (RFC 4516 3: the empty DN is the default when no <dn> is given;
  RFC 4512 5.1: it names the root DSE, which is not an entry). A single
  attrdesc that is "an appropriate attribute description for the
  attribute that holds the CRL" is one <attributedescription>: RFC 4516
  lets an attrdesc hold several comma-separated selectors, so only a field
  holding exactly one selector can be read as single, and "1.1" and "*"
  are not attribute descriptions. -/
  | crlLdapUrl
  /-- 4.2.2.1, 4.2.2.2: for id-ad-caIssuers and id-ad-caRepository, an LDAP
  URI accessLocation is an RFC 4516 URL that "MUST include a <dn> field
  containing the distinguished name of the entry holding the certificates,
  MUST include an <attributes> field that lists appropriate attribute
  descriptions"; the DN is not empty (as for `crlLdapUrl`) and every
  listed selector is an <attributedescription> ("1.1" and "*" are not). -/
  | accessLdapUrl
  /-- 4.2.1.14: inhibit anyPolicy MUST be critical. -/
  | inhibitAnyPolicyNotCritical
  /-- 4.2.1.15: freshest CRL MUST be non-critical. -/
  | freshestCrlCritical
  /-- 4.2.2.1: authority information access MUST be non-critical. -/
  | authorityInfoAccessCritical
  /-- 4.2.2.2: subject information access MUST be non-critical. -/
  | subjectInfoAccessCritical
  deriving DecidableEq, Repr

/-- The general names a rule about empty fields looks at. -/
def GeneralName.Empty : GeneralName → Prop
  | .rfc822Name s | .dNSName s | .uniformResourceIdentifier s | .iPAddress s => s = []
  | .directoryName n => n = []
  | _ => False

/-- The reasons ReasonFlags names, bits 1..8 (4.2.1.13). -/
def CoversAllReasons (d : DistributionPoint) : Prop :=
  d.reasons = none ∨ ∃ r, d.reasons = some r ∧ ∀ i, 1 ≤ i → i ≤ 8 → r.getD i false = true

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
      (s.kind = .visible ∨ s.kind = .bmp)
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

/-- MUSTs of sections 4.1 and 4.2 that bind only the CA, where the RFC
requires applications to process certificates that break them. A
conforming CA never issues such a certificate; a parser never rejects one
for it. -/
inductive CaOnlyRule where
  /-- 4.1.2.5: "CAs conforming to this profile MUST always encode
  certificate validity dates through the year 2049 as UTCTime; certificate
  validity dates in 2050 or later MUST be encoded as GeneralizedTime.
  Conforming applications MUST be able to process validity dates that are
  encoded in either UTCTime or GeneralizedTime." UTCTime cannot express
  2050 or later (4.1.2.5.1), so only the first half needs a check. -/
  | validityNotUtcBefore2050
  deriving DecidableEq, Repr

def Parsed.ViolatesCaOnly (p : Parsed) : CaOnlyRule → Prop
  | .validityNotUtcBefore2050 =>
    ∃ t ∈ [p.tbs.validity.notBefore, p.tbs.validity.notAfter], ∃ d, t = .gen d ∧ d.year ≤ 2049

/-- Forms the RFC lets an application refuse although no MUST forbids them. -/
inductive Choice where
  /-- 4.1.2.1: accepting v1 and v2 is a SHOULD; only v3 recognition is
  mandatory. An application may decline these older certificate versions. -/
  | legacyVersion
  /-- 4.1.2.1: "Implementations SHOULD be prepared to accept any version
  certificate"; only v3 MUST be recognized. A version other than v1, v2, v3. -/
  | unknownVersion
  /-- A validity time with second 60 (ISO 8601 leap second). -/
  | leapSecond
  /-- 4.2.1.6: wildcard semantics are left to applications. -/
  | wildcardDnsName
  /-- 4.2.1.4: an unrecognized additional policy qualifier may be refused;
  Appendix A.2 also allows implementations to recognize additional ones. -/
  | otherPolicyQualifier
  /-- 4.2: extnValue "contains the DER encoding of an ASN.1 value"; an
  unrecognized extension whose octets are not one DER value. -/
  | opaqueNotDer
  /-- 4.2.1.10: a critical name constraints extension holding a constraint
  on a name form the application does not process. Section 4.2.1.10 makes
  rejection mandatory only "if ... an instance of that name form appears in
  the subject field or subjectAltName extension of a subsequent
  certificate" (`NameConstraintsMustReject`); the CA certificate itself may
  be refused, as the general rule of section 4.2 would have it. -/
  | unprocessedNameConstraint
  /-- 4.2.1.10: a critical name constraints extension with a minimum other
  than zero or a maximum, which the application does not process. Rejection
  is mandatory only "for a name form that appears in a subsequent
  certificate" (`NameConstraintsMustReject`). -/
  | unprocessedSubtreeBounds
  deriving DecidableEq, Repr

def Parsed.Uses (R : Recognition) (p : Parsed) : Choice → Prop
  | .legacyVersion => p.tbs.version = 0 ∨ p.tbs.version = 1
  | .unknownVersion => p.tbs.version ≠ 0 ∧ p.tbs.version ≠ 1 ∧ p.tbs.version ≠ 2
  | .leapSecond => ∃ t ∈ [p.tbs.validity.notBefore, p.tbs.validity.notAfter], t.dateTime.second = 60
  | .wildcardDnsName => ∃ s, p.AltName (.dNSName s) ∧ DnsWildcard s.codes
  | .otherPolicyQualifier =>
    ∃ pi qs o q, p.Policy pi ∧ pi.policyQualifiers = some qs ∧
      PolicyQualifier.other o q ∈ qs ∧ R.interpretsOtherQualifier o = false
  | .opaqueNotDer => ∃ e, (e, ExtnContent.opaque) ∈ p.pairs ∧ ¬ IsDerValue e.extnValue
  | .unprocessedNameConstraint => ∃ g, p.NameAt true .constraint g ∧ ¬ R.ProcessesName .constraint g
  | .unprocessedSubtreeBounds =>
    R.processesSubtreeBounds = false ∧
    ∃ pe ex t, p.Has true (.nameConstraints pe ex) ∧
      ((∃ ts, pe = some ts ∧ t ∈ ts) ∨ (∃ ts, ex = some ts ∧ t ∈ ts)) ∧
      (t.minimum ≠ 0 ∨ t.maximum.isSome)

/-- Section 4.2: "A certificate-using system MUST reject the certificate if
it encounters a critical extension it does not recognize or a critical
extension that contains information that it cannot process." -/
inductive MandatoryReject where
  /-- A critical extension that is not recognized. -/
  | unrecognizedCritical (oid : Oid)
  /-- A critical certificate policies extension carrying any qualifier
  the implementation does not interpret: "If this extension is critical, the
  path validation software MUST be able to interpret this extension
  (including the optional qualifier), or MUST reject the certificate"
  (4.2.1.4). -/
  | uninterpretableCriticalPolicyQualifier
  /-- A critical extension holding, at `site`, a general name the
  implementation cannot process (4.2): an alternative name, a distribution
  point fullName or cRLIssuer name (4.2.1.13, 4.2.1.15), an
  authorityCertIssuer name (4.2.1.1), or an access location (4.2.2.1,
  4.2.2.2). A name constraint base is not among them: section 4.2.1.10
  ties that rejection to a subsequent certificate that holds a name of the
  form (`Choice.unprocessedNameConstraint`, `NameConstraintsMustReject`). -/
  | unprocessableCriticalName (site : NameSite)
  /-- A critical cRLDistributionPoints or freshestCRL holding a
  nameRelativeToCRLIssuer the implementation cannot process (4.2). -/
  | unprocessableCriticalRelativeName
  /-- A critical authorityInfoAccess or subjectInfoAccess holding an access
  method the implementation cannot process (4.2). -/
  | unprocessableCriticalAccessMethod
  /-- A critical subjectDirectoryAttributes holding an attribute type the
  implementation cannot process (4.2). -/
  | unprocessableCriticalDirectoryAttribute
  /-- "If the policyConstraints extension is marked as critical and the
  inhibitPolicyMapping field is present, applications that do not implement
  support for the inhibitPolicyMapping field MUST reject the certificate"
  (4.2.1.11). -/
  | unsupportedInhibitPolicyMapping
  deriving Repr

def Parsed.Must (R : Recognition) (p : Parsed) : MandatoryReject → Prop
  | .unrecognizedCritical o => ∃ e, (e, ExtnContent.opaque) ∈ p.pairs ∧ e.extnID = o ∧ e.critical = true
  | .uninterpretableCriticalPolicyQualifier =>
    ∃ ps pi qs q, p.Has true (.certificatePolicies ps) ∧ pi ∈ ps ∧ pi.policyQualifiers = some qs ∧ q ∈ qs ∧
      match q with
      | .cps _ => R.interpretsQualifier .cps = false
      | .userNotice _ _ => R.interpretsQualifier .userNotice = false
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

/-- The fields of a time in order of significance, the fractional digits
padded with zeros to `n` digits. Both time types are in Greenwich Mean
Time ("Z", 4.1.2.5.1, 4.1.2.5.2), and the decoded year of a UTCTime is
already the year 4.1.2.5.1 assigns to YY (19YY for YY of 50 or more, 20YY
below 50; `utcContent`, `UtcOk`). -/
def DateTime.key (d : DateTime) (n : Nat) : List Nat :=
  [d.year, d.month, d.day, d.hour, d.minute, d.second] ++ d.frac ++ List.replicate (n - d.frac.length) 0

/-- `a` is the same instant as `b` or earlier. -/
def DateTime.Le (a b : DateTime) : Prop :=
  let n := max a.frac.length b.frac.length
  lexLe (a.key n) (b.key n)

/-- The comparisons that RFC 5280 makes optional, leaves to the
implementation, or does not define. -/
structure NameMatching where
  /-- 7.1: "Implementations may encounter certificates and CRLs with names
  encoded using TeletexString, BMPString, or UniversalString, but support
  for these is OPTIONAL." Whether the implementation compares values of the
  kind. PrintableString and UTF8String are always compared: "Conforming
  implementations MUST support UTF8String and PrintableString." -/
  comparesLegacy : StrKind → Bool
  /-- RFC 4518 2.1: "TeletexString values are transcoded to Unicode. As
  there is no standard for mapping TeletexString values to Unicode, the
  mapping is left a local matter." The implementation's mapping, used when
  it compares TeletexString. -/
  teletexToUnicode : Bytes → Option (List Nat)
  /-- 7.1: "Support for attribute types that use other equality matching
  rules is optional." The comparison of two values neither of which is a
  DirectoryString kind of string, for attribute types other than
  domainComponent and emailAddress. It is symmetric and transitive. -/
  otherMatch : Oid → Der → Der → Prop
  otherSymm : ∀ o v w, otherMatch o v w → otherMatch o w v
  otherTrans : ∀ o u v w, otherMatch o u v → otherMatch o v w → otherMatch o u w
  /-- Name `g` lies in the subtree of base `c` for the forms whose
  constraint semantics RFC 5280 does not define: "The syntax and semantics
  for name constraints for otherName, ediPartyName, and registeredID are
  not defined by this specification" (4.2.1.10); for x400Address the
  section requires the restrictions be applied but gives no matching rule. -/
  otherWithin : GeneralName → GeneralName → Prop
  /-- Name `g` lies in subtree `t` whose minimum is not zero or whose
  maximum is present: "the minimum and maximum fields are not used with any
  name forms" in this profile (4.2.1.10), and their meaning is X.509's. -/
  boundedWithin : GeneralName → GeneralSubtree → Prop

/-- RFC 4518 2.1, Transcode: the Unicode code points of a string value.
"PrintableString values are transcoded directly to Unicode. UniversalString,
UTF8String, and bmpString values need not be transcoded as they are
Unicode-based strings". `none` when the content is not in the type's
repertoire, when the implementation does not compare the kind (7.1), and for
the kinds that are not DirectoryString. -/
def NameMatching.transcode (M : NameMatching) (s : Str) : Option (List Nat) :=
  match s.kind with
  | .printable => strCodes .printable s.content
  | .utf8 => strCodes .utf8 s.content
  | .universal => if M.comparesLegacy .universal = true then strCodes .universal s.content else none
  | .bmp => if M.comparesLegacy .bmp = true then strCodes .bmp s.content else none
  | .teletex => if M.comparesLegacy .teletex = true then M.teletexToUnicode s.content else none
  | _ => none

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
  ∃ a b, M.transcode s = some a ∧ M.transcode t = some b ∧ Charsets.Match .caseIgnore a b

/-- A DER value that is a string of one of the DirectoryString kinds. -/
def IsDirectoryStringValue (v : Der) : Prop := ∃ s : Str, v = s.der ∧ s.kind.isDirectoryString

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
def NameMatching.valueMatch (M : NameMatching) (o : Oid) (v w : Der) : Prop :=
  if o = oidDomainComponent ∨ o = oidEmailAddress then
    ∃ a b : Bytes, v = Str.der ⟨.ia5, a⟩ ∧ w = Str.der ⟨.ia5, b⟩ ∧ CiEq a.codes b.codes
  else if IsDirectoryStringValue v ∨ IsDirectoryStringValue w then
    ∃ s t : Str, v = s.der ∧ w = t.der ∧ M.stringMatch s t
  else M.otherMatch o v w

/-- Matching of attribute values is symmetric. -/
theorem NameMatching.valueMatch_symm (M : NameMatching) (o : Oid) (v w : Der)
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
  unfold Str.der tU at h
  injection h with htag hcontent
  injection htag with _ hnum
  have hk : k = k' := by
    cases k <;> cases k' <;> first | rfl | (simp [StrKind.tagNum] at hnum)
  subst hk
  subst hcontent
  rfl

/-- Only the DirectoryString kinds transcode. -/
theorem NameMatching.transcode_kind (M : NameMatching) {s : Str} {a : List Nat}
    (h : M.transcode s = some a) : s.kind.isDirectoryString := by
  unfold NameMatching.transcode at h
  cases hk : s.kind <;> simp only [hk, reduceCtorEq] at h <;>
    simp only [StrKind.isDirectoryString]

/-- Matching of attribute values is transitive. -/
theorem NameMatching.valueMatch_trans (M : NameMatching) (o : Oid) (u v w : Der)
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
    have strings : ∀ {x y : Der}, (∃ s t : Str, x = s.der ∧ y = t.der ∧ M.stringMatch s t) →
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
      rw [hb] at hb'
      cases hb'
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

/-- 7.1: "Two naming attributes match if the attribute types are the same
and the values of the attributes are an exact match after processing with
the string preparation algorithm." -/
def AtvMatch (M : NameMatching) (a b : ATV) : Prop := a.type = b.type ∧ M.valueMatch a.type a.value b.value

/-- 7.1: "Two relative distinguished names RDN1 and RDN2 match if they have
the same number of naming attributes and for each naming attribute in RDN1
there is a matching naming attribute in RDN2." -/
def RdnMatch (M : NameMatching) (r1 r2 : RDN) : Prop :=
  r1.length = r2.length ∧ ∀ a ∈ r1, ∃ b ∈ r2, AtvMatch M a b

/-- 7.1: "Two distinguished names DN1 and DN2 match if they have the same
number of RDNs, for each RDN in DN1 there is a matching RDN in DN2, and the
matching RDNs appear in the same order in both DNs." -/
def DnMatch (M : NameMatching) (n1 n2 : DName) : Prop :=
  n1.length = n2.length ∧ ∀ i, i < n1.length → RdnMatch M (n1.getD i []) (n2.getD i [])

/-! ### Rules only the issuer can check -/

/-- The transport behind an access location (4.2.2.1, 4.2.2.2). -/
inductive AccessTransport where
  | http
  | ftp
  | ldap
  | email
  | other
  deriving DecidableEq, Repr

/-- An entity is independent of its names and keys: one entity can have
several certificates, names and keys (4.1.2.2, 4.1.2.6, 4.2.1.1). -/
abbrev Entity := Nat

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

/-- The decoded facts about a CRL needed by sections 4.1.2.6 and 4.2.1.13.
The external CRL decoder supplies these projections of `encoding`; they
must describe that same CRL, not independently chosen properties. Its
signature and complete ASN.1 syntax belong to section 5. -/
structure IssuedCrl where
  encoding : Bytes
  issuer : Entity
  issuerName : DName
  signingKey : SubjectPublicKeyInfo
  reasons : Nat → Prop
  covers : Certificate → Prop

/-- A resource's decoded format. The retrieval observations below refer to
actual resources; these constructors distinguish the formats required by
4.2.1.13 and 4.2.2 from other content. -/
inductive RetrievedResource where
  | derCrl (crl : IssuedCrl)
  | decodedCrl (crl : IssuedCrl)
  | derCertificate (certificate : Certificate)
  | certsOnlyCms (certificates : List Certificate)
  | other (content : Bytes)

/-- What an alternative name identifies, independently of its ASN.1 tag. -/
inductive IdentityKind where
  | mailbox
  | host
  | other

/-- A CA's verification of a particular subject's name (4.2.1.6). -/
structure VerifiedName where
  verifier : Entity
  subject : Entity
  name : GeneralName
  identity : IdentityKind

/-- The two allocation procedures permitted for purpose OIDs (4.2.1.12). -/
inductive OidAllocationAuthority where
  | iana
  | x660

structure PurposeAllocation where
  purpose : Oid
  authority : OidAllocationAuthority

/-- Facts the issuer knows that are not in the certificate. The issuance,
verification, allocation, retrieval and path relations describe the actual
world, including every relevant record; they are not selectable subsets
for a particular conformance judgment. Visible facts are checked against
the certificate by `contextFactsInconsistent`. Path validity is supplied
by section 6; retirement quantifies over its actual paths and times. -/
structure IssuanceContext where
  current : IssuedCertificate
  /-- Extensions the issuing CA supports, whether or not this particular
  certificate includes them (4.2). -/
  supportsExtension : Oid → Prop
  certificates : IssuedCertificate → Prop
  crls : IssuedCrl → Prop
  matching : NameMatching
  /-- CAs in the same naming domain, for the legacy issuer encoding
  exception in 4.1.2.4. -/
  namingDomain : Entity → Nat
  verifiedNames : VerifiedName → Prop
  purposeAllocations : PurposeAllocation → Prop
  /-- The current CRL denoted by a distribution point. -/
  distributionCrl : DistributionPoint → Option IssuedCrl
  /-- What a named location currently returns. -/
  retrieves : GeneralName → Option RetrievedResource
  /-- CRLs stored in a directory entry, independently of its access URI. -/
  directoryCrls : DName → IssuedCrl → Prop
  /-- None means status maintenance continues through notAfter. -/
  statusMaintenanceEnds : Option DateTime
  statusMaintenanceTimeValid : ∀ t, statusMaintenanceEnds = some t → t.Valid
  /-- Actual valid paths, ordered from trust anchor toward the target;
  the last certificate is the target (section 6). -/
  validPaths : DateTime → List Certificate → Prop
  pathTimesValid : ∀ t path, validPaths t path → t.Valid
  /-- The certificate is self-signed (signed with its own subject key). -/
  selfSigned : Bool
  /-- The subject key will verify signatures on certificates. -/
  signsCertificates : Bool
  /-- The subject key will verify signatures on CRLs. -/
  signsCrls : Bool
  /-- The attribute keeps a legacy TeletexString, BMPString or UniversalString
  encoding under the exceptions of 4.1.2.4 and 4.1.2.6 (c). -/
  legacyEncoding : ATV → Prop
  /-- The CRL behind this distribution point is issued by the certificate issuer. -/
  crlIssuedByCertIssuer : DistributionPoint → Prop
  /-- The cRLIssuer DN corresponds to an X.500 or LDAP directory entry where
  the CRL is located. -/
  crlIssuerIsDirectoryEntry : DistributionPoint → Prop
  /-- How the information or service behind an access description is reached. -/
  accessVia : AccessDescription → AccessTransport
  /-- For an LDAP URI in this distribution point: the decoded DN names "the
  entry holding the CRL" and the attribute description is "appropriate ...
  for the attribute that holds the CRL [RFC4523]" (4.2.1.13). -/
  ldapCrlLocation : DistributionPoint → List Nat → List Nat → Prop
  /-- For an LDAP URI in this access description: the decoded DN names "the
  entry holding the certificates" and the listed attribute descriptions are
  "appropriate attribute descriptions for the attributes that hold the DER
  encoded certificates or cross-certificate pairs [RFC4523]" (4.2.2.1,
  4.2.2.2). -/
  ldapCertLocation : AccessDescription → List Nat → List (List Nat) → Prop

/-- The actual signing key and matching issuer and subject names determine
self-signing; an unchecked Boolean cannot waive the authority identifier
requirement (4.2.1.1). -/
def IssuanceContext.SelfSigned (ctx : IssuanceContext) (p : Parsed) : Prop :=
  ctx.current.issuer = ctx.current.subject ∧
  ctx.current.signingKey.der.encode = p.tbs.subjectPublicKeyInfo.der.encode ∧
  DnMatch ctx.matching p.tbs.issuer p.tbs.subject

/-- Actual issued signatures also establish key use, even if a declared
intention says otherwise (4.2.1.3). -/
def IssuanceContext.CertSigner (ctx : IssuanceContext) (p : Parsed) : Prop :=
  ctx.signsCertificates = true ∨
  ∃ c, ctx.certificates c ∧ c.issuer = ctx.current.subject ∧
    c.parsed.encode ≠ p.encode ∧
    c.signingKey.der.encode = p.tbs.subjectPublicKeyInfo.der.encode

def IssuanceContext.CrlSigner (ctx : IssuanceContext) (p : Parsed) : Prop :=
  ctx.signsCrls = true ∨
  ∃ c, ctx.crls c ∧ c.issuer = ctx.current.subject ∧
    c.signingKey.der.encode = p.tbs.subjectPublicKeyInfo.der.encode

/-- Actual issued certificate chains, whether or not path validation
accepts them. Rejected paths still matter when checking how a CA encoded
a name restriction (4.2.1.10). -/
inductive IssuanceContext.Follows (ctx : IssuanceContext) : IssuedCertificate → IssuedCertificate → Prop
  | direct {ca child : IssuedCertificate} :
      ctx.certificates ca → ctx.certificates child → child.issuer = ca.subject →
      child.signingKey.der.encode = ca.parsed.tbs.subjectPublicKeyInfo.der.encode →
      ctx.Follows ca child
  | trans {ca middle child : IssuedCertificate} :
      ctx.Follows ca middle → ctx.Follows middle child → ctx.Follows ca child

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

/-- A subject can preserve an established encoding, and a CA or CRL
issuer must preserve the encoding of its own issuer names (4.1.2.6). -/
def IssuanceContext.SubjectLegacyAttribute (ctx : IssuanceContext) (a : ATV) : Prop :=
  ctx.LegacyAttribute false a ∨
  (∃ c r b, ctx.certificates c ∧ c.issuer = ctx.current.subject ∧
    r ∈ c.parsed.tbs.issuer ∧ b ∈ r ∧ a.der.encode = b.der.encode) ∨
  (∃ c r b, ctx.crls c ∧ c.issuer = ctx.current.subject ∧
    r ∈ c.issuerName ∧ b ∈ r ∧ a.der.encode = b.der.encode)

/-- HTTP and FTP URI schemes, independent of a caller's transport hint. -/
def HttpOrFtpUri (s : Bytes) : Prop :=
  ∃ sch rest, s.codes = sch ++ 58 :: rest ∧
    (CiEq sch [104, 116, 116, 112] ∨ CiEq sch [102, 116, 112])

/-- The certificate formats allowed at an HTTP or FTP CA information
location (4.2.2.1, 4.2.2.2). -/
def RetrievedResource.CertificateFormat : RetrievedResource → Prop
  | .derCertificate c => c.Syntax
  | .certsOnlyCms cs => ∀ c ∈ cs, c.Syntax
  | _ => False

/-- Other transports may expose a decoded CRL without the single DER
object transfer format required specifically for HTTP and FTP. -/
def RetrievedResource.ContainsCrl (resource : RetrievedResource) (crl : IssuedCrl) : Prop :=
  match resource with
  | .derCrl actual | .decodedCrl actual => actual.encoding = crl.encoding
  | _ => False

inductive IssuanceRule where
  /-- 4.2: all CAs support key identifiers, basic constraints, key usage
  and policies; issuing an empty subject also requires SAN support. -/
  | caExtensionSupport
  /-- Contextual facts agree with the certificate being issued. -/
  | contextFactsInconsistent
  /-- 4.1.2.2: a CA never assigns one serial number to distinct certificates. -/
  | serialNumberReused
  /-- 4.1.2.6, 4.2.1.6: one issuing CA never assigns the same subject DN
  to different entities, including directoryName alternative names. -/
  | subjectNameReused
  /-- 4.1.2.6: a CA's subject name matches and has the identical encoding
  in the issuer fields of certificates and CRLs it issues. -/
  | subjectIssuerNameMismatch
  /-- 4.2.1.2: a CA's subject key identifier is the authority key
  identifier used in certificates signed with that key. -/
  | subjectKeyIdentifierMismatch
  /-- 4.2.1.10: directoryName restrictions use the identical encoding
  employed in the subject names they constrain. -/
  | directoryNameConstraintEncoding
  /-- 4.2.1.6: the CA verifies every subject alternative name. -/
  | subjectAlternativeNameUnverified
  /-- 4.2.1.6: DNS names must not represent Internet mail addresses. -/
  | dnsNameRepresentsMailbox
  /-- 4.2.1.6: every Internet mail address in SAN uses rfc822Name,
  including identities otherwise placed in URI or otherName fields. -/
  | mailboxIdentityWrongForm
  /-- 4.2.1.12: purpose identifiers are assigned by IANA or under X.660. -/
  | keyPurposeUnallocated
  /-- 4.1.2.5: no valid path remains after early status maintenance ends. -/
  | statusMaintenanceEndedWithValidPath
  /-- 4.2.1.13: the distribution point denotes a current CRL with the
  stated issuer, reasons and certificate coverage. -/
  | distributionCrlMismatch
  /-- 4.2.1.13: at least one referenced CRL covers this certificate for
  all revocation reasons, independently of the distribution point mask. -/
  | distributionCrlForAllReasons
  /-- 4.2.1.13: all fullName alternatives obtain the same current CRL;
  an HTTP or FTP URI returns a single DER encoded CRL. -/
  | distributionCrlResource
  /-- 4.2.2.1, 4.2.2.2: an HTTP or FTP CA information location returns
  a DER certificate or a BER/DER certs-only CMS message. -/
  | accessCertificateResource
  /-- 4.2.1.1: keyIdentifier MUST be included except in self-signed certificates. -/
  | authorityKeyIdentifierMissing
  /-- 4.1.2.4, 4.1.2.6, 4.2.1.6: DirectoryString attributes MUST be
  PrintableString or UTF8String outside the legacy exceptions. -/
  | directoryStringEncoding
  /-- 4.2.1.3: keys that verify certificate or CRL signatures carry key usage. -/
  | signerWithoutKeyUsage
  /-- 4.2.1.3: such a key MUST NOT be used unless keyCertSign or cRLSign is set. -/
  | signerKeyUsageBit
  /-- 4.2.1.9: a key that verifies certificate signatures needs critical
  basic constraints with cA TRUE. -/
  | certSignerWithoutBasicConstraints
  /-- 4.1.2.1: the version is v1, v2 or v3. -/
  | versionUndefined
  /-- 4.2: each extnValue contains the DER encoding of an ASN.1 value. -/
  | extensionValueNotDer
  /-- 4.2.1.13: if the certificate issuer is the CRL issuer, cRLIssuer is
  omitted and distributionPoint included; otherwise cRLIssuer is present. -/
  | crlIssuerField
  /-- 4.2.1.13: a cRLIssuer that is not a directory entry needs distributionPoint. -/
  | crlIssuerWithoutDistributionPoint
  /-- 4.1.2.6: new certificates with email addresses MUST use rfc822Name in
  subjectAltName (the emailAddress attribute may appear in addition). -/
  | emailAddressNotInAltName
  /-- 4.2.2.1, 4.2.2.2: for id-ad-caIssuers, id-ad-caRepository and
  id-ad-timeStamping reached over HTTP or FTP the accessLocation MUST be a
  uniformResourceIdentifier; for id-ad-timeStamping reached by e-mail it
  MUST be an rfc822Name. -/
  | accessLocationForm
  /-- 4.2.1.13, 4.2.1.15: an LDAP URI distribution point names the entry
  holding the CRL and an appropriate attribute description. -/
  | ldapCrlTarget
  /-- 4.2.2.1, 4.2.2.2: an LDAP URI for id-ad-caIssuers or id-ad-caRepository
  names the entry holding the certificates and appropriate attribute
  descriptions. -/
  | ldapCertTarget
  deriving DecidableEq, Repr

def GeneralName.isUri : GeneralName → Prop
  | .uniformResourceIdentifier _ => True
  | _ => False

def GeneralName.isRfc822 : GeneralName → Prop
  | .rfc822Name _ => True
  | _ => False

/-- Subject distinguished names carried in either allowed place. -/
def Parsed.SubjectDirectoryName (p : Parsed) (n : DName) : Prop :=
  (p.tbs.subject ≠ [] ∧ n = p.tbs.subject) ∨
  ∃ gs, p.HasV (.subjectAltName gs) ∧ GeneralName.directoryName n ∈ gs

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
      v.name.der.encode = g.der.encode ∧ v.identity = .mailbox ∧ g.form ≠ .rfc822Name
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
       ((∃ r ∈ p.tbs.subject, a ∈ r) ∧ ¬ ctx.SubjectLegacyAttribute a) ∨
       ((∃ n r, p.AltName (.directoryName n) ∧ r ∈ n ∧ a ∈ r) ∧ ¬ ctx.LegacyAttribute true a))
  | .signerWithoutKeyUsage =>
    (ctx.CertSigner p ∨ ctx.CrlSigner p) ∧ ¬ p.keyUsagePresent
  | .signerKeyUsageBit =>
    (ctx.CertSigner p ∧ ¬ p.keyUsageBit bitKeyCertSign) ∨
    (ctx.CrlSigner p ∧ ¬ p.keyUsageBit bitCrlSign)
  | .certSignerWithoutBasicConstraints =>
    ctx.CertSigner p ∧ ¬ ∃ pl, p.Has true (.basicConstraints true pl)
  | .versionUndefined => p.tbs.version ≠ 0 ∧ p.tbs.version ≠ 1 ∧ p.tbs.version ≠ 2
  | .extensionValueNotDer => ∃ e ∈ p.extensions, ¬ IsDerValue e.extnValue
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

/-! ### Usage restrictions on the certified key (4.2.1.3, 4.2.1.9, 4.2.1.12) -/

/-- Which key purposes the application judges consistent with a key usage
value. Section 4.2.1.12 requires use only "for a purpose consistent with
both extensions" and leaves consistency to the application (its per-purpose
key usage bits are ASN.1 comments: "may be consistent"). -/
structure PurposeConsistency where
  consistentWithKeyUsage : Oid → List Bool → Prop

/-- 4.2.1.12: the purpose is consistent with the extended key usage
extension (listed, or covered by anyExtendedKeyUsage) and, under the
application's relation, with the key usage extension. Each extension is
"processed independently". -/
def ConsistentWithBoth (C : PurposeConsistency) (p : Parsed) (purpose : Oid) : Prop :=
  OidValid purpose ∧
  (∀ ps, p.HasV (.extKeyUsage ps) → purpose ∈ ps ∨ oidAnyExtendedKeyUsage ∈ ps) ∧
  (∀ bs, p.HasV (.keyUsage bs) → C.consistentWithKeyUsage purpose bs)

def Parsed.extKeyUsagePresent (p : Parsed) : Prop := ∃ ps, p.HasV (.extKeyUsage ps)

/-- 4.2.1.12: "If a certificate contains both a key usage extension and an
extended key usage extension ... If there is no purpose consistent with
both extensions, then the certificate MUST NOT be used for any purpose." -/
def MustNotBeUsed (C : PurposeConsistency) (p : Parsed) : Prop :=
  p.keyUsagePresent ∧ p.extKeyUsagePresent ∧ ∀ purpose, ¬ ConsistentWithBoth C p purpose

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

/-- When key usage is present the key verifies CRL signatures only with
cRLSign set (4.2.1.3); never when the certificate "MUST NOT be used for any
purpose" (4.2.1.12). -/
def MayVerifyCrlSignatures (C : PurposeConsistency) (p : Parsed) : Prop :=
  (p.keyUsagePresent → p.keyUsageBit bitCrlSign) ∧ ¬ MustNotBeUsed C p

/-- 4.2.1.12: with extended key usage present the certificate MUST only be
used for an indicated purpose: a purpose that is neither listed nor covered
by anyExtendedKeyUsage must be refused. With key usage also present, "the
certificate MUST only be used for a purpose consistent with both
extensions". -/
def PurposeMustBeRefused (C : PurposeConsistency) (p : Parsed) (purpose : Oid) : Prop :=
  (∃ ps, p.HasV (.extKeyUsage ps) ∧ purpose ∉ ps ∧ oidAnyExtendedKeyUsage ∉ ps) ∨
  (p.keyUsagePresent ∧ p.extKeyUsagePresent ∧ ¬ ConsistentWithBoth C p purpose)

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

/-- Operations distinguished by the key usage bits (4.2.1.3). The two
agreement directions make encipherOnly and decipherOnly restrictions
observable independently of an application's EKU purpose vocabulary. -/
inductive KeyOperation where
  | digitalSignature
  | nonRepudiation
  | keyEncipherment
  | dataEncipherment
  | agreementEncipher
  | agreementDecipher
  | certificateSignature
  | crlSignature
  deriving DecidableEq, Repr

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

/-- 4.2.1.3, 4.2.1.9, 4.2.1.12: permission for a particular operation
and application purpose requires both independent restrictions, including
basic constraints when verifying certificate signatures. -/
def KeyUseAllowed (C : PurposeConsistency) (p : Parsed) (op : KeyOperation) (purpose : Oid) : Prop :=
  OidValid purpose ∧ KeyUsageAllows p op ∧ ConsistentWithBoth C p purpose ∧
    (op = .certificateSignature → MayVerifyCertSignatures C p) ∧
    (op = .crlSignature → MayVerifyCrlSignatures C p)

/-! ### What a name constraint permits and excludes (4.2.1.10)

Section 4.2.1.10 defines, for one constraint and one name, whether the name
lies in the constraint's subtree, and which names of a certificate the
constraints apply to. Name comparison follows section 7, to which 4.2.1.10
refers ("Additional rules for encoding and processing name constraints are
specified in Section 7"). -/

/-- A non-empty run of non-empty labels joined by dots: what "adding one or
more labels to the left-hand side" of a name adds, before the joining dot. -/
def Labels (pre : List Nat) : Prop :=
  ∃ ls : List (List Nat), ls ≠ [] ∧ (∀ l ∈ ls, l ≠ [] ∧ 46 ∉ l) ∧ pre = [46].intercalate ls

/-- dNSName constraint `c` is satisfied by name `n`: "Any DNS name that can
be constructed by simply adding zero or more labels to the left-hand side of
the name satisfies the name constraint" (4.2.1.10), comparing "a
case-insensitive exact match on a label-by-label basis" (7.2). -/
def DnsWithin (n c : List Nat) : Prop :=
  CiEq n c ∨ ∃ pre, Labels pre ∧ n.map foldCase = pre ++ [46] ++ c.map foldCase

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

/-- URI `s` has an authority component whose host `h` is a fully qualified
domain name (4.2.1.10: not absent, not an IP address). -/
def UriFqdnHost (s h : List Nat) : Prop :=
  ∃ sch a p q f, s = sch ++ [58, 47, 47] ++ a ++ p ++ q ++ f ∧ Scheme sch ∧
    Authority (fun x => x = h) a ∧ PathAbempty p ∧
    (q = [] ∨ ∃ q', q = 63 :: q' ∧ QueryOrFragment q') ∧
    (f = [] ∨ ∃ f', f = 35 :: f' ∧ QueryOrFragment f') ∧
    DnsSubdomain h ∧ ¬ IPv4address h

/-- iPAddress constraint `c` (an address, then a CIDR mask of the same
length, RFC 4632) is satisfied by address `n` of the same family: the two
agree on every bit the mask sets (4.2.1.10). -/
def IpWithin (n c : Bytes) : Prop :=
  (n.length = 4 ∨ n.length = 16) ∧ c.length = 2 * n.length ∧
  ∀ i, i < n.length →
    n.getD i 0 &&& c.getD (n.length + i) 0 = c.getD i 0 &&& c.getD (n.length + i) 0

/-- 7.1: "A distinguished name DN1 is within the subtree defined by the
distinguished name DN2 if DN1 contains at least as many RDNs as DN2, and DN1
and DN2 are a match when trailing RDNs in DN1 are ignored." -/
def DnWithin (M : NameMatching) (n c : DName) : Prop :=
  c.length ≤ n.length ∧ DnMatch M (n.take c.length) c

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

def GeneralSubtree.Unbounded (t : GeneralSubtree) : Prop := t.minimum = 0 ∧ t.maximum = none

/-- Name `g` lies in subtree `t`. -/
def SubtreeWithin (M : NameMatching) (g : GeneralName) (t : GeneralSubtree) : Prop :=
  (t.Unbounded ∧ Within M g t.base) ∨ (¬ t.Unbounded ∧ M.boundedWithin g t)

/-! #### Internationalized mail addresses (RFC 9549 2.2, RFC 9598 3, 5, 6)

RFC 9598 places an address whose local part is not ASCII in an
SmtpUTF8Mailbox otherName and "extend[s] rfc822Name name constraints to
SmtpUTF8Mailbox subjectAltNames"; RFC 9549 2.2 "allows name constraints to
apply to email addresses in rfc822Name and SmtpUTF8Mailbox". An application
follows that profile when it processes the SmtpUTF8Mailbox otherName at
`.constraint` (`Recognition.SmtpUtf8Aware`, RFC 9598 6's
"SmtpUTF8Mailbox-aware path validators"); otherwise RFC 5280 4.2.1.10 and
7.5 alone apply, with their particular-mailbox branch (`Rfc822Within`). -/

/-- id-on-SmtpUTF8Mailbox: "{ id-on 9 }" (RFC 9598 3), id-on being
id-pkix 8. -/
def oidSmtpUTF8Mailbox : Oid := idPkix [8, 9]

/-- The address an SmtpUTF8Mailbox otherName carries: "SmtpUTF8Mailbox ::=
UTF8String" (RFC 9598 3), its octets. -/
def GeneralName.smtpUtf8Mailbox? : GeneralName → Option Bytes
  | .otherName o (.prim t c) =>
    if o = oidSmtpUTF8Mailbox ∧ t = tU StrKind.utf8.tagNum then some c else none
  | _ => none

/-- The application follows RFC 9598 for mail name constraints. -/
def Recognition.SmtpUtf8Aware (R : Recognition) : Prop :=
  R.processesOtherName .constraint oidSmtpUTF8Mailbox = true

instance (R : Recognition) : Decidable R.SmtpUtf8Aware :=
  inferInstanceAs (Decidable (_ = true))

/-- The Internet mail address name `g` gives mail name constraints: every
rfc822Name, and an SmtpUTF8Mailbox when the application follows RFC 9598. -/
def Recognition.MailAddress (R : Recognition) (g : GeneralName) : Option (List Nat) :=
  match g with
  | .rfc822Name s => some s.codes
  | _ =>
    match g.smtpUtf8Mailbox? with
    | some c => if R.SmtpUtf8Aware then some c.codes else none
    | none => none

/-- The name form whose constraints apply to `g`: rfc822Name for a mail
address (RFC 9598 6), otherwise its own form (4.2.1.10). -/
def Recognition.ConstraintForm (R : Recognition) (g : GeneralName) : NameForm :=
  if (R.MailAddress g).isSome then .rfc822Name else g.form

/-- RFC 9598 6, step 2: "Strip the Local-part and "@" separator from each
rfc822Name and SmtpUTF8Mailbox, which leaves just the domain part." `d` is
what follows the last "@", or all of `s` when it has none. -/
def MailDomainPart (s d : List Nat) : Prop :=
  (∃ lp, s = lp ++ [64] ++ d ∧ 64 ∉ d) ∨ (64 ∉ s ∧ d = s)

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

/-- The application processes subtree `t`: its name form (4.2.1.10, at
`.constraint` in `Recognition`) and, when it has a minimum other than zero
or a maximum, those fields. -/
def Recognition.ProcessesSubtree (R : Recognition) (t : GeneralSubtree) : Prop :=
  R.ProcessesName .constraint t.base ∧ (t.Unbounded ∨ R.processesSubtreeBounds = true)

/-- The emailAddress attribute values in the subject (4.1.2.6). -/
def Parsed.SubjectEmail (q : Parsed) (c : Bytes) : Prop :=
  ∃ r ∈ q.tbs.subject, ∃ a ∈ r, a.type = oidEmailAddress ∧ a.value = Str.der ⟨.ia5, c⟩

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

/-- `q` holds a name of form `f` that name constraints apply to, for
application `R`: a name of that form, or a mail address whose rfc822Name
constraints apply (RFC 9598 6, `Recognition.ConstraintForm`). -/
def Parsed.HasConstrainedForm (R : Recognition) (q : Parsed) (f : NameForm) : Prop :=
  ∃ g, q.ConstrainedName g ∧ (g.form = f ∨ R.ConstraintForm g = f)

/-- 6.1: "A certificate is self-issued if the same DN appears in the subject
and issuer fields (the two DNs are the same if they match according to the
rules specified in Section 7.1)." -/
def Parsed.SelfIssued (M : NameMatching) (q : Parsed) : Prop := DnMatch M q.tbs.issuer q.tbs.subject

/-- 4.2.1.9: the path length limit counts non-self-issued intermediate
certificates after this CA, excluding the final certificate even when it
is itself a CA. `following` is the actual suffix of the path in order;
an empty suffix has no intermediate certificates. Absence of a limit
imposes no bound. -/
def PathLenAllows (M : NameMatching) (ca : Parsed) (following : List Parsed) : Prop :=
  ∀ n, ca.HasV (.basicConstraints true (some n)) →
    (¬ ca.keyUsagePresent ∨ ca.keyUsageBit bitKeyCertSign) →
      ((following.take (following.length - 1)).filter (fun q => ¬ q.SelfIssued M)).length ≤ n

/-- 4.2.1.14: a value n permits anyPolicy in the first n additional
non-self-issued certificates. Intermediate self-issued CA certificates
do not consume this allowance and are exempt from inhibition. `before`
is the path segment after the constraining CA and before `q`. -/
def InhibitAnyPolicyAllows (M : NameMatching) (ca : Parsed) (before : List Parsed)
    (q : Parsed) (final : Bool) : Prop :=
  (q.isCA ∧ q.SelfIssued M ∧ final = false) ∨
    ∀ n, ca.HasV (.inhibitAnyPolicy n) →
      (before.filter (fun p => ¬ p.SelfIssued M)).length < n

/-- 4.2.1.11: inhibitPolicyMapping counts additional certificates before
policy mappings cease to be permitted. This states the field's meaning
for a position in the path; the full policy-tree algorithm is section 6. -/
def PolicyMappingAllowed (ca : Parsed) (additionalBefore : Nat) : Prop :=
  ∀ req n, ca.HasV (.policyConstraints req (some n)) → additionalBefore < n

/-- 4.2.1.11: requireExplicitPolicy requires an acceptable policy for the
entire path once its allowance of additional certificates is exhausted.
Acceptability is a user requirement or equivalence through policy
mapping, not a discretionary permission to ignore the field. -/
def ExplicitPolicyRequired (ca : Parsed) (additionalCertificates : Nat) : Prop :=
  ∃ n inh, ca.HasV (.policyConstraints (some n) inh) ∧ n ≤ additionalCertificates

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
  specified name form is present");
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

/-- Certificate `q`, which follows CA certificate `ca` in a path, must be
rejected under `ca`'s name constraints. `final` says whether `q` is the
last certificate of the path: "Name constraints are not applied to
self-issued certificates (unless the certificate is the final certificate
in the path)" (4.2.1.10). -/
def NameConstraintsMustReject (R : Recognition) (M : NameMatching) (ca q : Parsed) (final : Bool) : Prop :=
  ¬ (q.SelfIssued M ∧ final = false) ∧
  ∃ crit pe ex, ca.Has crit (.nameConstraints pe ex) ∧ SubtreesMustReject R M crit pe ex q

/-- Otherwise `q` is acceptable under `ca`'s name constraints: "If no name of
the type is in the certificate, the certificate is acceptable" (4.2.1.10),
and every name it holds lies in the permitted subtrees of its form and in
no excluded subtree. -/
def NameConstraintsAllow (R : Recognition) (M : NameMatching) (ca q : Parsed) (final : Bool) : Prop :=
  ¬ NameConstraintsMustReject R M ca q final

/-! ### What a distribution point denotes (4.2.1.13, 4.2.1.15) -/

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
  /-- The distribution point name; empty when distributionPoint is absent
  (then the cRLIssuer names the directory entry where the CRL is located,
  an issuer fact, `IssuanceContext.crlIssuerIsDirectoryEntry`). -/
  names : List GeneralName
  /-- The reason codes (ReasonFlags bits 1 to 8) the CRL covers. -/
  reasons : Nat → Prop
  /-- The names of "the entity that signs and issues the CRL". -/
  crlIssuer : List GeneralName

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

/-- "The validity period for a certificate is the period of time from
notBefore through notAfter, inclusive" (4.1.2.5): the certificate is
within its validity period at time `t` (Greenwich Mean Time). -/
def Parsed.InValidityPeriod (p : Parsed) (t : DateTime) : Prop :=
  DateTime.Le p.tbs.validity.notBefore.dateTime t ∧ DateTime.Le t p.tbs.validity.notAfter.dateTime

/-- "To indicate that a certificate has no well-defined expiration date,
the notAfter SHOULD be assigned the GeneralizedTime value of
99991231235959Z" (4.1.2.5). -/
def Parsed.NoWellDefinedExpiration (p : Parsed) : Prop :=
  p.tbs.validity.notAfter = .gen ⟨9999, 12, 31, 23, 59, 59, []⟩

/-! ## Part 6. Parser and encoder contracts -/

inductive Rejection where
  /-- Not the DER encoding of a Certificate. -/
  | notDer
  /-- A recognized extension whose value is not the DER encoding of its type. -/
  | malformedExtension (oid : Oid)
  | mandatory (m : MandatoryReject)
  | rule (r : CertRule)
  | choice (c : Choice)
  deriving Repr

/-- The input is the encoding of the certificate `c`. -/
def Denotes (input : Bytes) (c : Certificate) : Prop := c.Syntax ∧ c.der.encode = input

/-- 4.2.2.1 and 4.2.2.2: applications supporting HTTP or FTP certificate
retrieval must accept individual DER certificates as a transfer format.
This decodes the transferred certificate; trust and profile acceptance
remain separate (`ParserSpec` and path validation). CMS support is a
SHOULD, so this contract does not require it. -/
def CertificateRetrievalSpec (supports : AccessTransport → Prop)
    (read : AccessTransport → Bytes → Option Certificate) : Prop :=
  ∀ transport, (transport = .http ∨ transport = .ftp) → supports transport →
    ∀ c, c.Syntax → read transport c.der.encode = some c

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

/-- "example.com", "user", "other.example" and the UTF-8 octets of
"δοκιμή". -/
def hostCodes : List Nat := [101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109]
def userCodes : List Nat := [117, 115, 101, 114]
def otherCodes : List Nat := [111, 116, 104, 101, 114, 46, 101, 120, 97, 109, 112, 108, 101]
def greekCodes : List Nat := [206, 180, 206, 191, 206, 186, 206, 185, 206, 188, 206, 174]

def bytesOf (l : List Nat) : Bytes := l.map UInt8.ofNat

def host : Bytes := bytesOf hostCodes
def asciiInside : Bytes := bytesOf (userCodes ++ [64] ++ hostCodes)
def utf8Inside : Bytes := bytesOf (greekCodes ++ [64] ++ hostCodes)
def asciiOutside : Bytes := bytesOf (userCodes ++ [64] ++ otherCodes)
def utf8Outside : Bytes := bytesOf (greekCodes ++ [64] ++ otherCodes)

theorem codes_bytesOf (l : List Nat) (small : ∀ c ∈ l, c < 256) : (bytesOf l).codes = l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [bytesOf, Bytes.codes, List.map_cons, List.map_map] at ih ⊢
    rw [ih (fun x hx => small x (List.mem_cons_of_mem _ hx))]
    simp [Nat.mod_eq_of_lt (small c (List.mem_cons_self ..))]

def smtp (b : Bytes) : GeneralName :=
  .otherName oidSmtpUTF8Mailbox (.prim (tU StrKind.utf8.tagNum) b)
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

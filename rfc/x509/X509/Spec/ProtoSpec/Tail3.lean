import X509.Spec.ProtoSpec.Tail2
import X509.Spec.ProtoSpec.CertRuleQuotes1
import X509.Spec.ProtoSpec.CertRuleQuotes2

section

namespace X509Spec

open Classical

noncomputable section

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
  /-- 4.2.1.4 as replaced by RFC 6818 section 3 (RFC 6818 "Updates: 5280"),
  quoted below: conforming CAs must not encode explicitText as IA5String.
  The RFC 5280 text it replaces forbade VisibleString and BMPString instead;
  RFC 6818 makes both "acceptable but less preferred alternatives". -/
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
  /-- 4.2.2.1, 4.2.2.2: for id-ad-caIssuers and id-ad-caRepository, an LDAP
  URI accessLocation (an RFC 4516 URL), by RFC 5280 4.2.2.1, "MUST include a <dn> field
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
  /-- RFC 9598 3, 5: an SmtpUTF8Mailbox holds an address whose Local-part
  has a non-ASCII character; with an ASCII Local-part the address is an
  rfc822Name. -/
  | smtpUtf8MailboxAsciiLocalPart
  /-- RFC 9598 3: the UTF8String of an SmtpUTF8Mailbox has no Byte Order
  Mark. -/
  | smtpUtf8MailboxByteOrderMark
  /-- RFC 9598 3: the domain labels of an SmtpUTF8Mailbox are A-labels or
  NR-LDH labels in lowercase letters, so its domain part is ASCII without
  uppercase letters. -/
  | smtpUtf8MailboxDomainForm
  /-- RFC 9598 6: a CA certificate's email address name constraints use
  rfc822Name only, never an SmtpUTF8Mailbox. -/
  | smtpUtf8MailboxConstraint
  deriving DecidableEq, Repr


end

end X509Spec

end

import X509.Spec.ProtoSpec
import X509.Spec.ProtoSpec.Tail10

section

/-!
# X.509: the SHOULD, SHOULD NOT and RECOMMENDED rules of section 4

The MUST and MUST NOT rules of RFC 5280 sections 4.1 and 4.2 are
`X509Spec.Conforming`, `X509Spec.EncoderSpec` and `X509Spec.ParserSpec`
(`X509ProtoSpec`); the MAY rules are the forms those permit. This file
states the rules sections 4.1 and 4.2 give at the levels SHOULD, SHOULD
NOT, RECOMMENDED and "RECOMMENDS" (RFC 2119), each with the RFC's text
copied above it. None of them is a conjunct of `Conforming` or
`ParserSpec`: a CA or an application that breaks one still conforms (RFC
2119 section 3: "there may exist valid reasons in particular circumstances
to ignore a particular item, but the full implications must be understood
and carefully weighed before choosing a different course"). An
implementation states which of them it takes.

Some rules speak of what the certificate does not record: why the CA
issues it, how it made a key identifier, which organization it certifies,
what an HTTP server sends. Those are `ShouldContext` facts, which describe
the actual world as `IssuanceContext` does.

| RFC section | Rule | Definition |
| --- | --- | --- |
| 5280 4.1.2.1 | Version 2 with only unique identifiers, version 1 with only basic fields | `ShouldRule.versionNotPreferred` |
| 5280 4.1.2.1, 4.1.2.2, 4.1.2.4, 4.1.2.6, 4.1.2.8, 4.2.1.4 | Accept any version, non-positive serial numbers, unique identifiers, the SHOULD and other attribute types, TeletexString, BMPString and UniversalString, explicitText over 200 characters | `ParserRecommended`, `recommendedAcceptRules`, `recommendedAcceptChoices`, `shouldReceiveAttributeTypes` |
| 5280 4.1.2.5 | 99991231235959Z for no well-defined expiration | `ShouldContext.noWellDefinedExpiration`, `ShouldRule.noExpirationValue` |
| 5280 4.1.2.6 (c) | No TeletexString, BMPString or UniversalString in the subject of a new subject | `ShouldRule.subjectLegacyEncoding` |
| 5280 4.1.2.8 | Names not reused for different entities | `ShouldRule.nameReused` |
| 5280 4.2, 4.2.1.1, 4.2.1.10, 4.2.1.11, 4.2.1.13 | Recognize the key identifiers, policy mappings and CRL distribution points; process inhibitPolicyMapping and rfc822Name, URI, dNSName and iPAddress name constraints | `RecognitionRecommended` |
| 5280 4.2.1.1, 4.2.1.2 | Key identifiers derived from the key or unique; previously established identifiers kept; the methods of 4.2.1.2 recommended | `ShouldContext.derivedFromKey`, `ShouldContext.uniqueValueMethod`, `ShouldContext.recommendedMethod`, `ShouldContext.establishedKeyId`, `ShouldRule.authorityKeyIdNotDerived`, `ShouldRule.caSubjectKeyIdNotDerived`, `ShouldRule.endEntitySubjectKeyIdNotDerived`, `ShouldRule.keyIdNotEstablished`, `ShouldRule.keyIdMethodNotRecommended` |
| 5280 4.2.1.2 | Subject key identifier in end entity certificates | `ShouldRule.endEntityWithoutSubjectKeyId` |
| 5280 4.2.1.3 | Key usage critical; no digitalSignature or nonRepudiation for a key only for certificate and CRL signatures | `ShouldRule.keyUsageNotCritical`, `ShouldContext.onlyCertificateAndCrlSignatures`, `ShouldRule.signatureBitsOnSigningOnlyKey` |
| 5280 4.2.1.4 | Policy information terms only an OID; user notices only in end entity certificates and CA certificates for other organizations; no noticeRef | `ShouldRule.policyQualifiersPresent`, `ShouldContext.issuedToOtherOrganization`, `ShouldRule.userNoticeInCaWithinOrganization`, `ShouldRule.noticeRefUsed` |
| 5280 4.2.1.4 as replaced by RFC 6818 3 | explicitText in UTF8String, without control characters, in Normalization Form C | `ShouldRule.explicitTextNotUtf8`, `ShouldRule.explicitTextControl`, `ShouldRule.explicitTextNotNfc` |
| 5280 4.2.1.4 | Display the noticeRef text when it can be located, otherwise explicitText | `NoticeDisplayRecommended` |
| 5280 4.2.1.5 | issuerDomainPolicy also asserted; policy mappings critical | `ShouldRule.issuerDomainPolicyNotAsserted`, `ShouldRule.policyMappingsNotCritical` |
| 5280 4.2.1.6, 4.2.1.7 | subjectAltName non-critical with a non-empty subject; issuerAltName non-critical | `ShouldRule.subjectAltNameCritical`, `ShouldRule.issuerAltNameCritical` |
| 5280 4.2.1.10 | No name constraints on x400Address, ediPartyName or registeredID | `ShouldRule.discouragedConstraintForm` |
| 5280 4.2.1.12 | Extended key usage with anyExtendedKeyUsage non-critical | `ShouldRule.extKeyUsageCriticalWithAny` |
| 5280 4.2.1.13, 4.2.1.15 | CRL distribution points non-critical and supported by CAs; application/pkix-crl over HTTP; LDAP host; an LDAP or HTTP URI; no nameRelativeToCRLIssuer; no segmenting by reason code | `ShouldRule.crlDistributionPointsCritical`, `ShouldRule.crlDistributionPointsUnsupported`, `ShouldContext.httpMediaType`, `ShouldRule.crlMediaType`, `ShouldRule.crlLdapWithoutHost`, `ShouldRule.distributionPointWithoutLdapOrHttp`, `ShouldRule.relativeCrlName`, `ShouldRule.crlSegmentedByReason` |
| 5280 4.2.2.1, 4.2.2.2 | LDAP locations are URIs with a host; media types and FTP file suffixes; an HTTP or LDAP URI for caIssuers and caRepository; accept certs-only CMS | `ShouldRule.accessLdapNotUri`, `ShouldRule.accessLdapWithoutHost`, `ShouldRule.accessMediaType`, `ShouldRule.accessFtpSuffix`, `ShouldRule.caIssuersWithoutHttpOrLdap`, `ShouldRule.caRepositoryWithoutHttpOrLdap`, `CmsRetrievalRecommended` |
| all of the above, issuer side | A conforming certificate that breaks none of them | `IssuerRecommended` |

Section 6.1's RECOMMENDS ("this profile RECOMMENDS against including such
checks") is met by the path relation itself: `X509Spec.Path.certificateOk`
applies only the mandatory rejections (`Parsed.Must`), not the profile
rules (`Parsed.Violates`).

Two things these rules need are not in any file: Normalization Form C of
UAX #15 (October 2006), the [NFC] of RFC 5280 and RFC 6818 (`Charsets` has
the Unicode 3.2 data and Form KC), and the certs-only CMS message of RFC
2797. `ShouldRule.explicitTextNotNfc` and `CmsRetrievalRecommended` take
them as parameters.
-/

namespace X509Spec.Recommended

open Classical
noncomputable section

/- No RFC rule: the character codes of an ASCII string literal -/
def codesOf (s : String) : List Nat := s.toList.map Char.toNat

/- No RFC rule: the URI uses the HTTP scheme (scheme names are case-insensitive, RFC 3986 3.1) -/
def HttpUri (s : Bytes) : Prop := ∃ sch rest, s.codes = sch ++ 58 :: rest ∧ CiEq sch (codesOf "http")

/- No RFC rule: the URI uses the FTP scheme (scheme names are case-insensitive, RFC 3986 3.1) -/
def FtpUri (s : Bytes) : Prop := ∃ sch rest, s.codes = sch ++ 58 :: rest ∧ CiEq sch (codesOf "ftp")

/- RFC text (verbatim):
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
-/
/-- An LDAP URL with a <host>: after "ldap://" comes the host, not the
"/" of the <dn> part and not the end of the URL (RFC 4516 2, `LdapUrl`). -/
def LdapHasHost (s : Bytes) : Prop :=
  ∃ sch c rest, s.codes = sch ++ [58, 47, 47] ++ c :: rest ∧ CiEq sch (codesOf "ldap") ∧ c ≠ 47

/- No RFC rule: the URI ends with the given file name suffix -/
def EndsWith (s : Bytes) (suffix : String) : Prop := ∃ pre, s.codes = pre ++ codesOf suffix

/- No RFC rule: an access description of id-ad-caIssuers or id-ad-caRepository, as the MUST rules of 4.2.2.1 and 4.2.2.2 select them in `Parsed.ViolatesIssuance` -/
def CaAccess (p : Parsed) (a : AccessDescription) : Prop :=
  ∃ ads, (p.HasV (.authorityInfoAccess ads) ∨ p.HasV (.subjectInfoAccess ads)) ∧ a ∈ ads ∧
    (a.accessMethod = oidAdCaIssuers ∨ a.accessMethod = oidAdCaRepository)

/-! ## Facts the SHOULD rules need -/

/- No RFC rule: issuance facts only the SHOULD rules use; each field has its RFC text -/
/-- Facts about issuance that the certificate does not record and that only
the SHOULD rules use. Like `IssuanceContext`, they describe the actual
world. -/
structure ShouldContext where
  /- RFC text (verbatim):
RFC 5280 4.1.2.5:
   To indicate that a certificate has no well-defined expiration date,
   the notAfter SHOULD be assigned the GeneralizedTime value of
   99991231235959Z.
-/
  /-- The issuer means the certificate to have no well-defined expiration
  date (4.1.2.5). -/
  noWellDefinedExpiration : Bool
  /- RFC text (verbatim):
RFC 5280 4.2.1.1:
   The value of the keyIdentifier field SHOULD be derived from the
   public key used to verify the certificate's signature or a method
   that generates unique values.  Two common methods for generating key
   identifiers from the public key are described in Section 4.2.1.2.
   Where a key identifier has not been previously established, this
   specification RECOMMENDS use of one of these methods for generating
   keyIdentifiers or use of a similar method that uses a different hash
   algorithm.  Where a key identifier has been previously established,
   the CA SHOULD use the previously established identifier.

RFC 5280 4.2.1.2:
   For CA certificates, subject key identifiers SHOULD be derived from
   the public key or a method that generates unique values.  Two common
   methods for generating key identifiers from the public key are:

RFC 5280 4.2.1.2:
   For end entity certificates, subject key identifiers SHOULD be
   derived from the public key.  Two common methods for generating key
   identifiers from the public key are identified above.
-/
  /-- Key identifier `k` was derived from public key `spki` (4.2.1.1,
  4.2.1.2). -/
  derivedFromKey : Bytes → SubjectPublicKeyInfo → Prop
  /- RFC text (verbatim):
RFC 5280 4.2.1.1:
   The value of the keyIdentifier field SHOULD be derived from the
   public key used to verify the certificate's signature or a method
   that generates unique values.  Two common methods for generating key
   identifiers from the public key are described in Section 4.2.1.2.
   Where a key identifier has not been previously established, this
   specification RECOMMENDS use of one of these methods for generating
   keyIdentifiers or use of a similar method that uses a different hash
   algorithm.  Where a key identifier has been previously established,
   the CA SHOULD use the previously established identifier.

RFC 5280 4.2.1.2:
   For CA certificates, subject key identifiers SHOULD be derived from
   the public key or a method that generates unique values.  Two common
   methods for generating key identifiers from the public key are:

RFC 5280 4.2.1.2:
   Other methods of generating unique numbers are also acceptable.
-/
  /-- Key identifier `k` was generated by a method that generates unique
  values (4.2.1.1, 4.2.1.2). -/
  uniqueValueMethod : Bytes → Prop
  /- RFC text (verbatim):
RFC 5280 4.2.1.1:
   The value of the keyIdentifier field SHOULD be derived from the
   public key used to verify the certificate's signature or a method
   that generates unique values.  Two common methods for generating key
   identifiers from the public key are described in Section 4.2.1.2.
   Where a key identifier has not been previously established, this
   specification RECOMMENDS use of one of these methods for generating
   keyIdentifiers or use of a similar method that uses a different hash
   algorithm.  Where a key identifier has been previously established,
   the CA SHOULD use the previously established identifier.

RFC 5280 4.2.1.2:
   For CA certificates, subject key identifiers SHOULD be derived from
   the public key or a method that generates unique values.  Two common
   methods for generating key identifiers from the public key are:

RFC 5280 4.2.1.2:
      (1) The keyIdentifier is composed of the 160-bit SHA-1 hash of the
           value of the BIT STRING subjectPublicKey (excluding the tag,
           length, and number of unused bits).

RFC 5280 4.2.1.2:
      (2) The keyIdentifier is composed of a four-bit type field with
           the value 0100 followed by the least significant 60 bits of
           the SHA-1 hash of the value of the BIT STRING
           subjectPublicKey (excluding the tag, length, and number of
           unused bits).

RFC 5280 4.2.1.2:
   Where a key identifier has not been previously established, this
   specification RECOMMENDS use of one of these methods for generating
   keyIdentifiers or use of a similar method that uses a different hash
   algorithm.  Where a key identifier has been previously established,
   the CA SHOULD use the previously established identifier.
-/
  /-- Key identifier `k` was generated from `spki` by method (1) or (2) of
  4.2.1.2 or by "a similar method that uses a different hash algorithm".
  Their SHA-1 is not stated here; the method is a fact of the CA's
  issuance. -/
  recommendedMethod : Bytes → SubjectPublicKeyInfo → Prop
  /- RFC text (verbatim):
RFC 5280 4.2.1.2:
      (1) The keyIdentifier is composed of the 160-bit SHA-1 hash of the
           value of the BIT STRING subjectPublicKey (excluding the tag,
           length, and number of unused bits).

RFC 5280 4.2.1.2:
      (2) The keyIdentifier is composed of a four-bit type field with
           the value 0100 followed by the least significant 60 bits of
           the SHA-1 hash of the value of the BIT STRING
           subjectPublicKey (excluding the tag, length, and number of
           unused bits).
-/
  /-- Those methods derive the identifier "from the public key". -/
  recommendedDerived : ∀ k spki, recommendedMethod k spki → derivedFromKey k spki
  /- RFC text (verbatim):
RFC 5280 4.2.1.1:
   The value of the keyIdentifier field SHOULD be derived from the
   public key used to verify the certificate's signature or a method
   that generates unique values.  Two common methods for generating key
   identifiers from the public key are described in Section 4.2.1.2.
   Where a key identifier has not been previously established, this
   specification RECOMMENDS use of one of these methods for generating
   keyIdentifiers or use of a similar method that uses a different hash
   algorithm.  Where a key identifier has been previously established,
   the CA SHOULD use the previously established identifier.

RFC 5280 4.2.1.2:
   Where a key identifier has not been previously established, this
   specification RECOMMENDS use of one of these methods for generating
   keyIdentifiers or use of a similar method that uses a different hash
   algorithm.  Where a key identifier has been previously established,
   the CA SHOULD use the previously established identifier.
-/
  /-- The key identifier previously established for a public key, if any
  (4.2.1.1, 4.2.1.2). -/
  establishedKeyId : SubjectPublicKeyInfo → Option Bytes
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
  /-- The subject public key is only to be used for verifying signatures on
  certificates and/or CRLs (4.2.1.3). -/
  onlyCertificateAndCrlSignatures : Bool
  /- RFC text (verbatim):
RFC 5280 4.2.1.4:
   User notice is intended for display to a relying party when a
   certificate is used.  Only user notices returned as a result of path
   validation are intended for display to the user.  If a notice is
   duplicated, only one copy need be displayed.  To prevent such
   duplication, this qualifier SHOULD only be present in end entity
   certificates and CA certificates issued to other organizations.
-/
  /-- The certificate is issued to another organization (4.2.1.4). -/
  issuedToOtherOrganization : Bool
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
   HTTP server implementations accessed via the URI SHOULD specify the
   media type application/pkix-cert [RFC2585] in the content-type header
   field of the response for a single DER encoded certificate and SHOULD
   specify the media type application/pkcs7-mime [RFC2797] in the
   content-type header field of the response for "certs-only" CMS
   messages.  For FTP, the name of a file that contains a single DER
   encoded certificate SHOULD have a suffix of ".cer" [RFC2585] and the
   name of a file that contains a "certs-only" CMS message SHOULD have a
   suffix of ".p7c" [RFC2797].  Consuming clients may use the media type
   or file extension as a hint to the content, but should not depend
   solely on the presence of the correct media type or file extension in
   the server response.

RFC 5280 4.2.2.2:
   HTTP server implementations accessed via the URI SHOULD specify the
   media type application/pkix-cert [RFC2585] in the content-type header
   field of the response for a single DER encoded certificate and SHOULD
   specify the media type application/pkcs7-mime [RFC2797] in the
   content-type header field of the response for "certs-only" CMS
   messages.  For FTP, the name of a file that contains a single DER
   encoded certificate SHOULD have a suffix of ".cer" [RFC2585] and the
   name of a file that contains a "certs-only" CMS message SHOULD have a
   suffix of ".p7c" [RFC2797].  Consuming clients may use the media type
   or file extension as a hint to the content, but should not depend
   solely on the presence of the correct media type or file extension in
   the server response.
-/
  /-- The media type (type "/" subtype, without parameters) that the HTTP
  server at a URI gives in the content-type header field of its response;
  `none` when it gives none (4.2.1.13, 4.2.2.1, 4.2.2.2). -/
  httpMediaType : Bytes → Option (List Nat)

end

end X509Spec.Recommended

end

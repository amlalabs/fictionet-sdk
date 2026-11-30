import X509.Spec.ProtoSpec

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

/-! ## The rules on the issuer side -/

/- No RFC rule: the list of section 4 SHOULD rules; each constructor has its RFC text -/
/-- The SHOULD, SHOULD NOT and RECOMMENDED rules of sections 4.1 and 4.2
for a CA and for the servers its certificates name. -/
inductive ShouldRule where
  /- RFC text (verbatim):
RFC 5280 4.1.2.1:
   This field describes the version of the encoded certificate.  When
   extensions are used, as expected in this profile, version MUST be 3
   (value is 2).  If no extensions are present, but a UniqueIdentifier
   is present, the version SHOULD be 2 (value is 1); however, the
   version MAY be 3.  If only basic fields are present, the version
   SHOULD be 1 (the value is omitted from the certificate as the default
   value); however, the version MAY be 2 or 3.
-/
  /-- 4.1.2.1: with unique identifiers but no extensions the version
  "SHOULD be 2"; with only basic fields it "SHOULD be 1". The MAY that
  follows each ("the version MAY be 3", "MAY be 2 or 3") says the other
  values are permitted; this rule is the recommended value. -/
  | versionNotPreferred
  /- RFC text (verbatim):
RFC 5280 4.1.2.5:
   To indicate that a certificate has no well-defined expiration date,
   the notAfter SHOULD be assigned the GeneralizedTime value of
   99991231235959Z.
-/
  /-- 4.1.2.5: notAfter is 99991231235959Z for a certificate with no
  well-defined expiration date. -/
  | noExpirationValue
  /- RFC text (verbatim):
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
-/
  /-- 4.1.2.6 (c): TeletexString, BMPString and UniversalString "SHOULD NOT
  be used for certificates for new subjects", and "MAY be used in
  certificates where the name was previously established"
  (`IssuanceContext.SubjectLegacyAttribute`). -/
  | subjectLegacyEncoding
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
  /-- 4.1.2.8: "This profile RECOMMENDS that names not be reused for
  different entities": no certificate of any issuer gives the same subject
  name to a different entity. For one issuer this is the MUST
  `IssuanceRule.subjectNameReused`. -/
  | nameReused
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
-/
  /-- 4.2.1.1: the authority keyIdentifier is derived from the public key
  that verifies the certificate's signature, or comes from a method that
  generates unique values. -/
  | authorityKeyIdNotDerived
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
  /-- 4.2.1.1, 4.2.1.2: "Where a key identifier has been previously
  established, the CA SHOULD use the previously established identifier." -/
  | keyIdNotEstablished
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
  /-- 4.2.1.1, 4.2.1.2: where no key identifier was previously
  established, one of the methods of 4.2.1.2 or a similar method with a
  different hash is RECOMMENDED. -/
  | keyIdMethodNotRecommended
  /- RFC text (verbatim):
RFC 5280 4.2.1.2:
   For CA certificates, subject key identifiers SHOULD be derived from
   the public key or a method that generates unique values.  Two common
   methods for generating key identifiers from the public key are:
-/
  /-- 4.2.1.2: a CA certificate's subject key identifier is derived from
  the public key or comes from a method that generates unique values. -/
  | caSubjectKeyIdNotDerived
  /- RFC text (verbatim):
RFC 5280 4.2.1.2:
   For end entity certificates, the subject key identifier extension
   provides a means for identifying certificates containing the
   particular public key used in an application.  Where an end entity
   has obtained multiple certificates, especially from multiple CAs, the
   subject key identifier provides a means to quickly identify the set
   of certificates containing a particular public key.  To assist
   applications in identifying the appropriate end entity certificate,
   this extension SHOULD be included in all end entity certificates.
-/
  /-- 4.2.1.2: the subject key identifier extension "SHOULD be included in
  all end entity certificates" (certificates without cA TRUE). -/
  | endEntityWithoutSubjectKeyId
  /- RFC text (verbatim):
RFC 5280 4.2.1.2:
   For end entity certificates, subject key identifiers SHOULD be
   derived from the public key.  Two common methods for generating key
   identifiers from the public key are identified above.
-/
  /-- 4.2.1.2: an end entity certificate's subject key identifier is
  derived from the public key. -/
  | endEntitySubjectKeyIdNotDerived
  /- RFC text (verbatim):
RFC 5280 4.2.1.3:
   Conforming CAs MUST include this extension in certificates that
   contain public keys that are used to validate digital signatures on
   other public key certificates or CRLs.  When present, conforming CAs
   SHOULD mark this extension as critical.
-/
  /-- 4.2.1.3: "When present, conforming CAs SHOULD mark this extension as
  critical." -/
  | keyUsageNotCritical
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
  /-- 4.2.1.3: for a key only for certificate and CRL signatures, the
  digitalSignature and nonRepudiation bits "SHOULD NOT be set". -/
  | signatureBitsOnSigningOnlyKey
  /- RFC text (verbatim):
RFC 5280 4.2.1.4:
   To promote interoperability, this profile RECOMMENDS that policy
   information terms consist of only an OID.  Where an OID alone is
   insufficient, this profile strongly recommends that the use of
   qualifiers be limited to those identified in this section.  When
   qualifiers are used with the special policy anyPolicy, they MUST be
   limited to the qualifiers identified in this section.  Only those
   qualifiers returned as a result of path validation are considered.
-/
  /-- 4.2.1.4: "this profile RECOMMENDS that policy information terms
  consist of only an OID". -/
  | policyQualifiersPresent
  /- RFC text (verbatim):
RFC 5280 4.2.1.4:
   User notice is intended for display to a relying party when a
   certificate is used.  Only user notices returned as a result of path
   validation are intended for display to the user.  If a notice is
   duplicated, only one copy need be displayed.  To prevent such
   duplication, this qualifier SHOULD only be present in end entity
   certificates and CA certificates issued to other organizations.
-/
  /-- 4.2.1.4: the user notice qualifier "SHOULD only be present in end
  entity certificates and CA certificates issued to other organizations". -/
  | userNoticeInCaWithinOrganization
  /- RFC text (verbatim):
RFC 5280 4.2.1.4:
   The user notice has two optional fields: the noticeRef field and the
   explicitText field.  Conforming CAs SHOULD NOT use the noticeRef
   option.
-/
  /-- 4.2.1.4: "Conforming CAs SHOULD NOT use the noticeRef option." -/
  | noticeRefUsed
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
  /-- 4.2.1.4 as replaced by RFC 6818 section 3, quoted below: conforming CAs
  should use the UTF8String encoding for explicitText; VisibleString and
  BMPString are acceptable but less preferred alternatives. IA5String is
  the MUST NOT `CertRule.explicitTextEncoding`. -/
  | explicitTextNotUtf8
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
  /-- 4.2.1.4 as replaced by RFC 6818 section 3, quoted below: the
  explicitText string should not include any control characters (U+0000 to
  U+001F and U+007F to U+009F). -/
  | explicitTextControl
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
  /-- 4.2.1.4 as replaced by RFC 6818 section 3: "When the UTF8String or
  BMPString encoding is used, all character sequences SHOULD be normalized
  according to Unicode normalization form C (NFC) [NFC]." -/
  | explicitTextNotNfc
  /- RFC text (verbatim):
RFC 5280 4.2.1.5:
   Each issuerDomainPolicy named in the policy mappings extension SHOULD
   also be asserted in a certificate policies extension in the same
   certificate.  Policies MUST NOT be mapped either to or from the
   special value anyPolicy (Section 4.2.1.4).
-/
  /-- 4.2.1.5: "Each issuerDomainPolicy named in the policy mappings
  extension SHOULD also be asserted in a certificate policies extension in
  the same certificate." -/
  | issuerDomainPolicyNotAsserted
  /- RFC text (verbatim):
RFC 5280 4.2.1.5:
   This extension MAY be supported by CAs and/or applications.
   Conforming CAs SHOULD mark this extension as critical.
-/
  /-- 4.2.1.5: "Conforming CAs SHOULD mark this extension as critical." -/
  | policyMappingsNotCritical
  /- RFC text (verbatim):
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
  /-- 4.2.1.6: with a non-empty subject DN, "conforming CAs SHOULD mark the
  subjectAltName extension as non-critical". -/
  | subjectAltNameCritical
  /- RFC text (verbatim):
RFC 5280 4.2.1.7:
   As with Section 4.2.1.6, this extension is used to associate Internet
   style identities with the certificate issuer.  Issuer alternative
   name MUST be encoded as in 4.2.1.6.  Issuer alternative names are not
   processed as part of the certification path validation algorithm in
   Section 6.  (That is, issuer alternative names are not used in name
   chaining and name constraints are not enforced.)
-/
  /-- 4.2.1.7: "Where present, conforming CAs SHOULD mark this extension as
  non-critical." -/
  | issuerAltNameCritical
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
  /-- 4.2.1.10: CAs "SHOULD NOT impose name constraints on the x400Address,
  ediPartyName, or registeredID name forms". -/
  | discouragedConstraintForm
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
-/
  /-- 4.2.1.12: "Conforming CAs SHOULD NOT mark this extension as critical
  if the anyExtendedKeyUsage KeyPurposeId is present." -/
  | extKeyUsageCriticalWithAny
  /- RFC text (verbatim):
RFC 5280 4.2.1.13:
   The CRL distribution points extension identifies how CRL information
   is obtained.  The extension SHOULD be non-critical, but this profile
   RECOMMENDS support for this extension by CAs and applications.
   Further discussion of CRL management is contained in Section 5.

RFC 5280 4.2.1.15:
   The same syntax is used for this extension and the
   cRLDistributionPoints extension, and is described in Section
   4.2.1.13.  The same conventions apply to both extensions.
-/
  /-- 4.2.1.13, 4.2.1.15: cRLDistributionPoints "SHOULD be non-critical". -/
  | crlDistributionPointsCritical
  /- RFC text (verbatim):
RFC 5280 4.2.1.13:
   The CRL distribution points extension identifies how CRL information
   is obtained.  The extension SHOULD be non-critical, but this profile
   RECOMMENDS support for this extension by CAs and applications.
   Further discussion of CRL management is contained in Section 5.
-/
  /-- 4.2.1.13: "this profile RECOMMENDS support for this extension by CAs
  and applications": the CA supports it. -/
  | crlDistributionPointsUnsupported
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
-/
  /-- 4.2.1.13, 4.2.1.15: the HTTP server at a distribution point URI gives
  the media type application/pkix-crl. -/
  | crlMediaType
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
-/
  /-- 4.2.1.13, 4.2.1.15: an LDAP distribution point URI "SHOULD include a
  <host>". -/
  | crlLdapWithoutHost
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
-/
  /-- 4.2.1.13, 4.2.1.15: "When present, DistributionPointName SHOULD
  include at least one LDAP or HTTP URI." -/
  | distributionPointWithoutLdapOrHttp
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
-/
  /-- 4.2.1.13, 4.2.1.15: "Conforming CAs SHOULD NOT use
  nameRelativeToCRLIssuer to specify distribution point names." -/
  | relativeCrlName
  /- RFC text (verbatim):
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
  /-- 4.2.1.13, 4.2.1.15: "This profile RECOMMENDS against segmenting CRLs
  by reason code": a distribution point whose reasons field leaves out a
  reason names a CRL segmented by reason. -/
  | crlSegmentedByReason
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
-/
  /-- 4.2.2.1, 4.2.2.2: for id-ad-caIssuers and id-ad-caRepository, "Where
  the information is available via LDAP, the accessLocation SHOULD be a
  uniformResourceIdentifier." -/
  | accessLdapNotUri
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
-/
  /-- 4.2.2.1, 4.2.2.2: the LDAP URI "SHOULD include a <host>". -/
  | accessLdapWithoutHost
  /- RFC text (verbatim):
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
  /-- 4.2.2.1, 4.2.2.2: the HTTP server gives application/pkix-cert for a
  single DER encoded certificate and application/pkcs7-mime for a
  "certs-only" CMS message. -/
  | accessMediaType
  /- RFC text (verbatim):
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
  /-- 4.2.2.1, 4.2.2.2: over FTP, a file with a single DER encoded
  certificate has the suffix ".cer", and one with a "certs-only" CMS
  message the suffix ".p7c". -/
  | accessFtpSuffix
  /- RFC text (verbatim):
RFC 5280 4.2.2.1:
   An authorityInfoAccess extension may include multiple instances of
   the id-ad-caIssuers accessMethod.  The different instances may
   specify different methods for accessing the same information or may
   point to different information.  When the id-ad-caIssuers
   accessMethod is used, at least one instance SHOULD specify an
   accessLocation that is an HTTP [RFC2616] or LDAP [RFC4516] URI.
-/
  /-- 4.2.2.1: "When the id-ad-caIssuers accessMethod is used, at least one
  instance SHOULD specify an accessLocation that is an HTTP [RFC2616] or
  LDAP [RFC4516] URI." -/
  | caIssuersWithoutHttpOrLdap
  /- RFC text (verbatim):
RFC 5280 4.2.2.2:
   A subjectInfoAccess extension may include multiple instances of the
   id-ad-caRepository accessMethod.  The different instances may specify
   different methods for accessing the same information or may point to
   different information.  When the id-ad-caRepository accessMethod is
   used, at least one instance SHOULD specify an accessLocation that is
   an HTTP [RFC2616] or LDAP [RFC4516] URI.
-/
  /-- 4.2.2.2: the same for id-ad-caRepository. -/
  | caRepositoryWithoutHttpOrLdap
  deriving DecidableEq, Repr

/- No RFC rule: when a certificate departs from a ShouldRule; the text is on each constructor -/
/-- Certificate `p`, issued in context `ctx` with facts `s`, departs from
rule `r`. `nfc` is Normalization Form C of UAX #15 (October 2006), the [NFC]
of RFC 5280 and RFC 6818, which no file states. -/
def BreaksShould (ctx : IssuanceContext) (s : ShouldContext) (nfc : List Nat → List Nat)
    (p : Parsed) : ShouldRule → Prop
  | .versionNotPreferred =>
    p.tbs.extensions = none ∧
      (((p.tbs.issuerUniqueID.isSome ∨ p.tbs.subjectUniqueID.isSome) ∧ p.tbs.version ≠ 1) ∨
       (p.tbs.issuerUniqueID = none ∧ p.tbs.subjectUniqueID = none ∧ p.tbs.version ≠ 0))
  | .noExpirationValue => s.noWellDefinedExpiration = true ∧ ¬ p.NoWellDefinedExpiration
  | .subjectLegacyEncoding =>
    ∃ (a : ATV) (str : Str), (directoryStringBound a.type).isSome ∧ a.value = str.der ∧
      str.kind ≠ .printable ∧ str.kind ≠ .utf8 ∧ (∃ r ∈ p.tbs.subject, a ∈ r) ∧
      ¬ ctx.SubjectLegacyAttribute a
  | .nameReused =>
    ∃ c n m, ctx.certificates c ∧ c.subject ≠ ctx.current.subject ∧ p.SubjectDirectoryName n ∧
      c.parsed.SubjectDirectoryName m ∧ DnMatch ctx.matching n m
  | .authorityKeyIdNotDerived =>
    ∃ k i sn, p.HasV (.authorityKeyIdentifier (some k) i sn) ∧
      ¬ (s.derivedFromKey k ctx.current.signingKey ∨ s.uniqueValueMethod k)
  | .keyIdNotEstablished =>
    (∃ k i sn e, p.HasV (.authorityKeyIdentifier (some k) i sn) ∧
      s.establishedKeyId ctx.current.signingKey = some e ∧ k ≠ e) ∨
    (∃ k e, p.HasV (.subjectKeyIdentifier k) ∧
      s.establishedKeyId p.tbs.subjectPublicKeyInfo = some e ∧ k ≠ e)
  | .keyIdMethodNotRecommended =>
    (∃ k i sn, p.HasV (.authorityKeyIdentifier (some k) i sn) ∧
      s.establishedKeyId ctx.current.signingKey = none ∧
      ¬ s.recommendedMethod k ctx.current.signingKey) ∨
    (∃ k, p.HasV (.subjectKeyIdentifier k) ∧ s.establishedKeyId p.tbs.subjectPublicKeyInfo = none ∧
      ¬ s.recommendedMethod k p.tbs.subjectPublicKeyInfo)
  | .caSubjectKeyIdNotDerived =>
    p.isCA ∧ ∃ k, p.HasV (.subjectKeyIdentifier k) ∧
      ¬ (s.derivedFromKey k p.tbs.subjectPublicKeyInfo ∨ s.uniqueValueMethod k)
  | .endEntityWithoutSubjectKeyId => ¬ p.isCA ∧ ¬ p.HasOid oidSubjectKeyIdentifier
  | .endEntitySubjectKeyIdNotDerived =>
    ¬ p.isCA ∧ ∃ k, p.HasV (.subjectKeyIdentifier k) ∧ ¬ s.derivedFromKey k p.tbs.subjectPublicKeyInfo
  | .keyUsageNotCritical => ∃ e ∈ p.extensions, e.extnID = oidKeyUsage ∧ e.critical = false
  | .signatureBitsOnSigningOnlyKey =>
    s.onlyCertificateAndCrlSignatures = true ∧ (p.keyUsageBit 0 ∨ p.keyUsageBit 1)
  | .policyQualifiersPresent => ∃ pi qs, p.Policy pi ∧ pi.policyQualifiers = some qs
  | .userNoticeInCaWithinOrganization =>
    p.isCA ∧ s.issuedToOtherOrganization = false ∧
      ∃ pi qs r t, p.Policy pi ∧ pi.policyQualifiers = some qs ∧ PolicyQualifier.userNotice r t ∈ qs
  | .noticeRefUsed =>
    ∃ pi qs n t, p.Policy pi ∧ pi.policyQualifiers = some qs ∧
      PolicyQualifier.userNotice (some n) t ∈ qs
  | .explicitTextNotUtf8 =>
    ∃ pi qs r t, p.Policy pi ∧ pi.policyQualifiers = some qs ∧
      PolicyQualifier.userNotice r (some t) ∈ qs ∧ t.kind ≠ .utf8
  | .explicitTextControl =>
    ∃ pi qs r t cs, p.Policy pi ∧ pi.policyQualifiers = some qs ∧
      PolicyQualifier.userNotice r (some t) ∈ qs ∧ Asn1Spec.StringContent t.kind t.content cs ∧
      ∃ c ∈ cs, c ≤ 0x1F ∨ (0x7F ≤ c ∧ c ≤ 0x9F)
  | .explicitTextNotNfc =>
    ∃ pi qs r t cs, p.Policy pi ∧ pi.policyQualifiers = some qs ∧
      PolicyQualifier.userNotice r (some t) ∈ qs ∧ (t.kind = .utf8 ∨ t.kind = .bmp) ∧
      Asn1Spec.StringContent t.kind t.content cs ∧ nfc cs ≠ cs
  | .issuerDomainPolicyNotAsserted =>
    ∃ ms m, p.HasV (.policyMappings ms) ∧ m ∈ ms ∧ ¬ ∃ pi, p.Policy pi ∧ pi.policyIdentifier = m.1
  | .policyMappingsNotCritical => ∃ e ∈ p.extensions, e.extnID = oidPolicyMappings ∧ e.critical = false
  | .subjectAltNameCritical => p.tbs.subject ≠ [] ∧ p.CriticalOid oidSubjectAltName
  | .issuerAltNameCritical => p.CriticalOid oidIssuerAltName
  | .discouragedConstraintForm =>
    ∃ t, p.Subtree t ∧
      (t.base.form = .x400Address ∨ t.base.form = .ediPartyName ∨ t.base.form = .registeredID)
  | .extKeyUsageCriticalWithAny => ∃ ps, p.Has true (.extKeyUsage ps) ∧ oidAnyExtendedKeyUsage ∈ ps
  | .crlDistributionPointsCritical => p.CriticalOid oidCrlDistributionPoints ∨ p.CriticalOid oidFreshestCrl
  | .crlDistributionPointsUnsupported => ¬ ctx.supportsExtension oidCrlDistributionPoints
  | .crlMediaType =>
    ∃ ds d gs u, p.DistPoints ds ∧ d ∈ ds ∧ d.distributionPoint = some (.fullName gs) ∧
      GeneralName.uniformResourceIdentifier u ∈ gs ∧ HttpUri u ∧
      ¬ ∃ m, s.httpMediaType u = some m ∧ CiEq m (codesOf "application/pkix-crl")
  | .crlLdapWithoutHost =>
    ∃ ds d gs u, p.DistPoints ds ∧ d ∈ ds ∧ d.distributionPoint = some (.fullName gs) ∧
      GeneralName.uniformResourceIdentifier u ∈ gs ∧ UsesLdapScheme u.codes ∧ ¬ LdapHasHost u
  | .distributionPointWithoutLdapOrHttp =>
    ∃ ds d n, p.DistPoints ds ∧ d ∈ ds ∧ d.distributionPoint = some n ∧
      ¬ ∃ gs u, n = .fullName gs ∧ GeneralName.uniformResourceIdentifier u ∈ gs ∧
        (UsesLdapScheme u.codes ∨ HttpUri u)
  | .relativeCrlName =>
    ∃ ds d r, p.DistPoints ds ∧ d ∈ ds ∧ d.distributionPoint = some (.nameRelativeToCRLIssuer r)
  | .crlSegmentedByReason => ∃ ds d, p.DistPoints ds ∧ d ∈ ds ∧ ¬ CoversAllReasons d
  | .accessLdapNotUri =>
    ∃ a, CaAccess p a ∧ ctx.accessVia a = .ldap ∧ ¬ a.accessLocation.isUri
  | .accessLdapWithoutHost =>
    ∃ a u, CaAccess p a ∧ a.accessLocation = .uniformResourceIdentifier u ∧
      UsesLdapScheme u.codes ∧ ¬ LdapHasHost u
  | .accessMediaType =>
    ∃ a u resource, CaAccess p a ∧ a.accessLocation = .uniformResourceIdentifier u ∧ HttpUri u ∧
      ctx.retrieves a.accessLocation = some resource ∧
      (((∃ c, resource = .derCertificate c) ∧
          ¬ ∃ m, s.httpMediaType u = some m ∧ CiEq m (codesOf "application/pkix-cert")) ∨
       ((∃ cs, resource = .certsOnlyCms cs) ∧
          ¬ ∃ m, s.httpMediaType u = some m ∧ CiEq m (codesOf "application/pkcs7-mime")))
  | .accessFtpSuffix =>
    ∃ a u resource, CaAccess p a ∧ a.accessLocation = .uniformResourceIdentifier u ∧ FtpUri u ∧
      ctx.retrieves a.accessLocation = some resource ∧
      (((∃ c, resource = .derCertificate c) ∧ ¬ EndsWith u ".cer") ∨
       ((∃ cs, resource = .certsOnlyCms cs) ∧ ¬ EndsWith u ".p7c"))
  | .caIssuersWithoutHttpOrLdap =>
    ∃ ads, p.HasV (.authorityInfoAccess ads) ∧ (∃ a ∈ ads, a.accessMethod = oidAdCaIssuers) ∧
      ¬ ∃ a ∈ ads, a.accessMethod = oidAdCaIssuers ∧
        ∃ u, a.accessLocation = .uniformResourceIdentifier u ∧ (HttpUri u ∨ UsesLdapScheme u.codes)
  | .caRepositoryWithoutHttpOrLdap =>
    ∃ ads, p.HasV (.subjectInfoAccess ads) ∧ (∃ a ∈ ads, a.accessMethod = oidAdCaRepository) ∧
      ¬ ∃ a ∈ ads, a.accessMethod = oidAdCaRepository ∧
        ∃ u, a.accessLocation = .uniformResourceIdentifier u ∧ (HttpUri u ∨ UsesLdapScheme u.codes)

/- No RFC rule: an issuer that follows every ShouldRule; the text is on each constructor -/
/-- A certificate a conforming CA issues that also follows every
SHOULD, SHOULD NOT and RECOMMENDED rule of sections 4.1 and 4.2. -/
def IssuerRecommended (ctx : IssuanceContext) (s : ShouldContext) (nfc : List Nat → List Nat)
    (p : Parsed) : Prop :=
  Conforming ctx p ∧ ∀ r, ¬ BreaksShould ctx s nfc p r

/-! ## The rules on the receiving side -/

/- RFC text (verbatim):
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
/-- The attribute types implementations "SHOULD be prepared to receive" in
issuer and subject names (4.1.2.4, 4.1.2.6): locality, title, surname,
given name, initials, pseudonym and generation qualifier. -/
def shouldReceiveAttributeTypes : List Oid :=
  [oidAtLocalityName, oidAtTitle, oidAtSurname, oidAtGivenName, oidAtInitials, oidAtPseudonym,
   oidAtGenerationQualifier]

/- RFC text (verbatim):
RFC 5280 4.1.2.2:
   Note: Non-conforming CAs may issue certificates with serial numbers
   that are negative or zero.  Certificate users SHOULD be prepared to
   gracefully handle such certificates.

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

RFC 5280 4.2.1.4:
   Note: While the explicitText has a maximum size of 200 characters,
   some non-conforming CAs exceed this limit.  Therefore, certificate
   users SHOULD gracefully handle explicitText with more than 200
   characters.
-/
/-- The profile rules whose breach the RFC asks certificate users to
handle: a serial number that is not positive ("Certificate users SHOULD be
prepared to gracefully handle such certificates", 4.1.2.2), unique
identifiers ("SHOULD be capable of parsing certificates that include unique
identifiers", 4.1.2.8), and explicitText over 200 characters ("certificate
users SHOULD gracefully handle explicitText with more than 200 characters",
4.2.1.4). "Handle" is read as in 4.1.2.2's "MUST be able to handle
serialNumber values up to 20 octets": decode and accept. -/
def recommendedAcceptRules : List CertRule :=
  [.serialNotPositive, .uniqueIdentifierPresent, .displayTextTooLong]

/- RFC text (verbatim):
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

RFC 5280 4.1.2.4:
   As noted above, distinguished names are composed of attributes.  This
   specification does not restrict the set of attribute types that may
   appear in names.  However, conforming implementations MUST be
   prepared to receive certificates with issuer names containing the set
   of attribute types defined below.  This specification RECOMMENDS
   support for additional attribute types.

RFC 5280 4.1.2.4:
   In addition, implementations of this specification SHOULD be prepared
   to receive the following standard attribute types in issuer and
   subject names:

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
-/
/-- The refusable forms the RFC asks applications to accept: any version
(4.1.2.1), attribute types outside the MUST list, those of the SHOULD list
and others whose support is RECOMMENDED (4.1.2.4, 4.1.2.6), and
TeletexString, BMPString and UniversalString values (4.1.2.6 (c)). -/
def recommendedAcceptChoices : List Choice :=
  [.legacyVersion, .unknownVersion, .unlistedAttributeType, .legacyDirectoryString]

/- RFC text (verbatim):
RFC 5280 4.1.2.1:
   Implementations SHOULD be prepared to accept any version certificate.
   At a minimum, conforming implementations MUST recognize version 3
   certificates.

RFC 5280 4.1.2.2:
   Note: Non-conforming CAs may issue certificates with serial numbers
   that are negative or zero.  Certificate users SHOULD be prepared to
   gracefully handle such certificates.

RFC 5280 4.1.2.4:
   As noted above, distinguished names are composed of attributes.  This
   specification does not restrict the set of attribute types that may
   appear in names.  However, conforming implementations MUST be
   prepared to receive certificates with issuer names containing the set
   of attribute types defined below.  This specification RECOMMENDS
   support for additional attribute types.

RFC 5280 4.1.2.4:
   In addition, implementations of this specification SHOULD be prepared
   to receive the following standard attribute types in issuer and
   subject names:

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

RFC 5280 4.2.1.4:
   Note: While the explicitText has a maximum size of 200 characters,
   some non-conforming CAs exceed this limit.  Therefore, certificate
   users SHOULD gracefully handle explicitText with more than 200
   characters.
-/
/-- A parser that meets `ParserSpec` and follows the receiving SHOULDs of
sections 4.1 and 4.2: a certificate it must not reject for a mandatory
reason, whose only profile breaches are in `recommendedAcceptRules` and
whose only refusable forms are in `recommendedAcceptChoices`, is accepted
with exactly its value. -/
def ParserRecommended (R : Recognition) (parse : Bytes → Except Rejection Parsed) : Prop :=
  ParserSpec R parse ∧
  ∀ p, p.Valid R → (∀ m, ¬ p.Must R m) →
    (∀ q : Parsed, (q.Valid R ∨ q.Valid Recognition.full) → q.encode = p.encode →
      ∀ r, q.Violates r → r ∈ recommendedAcceptRules) →
    (∀ ch, p.Uses R ch → ch ∈ recommendedAcceptChoices) →
    parse p.encode = .ok p

/- RFC text (verbatim):
RFC 5280 4.2:
   In addition, applications conforming to this profile SHOULD recognize
   the authority and subject key identifier (Sections 4.2.1.1 and
   4.2.1.2) and policy mappings (Section 4.2.1.5) extensions.

RFC 5280 4.2.1.1:
   This profile RECOMMENDS support for the key identifier method by all
   certificate users.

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

RFC 5280 4.2.1.11:
   Conforming applications MUST be able to process the
   requireExplicitPolicy field and SHOULD be able to process the
   inhibitPolicyMapping field.  Applications that support the
   inhibitPolicyMapping field MUST also implement support for the
   policyMappings extension.  If the policyConstraints extension is
   marked as critical and the inhibitPolicyMapping field is present,
   applications that do not implement support for the
   inhibitPolicyMapping field MUST reject the certificate.

RFC 5280 4.2.1.13:
   The CRL distribution points extension identifies how CRL information
   is obtained.  The extension SHOULD be non-critical, but this profile
   RECOMMENDS support for this extension by CAs and applications.
   Further discussion of CRL management is contained in Section 5.
-/
/-- An application's recognition follows the SHOULD and RECOMMENDED rules
of section 4.2: it recognizes the authority and subject key identifier and
policy mappings extensions (4.2, 4.2.1.1) and cRLDistributionPoints
(4.2.1.13), processes inhibitPolicyMapping (4.2.1.11), and processes name
constraints on the rfc822Name, uniformResourceIdentifier, dNSName and
iPAddress forms (4.2.1.10). -/
def RecognitionRecommended (R : Recognition) : Prop :=
  oidAuthorityKeyIdentifier ∈ R.oids ∧ oidSubjectKeyIdentifier ∈ R.oids ∧
  oidPolicyMappings ∈ R.oids ∧ oidCrlDistributionPoints ∈ R.oids ∧
  R.supportsInhibitPolicyMapping = true ∧
  R.processesNameForm .constraint .rfc822Name = true ∧
  R.processesNameForm .constraint .uniformResourceIdentifier = true ∧
  R.processesNameForm .constraint .dNSName = true ∧
  R.processesNameForm .constraint .iPAddress = true

/- RFC text (verbatim):
RFC 5280 4.2.1.4:
   If both the noticeRef and explicitText options are included in the
   one qualifier and if the application software can locate the notice
   text indicated by the noticeRef option, then that text SHOULD be
   displayed; otherwise, the explicitText string SHOULD be displayed.
-/
/-- 4.2.1.4: for a user notice with both noticeRef and explicitText, the
application shows `shown`: the notice text `locate` finds for the
noticeRef, or else the explicitText. -/
def NoticeDisplayRecommended (locate : NoticeReference → Option (List Nat)) (q : PolicyQualifier)
    (shown : List Nat) : Prop :=
  ∀ n t, q = .userNotice (some n) (some t) →
    (∀ x, locate n = some x → shown = x) ∧ (locate n = none → Asn1Spec.StringContent t.kind t.content shown)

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
/-- 4.2.2.1, 4.2.2.2: an application that supports HTTP or FTP for
accessing certificates accepts "certs-only" CMS messages. `certsOnly cs b`
says `b` is a BER or DER encoded "certs-only" CMS message (RFC 2797)
carrying the certificates `cs`; that syntax is in no file, so it is a
parameter. The MUST half is `CertificateRetrievalSpec`. -/
def CmsRetrievalRecommended (supports : AccessTransport → Prop)
    (certsOnly : List Certificate → Bytes → Prop)
    (read : AccessTransport → Bytes → Option (List Certificate)) : Prop :=
  ∀ transport, (transport = .http ∨ transport = .ftp) → supports transport →
    ∀ cs b, (∀ c ∈ cs, c.Syntax) → certsOnly cs b → read transport b = some cs

end

end X509Spec.Recommended

end

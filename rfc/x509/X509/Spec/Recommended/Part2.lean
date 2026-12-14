import X509.Spec.Recommended.Part1

section

namespace X509Spec.Recommended

open Classical
noncomputable section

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

end

end X509Spec.Recommended

end

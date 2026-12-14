import X509.Spec.ProtoSpec.Tail2

section

namespace X509Spec

open Classical

noncomputable section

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


end

end X509Spec

end

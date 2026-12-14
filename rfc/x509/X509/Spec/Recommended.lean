import X509.Spec.Recommended.Part2

section

namespace X509Spec.Recommended

open Classical
noncomputable section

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

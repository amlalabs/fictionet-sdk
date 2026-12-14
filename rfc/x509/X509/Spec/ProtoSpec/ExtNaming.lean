import X509.Spec.ProtoSpec.ExtOids

namespace X509Spec

open Classical

noncomputable section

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

end

end X509Spec

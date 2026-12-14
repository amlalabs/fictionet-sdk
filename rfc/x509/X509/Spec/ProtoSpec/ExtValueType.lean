import X509.Spec.ProtoSpec.ExtValues

namespace X509Spec

open Classical

noncomputable section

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

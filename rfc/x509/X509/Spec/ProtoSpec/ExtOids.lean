import X509.Spec.ProtoSpec.CertTbs

namespace X509Spec

open Classical

noncomputable section

/-! ## Part 4. Extensions (RFC 5280 4.2, Appendix A.2, implicit tagging) -/

/- RFC text (verbatim):
RFC 5280 4.2.1:
  This section identifies standard certificate extensions defined in
  [X.509] for use in the Internet PKI.  Each extension is associated
  with an OID defined in [X.509].  These OIDs are members of the id-ce
  arc, which is defined by the following:

  id-ce   OBJECT IDENTIFIER ::=  { joint-iso-ccitt(2) ds(5) 29 }

RFC 5280 Appendix A.2:
  -- ISO arc for standard certificate and CRL extensions

  id-ce OBJECT IDENTIFIER  ::=  {joint-iso-ccitt(2) ds(5) 29}
-/
def idCe (n : Nat) : Oid := ⟨[2, 5, 29, n]⟩
/- RFC text (verbatim):
RFC 5280 4.2.2:
  Object identifiers are defined for the private extensions.  The
  object identifiers associated with the private extensions are defined
  under the arc id-pe within the arc id-pkix.  Any future extensions
  defined for the Internet PKI are also expected to be defined under
  the arc id-pe.

     id-pkix  OBJECT IDENTIFIER  ::=
              { iso(1) identified-organization(3) dod(6) internet(1)
                      security(5) mechanisms(5) pkix(7) }

     id-pe  OBJECT IDENTIFIER  ::=  { id-pkix 1 }

RFC 5280 Appendix A.1:
  id-pkix  OBJECT IDENTIFIER  ::=
           { iso(1) identified-organization(3) dod(6) internet(1)
                      security(5) mechanisms(5) pkix(7) }
-/
def idPkix (rest : List Nat) : Oid := ⟨[1, 3, 6, 1, 5, 5, 7] ++ rest⟩

/- RFC text (verbatim):
RFC 5280 4.2.1.1:
  id-ce-authorityKeyIdentifier OBJECT IDENTIFIER ::=  { id-ce 35 }

  AuthorityKeyIdentifier ::= SEQUENCE {
     keyIdentifier             [0] KeyIdentifier           OPTIONAL,
     authorityCertIssuer       [1] GeneralNames            OPTIONAL,
     authorityCertSerialNumber [2] CertificateSerialNumber OPTIONAL  }

  KeyIdentifier ::= OCTET STRING
-/
def oidAuthorityKeyIdentifier : Oid := idCe 35
/- RFC text (verbatim):
RFC 5280 4.2.1.2:
  id-ce-subjectKeyIdentifier OBJECT IDENTIFIER ::=  { id-ce 14 }

  SubjectKeyIdentifier ::= KeyIdentifier
-/
def oidSubjectKeyIdentifier : Oid := idCe 14
/- RFC text (verbatim):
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
-/
def oidKeyUsage : Oid := idCe 15
/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  id-ce-certificatePolicies OBJECT IDENTIFIER ::=  { id-ce 32 }

  anyPolicy OBJECT IDENTIFIER ::= { id-ce-certificatePolicies 0 }
-/
def oidCertificatePolicies : Oid := idCe 32
/- RFC text (verbatim):
RFC 5280 4.2.1.5:
  id-ce-policyMappings OBJECT IDENTIFIER ::=  { id-ce 33 }

  PolicyMappings ::= SEQUENCE SIZE (1..MAX) OF SEQUENCE {
       issuerDomainPolicy      CertPolicyId,
       subjectDomainPolicy     CertPolicyId }
-/
def oidPolicyMappings : Oid := idCe 33
/- RFC text (verbatim):
RFC 5280 4.2.1.6:
  id-ce-subjectAltName OBJECT IDENTIFIER ::=  { id-ce 17 }

  SubjectAltName ::= GeneralNames
-/
def oidSubjectAltName : Oid := idCe 17
/- RFC text (verbatim):
RFC 5280 4.2.1.7:
  id-ce-issuerAltName OBJECT IDENTIFIER ::=  { id-ce 18 }

  IssuerAltName ::= GeneralNames
-/
def oidIssuerAltName : Oid := idCe 18
/- RFC text (verbatim):
RFC 5280 4.2.1.8:
  id-ce-subjectDirectoryAttributes OBJECT IDENTIFIER ::=  { id-ce 9 }

  SubjectDirectoryAttributes ::= SEQUENCE SIZE (1..MAX) OF Attribute
-/
def oidSubjectDirectoryAttributes : Oid := idCe 9
/- RFC text (verbatim):
RFC 5280 4.2.1.9:
  id-ce-basicConstraints OBJECT IDENTIFIER ::=  { id-ce 19 }

  BasicConstraints ::= SEQUENCE {
       cA                      BOOLEAN DEFAULT FALSE,
       pathLenConstraint       INTEGER (0..MAX) OPTIONAL }
-/
def oidBasicConstraints : Oid := idCe 19
/- RFC text (verbatim):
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
def oidNameConstraints : Oid := idCe 30
/- RFC text (verbatim):
RFC 5280 4.2.1.11:
  id-ce-policyConstraints OBJECT IDENTIFIER ::=  { id-ce 36 }

  PolicyConstraints ::= SEQUENCE {
       requireExplicitPolicy           [0] SkipCerts OPTIONAL,
       inhibitPolicyMapping            [1] SkipCerts OPTIONAL }

  SkipCerts ::= INTEGER (0..MAX)
-/
def oidPolicyConstraints : Oid := idCe 36
/- RFC text (verbatim):
RFC 5280 4.2.1.12:
  id-ce-extKeyUsage OBJECT IDENTIFIER ::= { id-ce 37 }

  ExtKeyUsageSyntax ::= SEQUENCE SIZE (1..MAX) OF KeyPurposeId

  KeyPurposeId ::= OBJECT IDENTIFIER
-/
def oidExtKeyUsage : Oid := idCe 37
/- RFC text (verbatim):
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
def oidCrlDistributionPoints : Oid := idCe 31
/- RFC text (verbatim):
RFC 5280 4.2.1.14:
  id-ce-inhibitAnyPolicy OBJECT IDENTIFIER ::=  { id-ce 54 }

  InhibitAnyPolicy ::= SkipCerts

  SkipCerts ::= INTEGER (0..MAX)
-/
def oidInhibitAnyPolicy : Oid := idCe 54
/- RFC text (verbatim):
RFC 5280 4.2.1.15:
  id-ce-freshestCRL OBJECT IDENTIFIER ::=  { id-ce 46 }

  FreshestCRL ::= CRLDistributionPoints
-/
def oidFreshestCrl : Oid := idCe 46
/- RFC text (verbatim):
RFC 5280 4.2.2:
  Object identifiers are defined for the private extensions.  The
  object identifiers associated with the private extensions are defined
  under the arc id-pe within the arc id-pkix.  Any future extensions
  defined for the Internet PKI are also expected to be defined under
  the arc id-pe.

     id-pkix  OBJECT IDENTIFIER  ::=
              { iso(1) identified-organization(3) dod(6) internet(1)
                      security(5) mechanisms(5) pkix(7) }

     id-pe  OBJECT IDENTIFIER  ::=  { id-pkix 1 }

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
def oidAuthorityInfoAccess : Oid := idPkix [1, 1]
/- RFC text (verbatim):
RFC 5280 4.2.2:
  Object identifiers are defined for the private extensions.  The
  object identifiers associated with the private extensions are defined
  under the arc id-pe within the arc id-pkix.  Any future extensions
  defined for the Internet PKI are also expected to be defined under
  the arc id-pe.

     id-pkix  OBJECT IDENTIFIER  ::=
              { iso(1) identified-organization(3) dod(6) internet(1)
                      security(5) mechanisms(5) pkix(7) }

     id-pe  OBJECT IDENTIFIER  ::=  { id-pkix 1 }

RFC 5280 4.2.2.2:
  id-pe-subjectInfoAccess OBJECT IDENTIFIER ::= { id-pe 11 }

  SubjectInfoAccessSyntax  ::=
          SEQUENCE SIZE (1..MAX) OF AccessDescription

  AccessDescription  ::=  SEQUENCE {
          accessMethod          OBJECT IDENTIFIER,
          accessLocation        GeneralName  }
-/
def oidSubjectInfoAccess : Oid := idPkix [1, 11]

/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  In an end entity certificate, these policy information terms indicate
  the policy under which the certificate has been issued and the
  purposes for which the certificate may be used.  In a CA certificate,
  these policy information terms limit the set of policies for
  certification paths that include this certificate.  When a CA does
  not wish to limit the set of policies for certification paths that
  include this certificate, it MAY assert the special policy anyPolicy,
  with a value of { 2 5 29 32 0 }.

RFC 5280 4.2.1.4:
  id-ce-certificatePolicies OBJECT IDENTIFIER ::=  { id-ce 32 }

  anyPolicy OBJECT IDENTIFIER ::= { id-ce-certificatePolicies 0 }
-/
/-- anyPolicy (4.2.1.4) -/
def oidAnyPolicy : Oid := ⟨[2, 5, 29, 32, 0]⟩
/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  PolicyQualifierInfo ::= SEQUENCE {
       policyQualifierId  PolicyQualifierId,
       qualifier          ANY DEFINED BY policyQualifierId }

  -- policyQualifierIds for Internet policy qualifiers

  id-qt          OBJECT IDENTIFIER ::=  { id-pkix 2 }
  id-qt-cps      OBJECT IDENTIFIER ::=  { id-qt 1 }
  id-qt-unotice  OBJECT IDENTIFIER ::=  { id-qt 2 }

  PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )

RFC 5280 Appendix A.1:
  -- PKIX arcs

  id-pe OBJECT IDENTIFIER ::= { id-pkix 1 }
          -- arc for private certificate extensions
  id-qt OBJECT IDENTIFIER ::= { id-pkix 2 }
          -- arc for policy qualifier types
  id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }
          -- arc for extended key purpose OIDS
  id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }
          -- arc for access descriptors

RFC 5280 Appendix A.1:
  -- policyQualifierIds for Internet policy qualifiers

  id-qt-cps      OBJECT IDENTIFIER ::=  { id-qt 1 }
        -- OID for CPS qualifier
  id-qt-unotice  OBJECT IDENTIFIER ::=  { id-qt 2 }
        -- OID for user notice qualifier
-/
/-- id-qt-cps, id-qt-unotice (4.2.1.4) -/
def oidQtCps : Oid := idPkix [2, 1]
/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  PolicyQualifierInfo ::= SEQUENCE {
       policyQualifierId  PolicyQualifierId,
       qualifier          ANY DEFINED BY policyQualifierId }

  -- policyQualifierIds for Internet policy qualifiers

  id-qt          OBJECT IDENTIFIER ::=  { id-pkix 2 }
  id-qt-cps      OBJECT IDENTIFIER ::=  { id-qt 1 }
  id-qt-unotice  OBJECT IDENTIFIER ::=  { id-qt 2 }

  PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )

RFC 5280 Appendix A.1:
  -- PKIX arcs

  id-pe OBJECT IDENTIFIER ::= { id-pkix 1 }
          -- arc for private certificate extensions
  id-qt OBJECT IDENTIFIER ::= { id-pkix 2 }
          -- arc for policy qualifier types
  id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }
          -- arc for extended key purpose OIDS
  id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }
          -- arc for access descriptors

RFC 5280 Appendix A.1:
  -- policyQualifierIds for Internet policy qualifiers

  id-qt-cps      OBJECT IDENTIFIER ::=  { id-qt 1 }
        -- OID for CPS qualifier
  id-qt-unotice  OBJECT IDENTIFIER ::=  { id-qt 2 }
        -- OID for user notice qualifier
-/
def oidQtUnotice : Oid := idPkix [2, 2]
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

RFC 5280 4.2.1.12:
  anyExtendedKeyUsage OBJECT IDENTIFIER ::= { id-ce-extKeyUsage 0 }
-/
/-- anyExtendedKeyUsage and id-kp purposes (4.2.1.12) -/
def oidAnyExtendedKeyUsage : Oid := ⟨[2, 5, 29, 37, 0]⟩
/- RFC text (verbatim):
RFC 5280 4.2.1.12:
  id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }

RFC 5280 4.2.1.12:
  id-kp-serverAuth             OBJECT IDENTIFIER ::= { id-kp 1 }
  -- TLS WWW server authentication
  -- Key usage bits that may be consistent: digitalSignature,
  -- keyEncipherment or keyAgreement
-/
def oidKpServerAuth : Oid := idPkix [3, 1]
/- RFC text (verbatim):
RFC 5280 4.2.1.12:
  id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }

RFC 5280 4.2.1.12:
  id-kp-clientAuth             OBJECT IDENTIFIER ::= { id-kp 2 }
  -- TLS WWW client authentication
  -- Key usage bits that may be consistent: digitalSignature
  -- and/or keyAgreement
-/
def oidKpClientAuth : Oid := idPkix [3, 2]
/- RFC text (verbatim):
RFC 5280 4.2.1.12:
  id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }

RFC 5280 4.2.1.12:
  id-kp-codeSigning             OBJECT IDENTIFIER ::= { id-kp 3 }
  -- Signing of downloadable executable code
  -- Key usage bits that may be consistent: digitalSignature
-/
def oidKpCodeSigning : Oid := idPkix [3, 3]
/- RFC text (verbatim):
RFC 5280 4.2.1.12:
  id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }

RFC 5280 4.2.1.12:
  id-kp-emailProtection         OBJECT IDENTIFIER ::= { id-kp 4 }
  -- Email protection
  -- Key usage bits that may be consistent: digitalSignature,
  -- nonRepudiation, and/or (keyEncipherment or keyAgreement)
-/
def oidKpEmailProtection : Oid := idPkix [3, 4]
/- RFC text (verbatim):
RFC 5280 4.2.1.12:
  id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }

RFC 5280 4.2.1.12:
  id-kp-timeStamping            OBJECT IDENTIFIER ::= { id-kp 8 }
  -- Binding the hash of an object to a time
  -- Key usage bits that may be consistent: digitalSignature
  -- and/or nonRepudiation
-/
def oidKpTimeStamping : Oid := idPkix [3, 8]
/- RFC text (verbatim):
RFC 5280 4.2.1.12:
  id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }

RFC 5280 4.2.1.12:
  id-kp-OCSPSigning            OBJECT IDENTIFIER ::= { id-kp 9 }
  -- Signing OCSP responses
  -- Key usage bits that may be consistent: digitalSignature
  -- and/or nonRepudiation
-/
def oidKpOcspSigning : Oid := idPkix [3, 9]
/- RFC text (verbatim):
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

RFC 5280 4.2.2.1:
  The id-ad-ocsp OID is used when revocation information for the
  certificate containing this extension is available using the Online
  Certificate Status Protocol (OCSP) [RFC2560].
-/
/-- Access methods (4.2.2.1, 4.2.2.2) -/
def oidAdOcsp : Oid := idPkix [48, 1]
/- RFC text (verbatim):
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

RFC 5280 4.2.2.1:
  This profile defines two accessMethod OIDs: id-ad-caIssuers and
  id-ad-ocsp.
-/
def oidAdCaIssuers : Oid := idPkix [48, 2]
/- RFC text (verbatim):
RFC 5280 4.2.2.2:
  id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }

  id-ad-caRepository OBJECT IDENTIFIER ::= { id-ad 5 }

  id-ad-timeStamping OBJECT IDENTIFIER ::= { id-ad 3 }

RFC 5280 4.2.2.2:
  The id-ad-timeStamping OID is used when the subject offers
  timestamping services using the Time Stamp Protocol defined in
  [RFC3161].  Where the timestamping services are available via HTTP or
  FTP, accessLocation MUST be a uniformResourceIdentifier.  Where the
  timestamping services are available via electronic mail,
  accessLocation MUST be an rfc822Name.  Where timestamping services
  are available using TCP/IP, the dNSName or iPAddress name forms may
  be used.  The semantics of other name forms of accessLocation (when
  accessMethod is id-ad-timeStamping) are not defined by this
  specification.
-/
def oidAdTimeStamping : Oid := idPkix [48, 3]
/- RFC text (verbatim):
RFC 5280 4.2.2.2:
  id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }

  id-ad-caRepository OBJECT IDENTIFIER ::= { id-ad 5 }

  id-ad-timeStamping OBJECT IDENTIFIER ::= { id-ad 3 }

RFC 5280 4.2.2.2:
  The id-ad-caRepository OID is used when the subject is a CA that
  publishes certificates it issues in a repository.  The accessLocation
  field is defined as a GeneralName, which can take several forms.
-/
def oidAdCaRepository : Oid := idPkix [48, 5]

/- RFC text (verbatim):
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
def knownExtensionOids : List Oid :=
  [oidAuthorityKeyIdentifier, oidSubjectKeyIdentifier, oidKeyUsage, oidCertificatePolicies,
   oidPolicyMappings, oidSubjectAltName, oidIssuerAltName, oidSubjectDirectoryAttributes,
   oidBasicConstraints, oidNameConstraints, oidPolicyConstraints, oidExtKeyUsage,
   oidCrlDistributionPoints, oidInhibitAnyPolicy, oidFreshestCrl, oidAuthorityInfoAccess,
   oidSubjectInfoAccess]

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
/-- "applications conforming to this profile MUST recognize the following
extensions" (4.2). -/
def mustRecognizeOids : List Oid :=
  [oidKeyUsage, oidCertificatePolicies, oidSubjectAltName, oidBasicConstraints,
   oidNameConstraints, oidPolicyConstraints, oidExtKeyUsage, oidInhibitAnyPolicy]

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
  GeneralName ::= CHOICE {
       otherName                       [0]     OtherName,
       rfc822Name                      [1]     IA5String,
       dNSName                         [2]     IA5String,
       x400Address                     [3]     ORAddress,
       directoryName                   [4]     Name,
       ediPartyName                    [5]     EDIPartyName,
       uniformResourceIdentifier       [6]     IA5String,
       iPAddress                       [7]     OCTET STRING,
       registeredID                    [8]     OBJECT IDENTIFIER }

RFC 5280 Appendix A.2:
  GeneralName ::= CHOICE {
       otherName                 [0]  AnotherName,
       rfc822Name                [1]  IA5String,
       dNSName                   [2]  IA5String,
       x400Address               [3]  ORAddress,
       directoryName             [4]  Name,
       ediPartyName              [5]  EDIPartyName,
       uniformResourceIdentifier [6]  IA5String,
       iPAddress                 [7]  OCTET STRING,
       registeredID              [8]  OBJECT IDENTIFIER }
-/
/-- The name forms of GeneralName (4.2.1.6). -/
inductive NameForm where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    The subjectAltName MAY carry additional name types through the use of
    the otherName field.  The format and semantics of the name are
    indicated through the OBJECT IDENTIFIER in the type-id field.  The
    name itself is conveyed as value field in otherName.  For example,
    Kerberos [RFC4120] format names can be encoded into the otherName,
    using a Kerberos 5 principal name OID and a SEQUENCE of the Realm and
    the PrincipalName.

  RFC 5280 4.2.1.6:
    OtherName ::= SEQUENCE {
         type-id    OBJECT IDENTIFIER,
         value      [0] EXPLICIT ANY DEFINED BY type-id }
  -/
  | otherName
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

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
  | rfc822Name
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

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
  -/
  | dNSName
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }
  -/
  | x400Address
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    When the subjectAltName extension contains a DN in the directoryName,
    the encoding rules are the same as those specified for the issuer
    field in Section 4.1.2.4.  The DN MUST be unique for each subject
    entity certified by the one CA as defined by the issuer field.  A CA
    MAY issue more than one certificate with the same DN to the same
    subject entity.
  -/
  | directoryName
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    EDIPartyName ::= SEQUENCE {
         nameAssigner            [0]     DirectoryString OPTIONAL,
         partyName               [1]     DirectoryString }
  -/
  | ediPartyName
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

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
  | uniformResourceIdentifier
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    When the subjectAltName extension contains an iPAddress, the address
    MUST be stored in the octet string in "network byte order", as
    specified in [RFC791].  The least significant bit (LSB) of each octet
    is the LSB of the corresponding byte in the network address.  For IP
    version 4, as specified in [RFC791], the octet string MUST contain
    exactly four octets.  For IP version 6, as specified in
    [RFC2460], the octet string MUST contain exactly sixteen octets.
  -/
  | iPAddress
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }
  -/
  | registeredID
  deriving DecidableEq, Repr

end

end X509Spec

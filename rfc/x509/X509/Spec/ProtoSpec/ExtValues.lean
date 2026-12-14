import X509.Spec.ProtoSpec.OrAddress

namespace X509Spec

open Classical

noncomputable section

/-! ### Extension value types -/

/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  Qualifier ::= CHOICE {
       cPSuri           CPSuri,
       userNotice       UserNotice }

  CPSuri ::= IA5String

  UserNotice ::= SEQUENCE {
       noticeRef        NoticeReference OPTIONAL,
       explicitText     DisplayText OPTIONAL }

  NoticeReference ::= SEQUENCE {
       organization     DisplayText,
       noticeNumbers    SEQUENCE OF INTEGER }

RFC 5280 4.2.1.4:
  The noticeRef field, if used, names an organization and
  identifies, by number, a particular textual statement prepared by
  that organization.  For example, it might identify the
  organization "CertsRUs" and notice number 1.  In a typical
  implementation, the application software will have a notice file
  containing the current set of notices for CertsRUs; the
  application will extract the notice text from the file and display
  it.  Messages MAY be multilingual, allowing the software to select
  the particular language message for its own environment.
-/
/-- PolicyQualifierInfo (4.2.1.4). `other` is a qualifier whose id is not
id-qt-cps or id-qt-unotice (Appendix A.2 allows augmenting the list). -/
structure NoticeReference where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
    Qualifier ::= CHOICE {
         cPSuri           CPSuri,
         userNotice       UserNotice }

    CPSuri ::= IA5String

    UserNotice ::= SEQUENCE {
         noticeRef        NoticeReference OPTIONAL,
         explicitText     DisplayText OPTIONAL }

    NoticeReference ::= SEQUENCE {
         organization     DisplayText,
         noticeNumbers    SEQUENCE OF INTEGER }

  RFC 5280 4.2.1.4:
    DisplayText ::= CHOICE {
         ia5String        IA5String      (SIZE (1..200)),
         visibleString    VisibleString  (SIZE (1..200)),
         bmpString        BMPString      (SIZE (1..200)),
         utf8String       UTF8String     (SIZE (1..200)) }

  RFC 5280 4.2.1.4:
    The noticeRef field, if used, names an organization and
    identifies, by number, a particular textual statement prepared by
    that organization.  For example, it might identify the
    organization "CertsRUs" and notice number 1.  In a typical
    implementation, the application software will have a notice file
    containing the current set of notices for CertsRUs; the
    application will extract the notice text from the file and display
    it.  Messages MAY be multilingual, allowing the software to select
    the particular language message for its own environment.
  -/
  organization : Str
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
    Qualifier ::= CHOICE {
         cPSuri           CPSuri,
         userNotice       UserNotice }

    CPSuri ::= IA5String

    UserNotice ::= SEQUENCE {
         noticeRef        NoticeReference OPTIONAL,
         explicitText     DisplayText OPTIONAL }

    NoticeReference ::= SEQUENCE {
         organization     DisplayText,
         noticeNumbers    SEQUENCE OF INTEGER }

  RFC 5280 4.2.1.4:
    The noticeRef field, if used, names an organization and
    identifies, by number, a particular textual statement prepared by
    that organization.  For example, it might identify the
    organization "CertsRUs" and notice number 1.  In a typical
    implementation, the application software will have a notice file
    containing the current set of notices for CertsRUs; the
    application will extract the notice text from the file and display
    it.  Messages MAY be multilingual, allowing the software to select
    the particular language message for its own environment.
  -/
  noticeNumbers : List Int
  deriving Repr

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

RFC 5280 4.2.1.4:
  Qualifier ::= CHOICE {
       cPSuri           CPSuri,
       userNotice       UserNotice }

  CPSuri ::= IA5String

  UserNotice ::= SEQUENCE {
       noticeRef        NoticeReference OPTIONAL,
       explicitText     DisplayText OPTIONAL }

  NoticeReference ::= SEQUENCE {
       organization     DisplayText,
       noticeNumbers    SEQUENCE OF INTEGER }

RFC 5280 Appendix A.2:
  PolicyQualifierInfo ::= SEQUENCE {
       policyQualifierId  PolicyQualifierId,
       qualifier          ANY DEFINED BY policyQualifierId }

  -- Implementations that recognize additional policy qualifiers MUST
  -- augment the following definition for PolicyQualifierId

  PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )
-/
inductive PolicyQualifier where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
    The CPS Pointer qualifier contains a pointer to a Certification
    Practice Statement (CPS) published by the CA.  The pointer is in the
    form of a URI.  Processing requirements for this qualifier are a
    local matter.  No action is mandated by this specification regardless
    of the criticality value asserted for the extension.

  RFC 5280 4.2.1.4:
    Qualifier ::= CHOICE {
         cPSuri           CPSuri,
         userNotice       UserNotice }

    CPSuri ::= IA5String

    UserNotice ::= SEQUENCE {
         noticeRef        NoticeReference OPTIONAL,
         explicitText     DisplayText OPTIONAL }

    NoticeReference ::= SEQUENCE {
         organization     DisplayText,
         noticeNumbers    SEQUENCE OF INTEGER }
  -/
  | cps (uri : Bytes)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
    The user notice has two optional fields: the noticeRef field and the
    explicitText field.  Conforming CAs SHOULD NOT use the noticeRef
    option.

  RFC 5280 4.2.1.4:
    The noticeRef field, if used, names an organization and
    identifies, by number, a particular textual statement prepared by
    that organization.  For example, it might identify the
    organization "CertsRUs" and notice number 1.  In a typical
    implementation, the application software will have a notice file
    containing the current set of notices for CertsRUs; the
    application will extract the notice text from the file and display
    it.  Messages MAY be multilingual, allowing the software to select
    the particular language message for its own environment.

  RFC 5280 4.2.1.4:
    An explicitText field includes the textual statement directly in
    the certificate.  The explicitText field is a string with a
    maximum size of 200 characters.  Conforming CAs SHOULD use the
    UTF8String encoding for explicitText, but MAY use IA5String.
    Conforming CAs MUST NOT encode explicitText as VisibleString or
    BMPString.  The explicitText string SHOULD NOT include any control
    characters (e.g., U+0000 to U+001F and U+007F to U+009F).  When
    the UTF8String encoding is used, all character sequences SHOULD be
    normalized according to Unicode normalization form C (NFC) [NFC].

  RFC 5280 4.2.1.4:
    Qualifier ::= CHOICE {
         cPSuri           CPSuri,
         userNotice       UserNotice }

    CPSuri ::= IA5String

    UserNotice ::= SEQUENCE {
         noticeRef        NoticeReference OPTIONAL,
         explicitText     DisplayText OPTIONAL }

    NoticeReference ::= SEQUENCE {
         organization     DisplayText,
         noticeNumbers    SEQUENCE OF INTEGER }
  -/
  | userNotice (noticeRef : Option NoticeReference) (explicitText : Option Str)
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
    PolicyQualifierInfo ::= SEQUENCE {
         policyQualifierId  PolicyQualifierId,
         qualifier          ANY DEFINED BY policyQualifierId }

    -- Implementations that recognize additional policy qualifiers MUST
    -- augment the following definition for PolicyQualifierId

    PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )
  -/
  | other (id : Oid) (qualifier : Node)
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  The certificate policies extension contains a sequence of one or more
  policy information terms, each of which consists of an object
  identifier (OID) and optional qualifiers.  Optional qualifiers, which
  MAY be present, are not expected to change the definition of the
  policy.  A certificate policy OID MUST NOT appear more than once in a
  certificate policies extension.

RFC 5280 4.2.1.4:
  certificatePolicies ::= SEQUENCE SIZE (1..MAX) OF PolicyInformation

  PolicyInformation ::= SEQUENCE {
       policyIdentifier   CertPolicyId,
       policyQualifiers   SEQUENCE SIZE (1..MAX) OF
                               PolicyQualifierInfo OPTIONAL }

  CertPolicyId ::= OBJECT IDENTIFIER

RFC 5280 4.2.1.4:
  PolicyQualifierInfo ::= SEQUENCE {
       policyQualifierId  PolicyQualifierId,
       qualifier          ANY DEFINED BY policyQualifierId }

  -- policyQualifierIds for Internet policy qualifiers

  id-qt          OBJECT IDENTIFIER ::=  { id-pkix 2 }
  id-qt-cps      OBJECT IDENTIFIER ::=  { id-qt 1 }
  id-qt-unotice  OBJECT IDENTIFIER ::=  { id-qt 2 }

  PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )
-/
structure PolicyInformation where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
    The certificate policies extension contains a sequence of one or more
    policy information terms, each of which consists of an object
    identifier (OID) and optional qualifiers.  Optional qualifiers, which
    MAY be present, are not expected to change the definition of the
    policy.  A certificate policy OID MUST NOT appear more than once in a
    certificate policies extension.

  RFC 5280 4.2.1.4:
    certificatePolicies ::= SEQUENCE SIZE (1..MAX) OF PolicyInformation

    PolicyInformation ::= SEQUENCE {
         policyIdentifier   CertPolicyId,
         policyQualifiers   SEQUENCE SIZE (1..MAX) OF
                                 PolicyQualifierInfo OPTIONAL }

    CertPolicyId ::= OBJECT IDENTIFIER
  -/
  policyIdentifier : Oid
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
    The certificate policies extension contains a sequence of one or more
    policy information terms, each of which consists of an object
    identifier (OID) and optional qualifiers.  Optional qualifiers, which
    MAY be present, are not expected to change the definition of the
    policy.  A certificate policy OID MUST NOT appear more than once in a
    certificate policies extension.

  RFC 5280 4.2.1.4:
    certificatePolicies ::= SEQUENCE SIZE (1..MAX) OF PolicyInformation

    PolicyInformation ::= SEQUENCE {
         policyIdentifier   CertPolicyId,
         policyQualifiers   SEQUENCE SIZE (1..MAX) OF
                                 PolicyQualifierInfo OPTIONAL }

    CertPolicyId ::= OBJECT IDENTIFIER
  -/
  policyQualifiers : Option (List PolicyQualifier)
  deriving Repr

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
structure GeneralSubtree where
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
  base : GeneralName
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

  RFC 5280 4.2.1.10:
    Within this profile, the minimum and maximum fields are not used with
    any name forms, thus, the minimum MUST be zero, and maximum MUST be
    absent.  However, if an application encounters a critical name
    constraints extension that specifies other values for minimum or
    maximum for a name form that appears in a subsequent certificate, the
    application MUST either process these fields or reject the
    certificate.
  -/
  minimum : Nat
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

  RFC 5280 4.2.1.10:
    Within this profile, the minimum and maximum fields are not used with
    any name forms, thus, the minimum MUST be zero, and maximum MUST be
    absent.  However, if an application encounters a critical name
    constraints extension that specifies other values for minimum or
    maximum for a name form that appears in a subsequent certificate, the
    application MUST either process these fields or reject the
    certificate.
  -/
  maximum : Option Nat
  deriving Repr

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

RFC 5280 4.2.1.13:
  When the distributionPoint field is present, it contains either a
  SEQUENCE of general names or a single value, nameRelativeToCRLIssuer.
  If the DistributionPointName contains multiple values, each name
  describes a different mechanism to obtain the same CRL.  For example,
  the same CRL could be available for retrieval through both LDAP and
  HTTP.
-/
inductive DistributionPointName where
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
  -/
  | fullName (names : List GeneralName)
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
  | nameRelativeToCRLIssuer (rdn : RDN)
  deriving Repr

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

RFC 5280 4.2.1.13:
  ReasonFlags ::= BIT STRING {
       unused                  (0),
       keyCompromise           (1),
       cACompromise            (2),
       affiliationChanged      (3),
       superseded              (4),
       cessationOfOperation    (5),
       certificateHold         (6),
       privilegeWithdrawn      (7),
       aACompromise            (8) }
-/
structure DistributionPoint where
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
    When the distributionPoint field is present, it contains either a
    SEQUENCE of general names or a single value, nameRelativeToCRLIssuer.
    If the DistributionPointName contains multiple values, each name
    describes a different mechanism to obtain the same CRL.  For example,
    the same CRL could be available for retrieval through both LDAP and
    HTTP.
  -/
  distributionPoint : Option DistributionPointName
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
    If the DistributionPoint omits the reasons field, the CRL MUST
    include revocation information for all reasons.  This profile
    RECOMMENDS against segmenting CRLs by reason code.  When a conforming
    CA includes a cRLDistributionPoints extension in a certificate, it
    MUST include at least one DistributionPoint that points to a CRL that
    covers the certificate for all reasons.

  RFC 5280 4.2.1.13:
    ReasonFlags ::= BIT STRING {
         unused                  (0),
         keyCompromise           (1),
         cACompromise            (2),
         affiliationChanged      (3),
         superseded              (4),
         cessationOfOperation    (5),
         certificateHold         (6),
         privilegeWithdrawn      (7),
         aACompromise            (8) }
  -/
  reasons : Option (List Bool)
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
    The cRLIssuer identifies the entity that signs and issues the CRL.
    If present, the cRLIssuer MUST only contain the distinguished name
    (DN) from the issuer field of the CRL to which the DistributionPoint
    is pointing.  The encoding of the name in the cRLIssuer field MUST be
    exactly the same as the encoding in issuer field of the CRL.  If the
    cRLIssuer field is included and the DN in that field does not
    correspond to an X.500 or LDAP directory entry where CRL is located,
    then conforming CAs MUST include the distributionPoint field.
  -/
  cRLIssuer : Option (List GeneralName)
  deriving Repr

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
  Each entry in the sequence AuthorityInfoAccessSyntax describes the
  format and location of additional information provided by the issuer
  of the certificate in which this extension appears.  The type and
  format of the information are specified by the accessMethod field;
  the accessLocation field specifies the location of the information.
  The retrieval mechanism may be implied by the accessMethod or
  specified by accessLocation.
-/
structure AccessDescription where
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
  -/
  accessMethod : Oid
  /- RFC text (verbatim):
  RFC 5280 4.2.2.1:
    Each entry in the sequence AuthorityInfoAccessSyntax describes the
    format and location of additional information provided by the issuer
    of the certificate in which this extension appears.  The type and
    format of the information are specified by the accessMethod field;
    the accessLocation field specifies the location of the information.
    The retrieval mechanism may be implied by the accessMethod or
    specified by accessLocation.
  -/
  accessLocation : GeneralName
  deriving Repr

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  Attribute               ::= SEQUENCE {
        type             AttributeType,
        values    SET OF AttributeValue }
              -- at least one value is required

  AttributeType           ::= OBJECT IDENTIFIER

  AttributeValue          ::= ANY -- DEFINED BY AttributeType

RFC 5280 4.2.1.8:
  id-ce-subjectDirectoryAttributes OBJECT IDENTIFIER ::=  { id-ce 9 }

  SubjectDirectoryAttributes ::= SEQUENCE SIZE (1..MAX) OF Attribute
-/
/-- Attribute (Appendix A.1): SET OF AttributeValue, at least one value. -/
structure Attribute where
  /- RFC text (verbatim):
  RFC 5280 Appendix A.1:
    Attribute               ::= SEQUENCE {
          type             AttributeType,
          values    SET OF AttributeValue }
                -- at least one value is required

    AttributeType           ::= OBJECT IDENTIFIER

    AttributeValue          ::= ANY -- DEFINED BY AttributeType
  -/
  type : Oid
  /- RFC text (verbatim):
  RFC 5280 Appendix A.1:
    Attribute               ::= SEQUENCE {
          type             AttributeType,
          values    SET OF AttributeValue }
                -- at least one value is required

    AttributeType           ::= OBJECT IDENTIFIER

    AttributeValue          ::= ANY -- DEFINED BY AttributeType
  -/
  values : List Node
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  Qualifier ::= CHOICE {
       cPSuri           CPSuri,
       userNotice       UserNotice }

  CPSuri ::= IA5String

  UserNotice ::= SEQUENCE {
       noticeRef        NoticeReference OPTIONAL,
       explicitText     DisplayText OPTIONAL }

  NoticeReference ::= SEQUENCE {
       organization     DisplayText,
       noticeNumbers    SEQUENCE OF INTEGER }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def NoticeReference.der (n : NoticeReference) : Node :=
  seqDer [n.organization.der, seqDer (n.noticeNumbers.map intDer)]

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

RFC 5280 4.2.1.4:
  Qualifier ::= CHOICE {
       cPSuri           CPSuri,
       userNotice       UserNotice }

  CPSuri ::= IA5String

  UserNotice ::= SEQUENCE {
       noticeRef        NoticeReference OPTIONAL,
       explicitText     DisplayText OPTIONAL }

  NoticeReference ::= SEQUENCE {
       organization     DisplayText,
       noticeNumbers    SEQUENCE OF INTEGER }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def PolicyQualifier.der : PolicyQualifier → Node
  | .cps u => seqDer [oidDer oidQtCps, Str.der ⟨.ia5, u⟩]
  | .userNotice r t => seqDer [oidDer oidQtUnotice, seqDer (optDer r NoticeReference.der ++ optDer t Str.der)]
  | .other o q => seqDer [oidDer o, q]

/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  certificatePolicies ::= SEQUENCE SIZE (1..MAX) OF PolicyInformation

  PolicyInformation ::= SEQUENCE {
       policyIdentifier   CertPolicyId,
       policyQualifiers   SEQUENCE SIZE (1..MAX) OF
                               PolicyQualifierInfo OPTIONAL }

  CertPolicyId ::= OBJECT IDENTIFIER

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def PolicyInformation.der (p : PolicyInformation) : Node :=
  seqDer ([oidDer p.policyIdentifier] ++ optDer p.policyQualifiers (fun qs => seqDer (qs.map PolicyQualifier.der)))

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

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
-- Also ITU-T X.690 clause 11.5 (not an RFC; its text is not quoted here).
/-- GeneralSubtree: minimum [0] BaseDistance DEFAULT 0, maximum [1] OPTIONAL. -/
def GeneralSubtree.der (s : GeneralSubtree) : Node :=
  seqDer ([s.base.der] ++ (if s.minimum = 0 then [] else [.prim (Tag.ctx 0) (intContent s.minimum)]) ++
    optDer s.maximum (fun m => .prim (Tag.ctx 1) (intContent m)))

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

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def DistributionPointName.der : DistributionPointName → Node
  | .fullName gs => .cons (Tag.ctx 0) (generalNamesChildren gs)
  | .nameRelativeToCRLIssuer r => .cons (Tag.ctx 1) (r.map ATV.der)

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

RFC 5280 4.2.1.13:
  ReasonFlags ::= BIT STRING {
       unused                  (0),
       keyCompromise           (1),
       cACompromise            (2),
       affiliationChanged      (3),
       superseded              (4),
       cessationOfOperation    (5),
       certificateHold         (6),
       privilegeWithdrawn      (7),
       aACompromise            (8) }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
-- Also ITU-T X.690 clause 11.2.2 (not an RFC; its text is not quoted here).
/-- distributionPoint [0] is explicit (DistributionPointName is a CHOICE). -/
def DistributionPoint.der (d : DistributionPoint) : Node :=
  seqDer (optDer d.distributionPoint (fun n => .cons (Tag.ctx 0) [n.der]) ++
    optDer d.reasons (fun r => .prim (Tag.ctx 1) (bitContent r)) ++
    optDer d.cRLIssuer (fun g => .cons (Tag.ctx 2) (generalNamesChildren g)))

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

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def AccessDescription.der (a : AccessDescription) : Node := seqDer [oidDer a.accessMethod, a.accessLocation.der]

end

end X509Spec

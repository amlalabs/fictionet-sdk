import X509.Spec.ProtoSpec

section

namespace X509Spec

open Classical

noncomputable section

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

RFC 5280 4.2.1.4:
  DisplayText ::= CHOICE {
       ia5String        IA5String      (SIZE (1..200)),
       visibleString    VisibleString  (SIZE (1..200)),
       bmpString        BMPString      (SIZE (1..200)),
       utf8String       UTF8String     (SIZE (1..200)) }

RFC 5280 4.2.1.4:
  Note: While the explicitText has a maximum size of 200 characters,
  some non-conforming CAs exceed this limit.  Therefore, certificate
  users SHOULD gracefully handle explicitText with more than 200
  characters.

RFC 5280 Appendix A.2:
  PolicyQualifierInfo ::= SEQUENCE {
       policyQualifierId  PolicyQualifierId,
       qualifier          ANY DEFINED BY policyQualifierId }

  -- Implementations that recognize additional policy qualifiers MUST
  -- augment the following definition for PolicyQualifierId

  PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )
-/
def PolicyQualifier.Syntax : PolicyQualifier → Prop
  | .cps _ => True
  | .userNotice r t =>
    (∀ n, r = some n → isDisplayText n.organization.kind ∧ n.organization.SizeIn 1 (some 200)) ∧
    (∀ s, t = some s → isDisplayText s.kind ∧ s.SizeIn 1 none)
  | .other o _ => o.valid ∧ o ≠ oidQtCps ∧ o ≠ oidQtUnotice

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

RFC 5280 4.2.1.6:
  GeneralNames ::= SEQUENCE SIZE (1..MAX) OF GeneralName

RFC 5280 4.1.2.4:
  RelativeDistinguishedName ::=
    SET SIZE (1..MAX) OF AttributeTypeAndValue
-/
-- Also ITU-T X.690 clause 11.2.2 and clause 11.6 (not an RFC; its text is not quoted here).
def DistributionPoint.Syntax (d : DistributionPoint) : Prop :=
  (∀ n, d.distributionPoint = some n →
    match n with
    | .fullName gs => GeneralNamesSyntax gs
    | .nameRelativeToCRLIssuer r => RDN.Syntax r) ∧
  (∀ r, d.reasons = some r → Asn1Spec.BitStringContent true (bitContent r) r) ∧
  (∀ gs, d.cRLIssuer = some gs → GeneralNamesSyntax gs)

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
-/
def AccessDescription.Syntax (a : AccessDescription) : Prop := a.accessMethod.valid ∧ a.accessLocation.Syntax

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
def GeneralSubtreesSyntax (ts : List GeneralSubtree) : Prop := ts ≠ [] ∧ ∀ t ∈ ts, t.base.Syntax

/- RFC text (verbatim):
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

RFC 5280 4.2.1.4:
  Note: While the explicitText has a maximum size of 200 characters,
  some non-conforming CAs exceed this limit.  Therefore, certificate
  users SHOULD gracefully handle explicitText with more than 200
  characters.

RFC 5280 4.2.1.5:
  id-ce-policyMappings OBJECT IDENTIFIER ::=  { id-ce 33 }

  PolicyMappings ::= SEQUENCE SIZE (1..MAX) OF SEQUENCE {
       issuerDomainPolicy      CertPolicyId,
       subjectDomainPolicy     CertPolicyId }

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
  id-pe-subjectInfoAccess OBJECT IDENTIFIER ::= { id-pe 11 }

  SubjectInfoAccessSyntax  ::=
          SEQUENCE SIZE (1..MAX) OF AccessDescription

  AccessDescription  ::=  SEQUENCE {
          accessMethod          OBJECT IDENTIFIER,
          accessLocation        GeneralName  }
-/
-- Also ITU-T X.690 clause 11.2.2 and clause 11.6 (not an RFC; its text is not quoted here).
/-- Value constraints of each extension type: SIZE (1..MAX), valid OIDs,
named-bit trailing zeros, the SET OF order of attribute values, the
DirectoryString lower bound, and DisplayText SIZE (1..200) (Appendix A.2).
Only explicitText has its upper bound relaxed: "certificate users SHOULD
gracefully handle explicitText with more than 200 characters" (4.2.1.4), so
its 200-character bound is a profile rule (`CertRule.displayTextTooLong`).
NoticeReference.organization is also DisplayText and nothing relaxes its
bound, so an organization over 200 characters is not of the type. -/
def ExtValue.Syntax : ExtValue → Prop
  | .authorityKeyIdentifier _ i _ => ∀ gs, i = some gs → GeneralNamesSyntax gs
  | .subjectKeyIdentifier _ => True
  | .keyUsage bs => Asn1Spec.BitStringContent true (bitContent bs) bs
  | .certificatePolicies ps =>
    ps ≠ [] ∧ ∀ p ∈ ps, p.policyIdentifier.valid ∧
      ∀ qs, p.policyQualifiers = some qs → qs ≠ [] ∧ ∀ q ∈ qs, q.Syntax
  | .policyMappings ms => ms ≠ [] ∧ ∀ m ∈ ms, m.1.valid ∧ m.2.valid
  | .subjectAltName gs => GeneralNamesSyntax gs
  | .issuerAltName gs => GeneralNamesSyntax gs
  | .subjectDirectoryAttributes as =>
    as ≠ [] ∧ ∀ a ∈ as, a.type.valid ∧ a.values ≠ [] ∧ SetOfOrder .der a.values
  | .basicConstraints _ _ => True
  | .nameConstraints p e =>
    (∀ ts, p = some ts → GeneralSubtreesSyntax ts) ∧ (∀ ts, e = some ts → GeneralSubtreesSyntax ts)
  | .policyConstraints _ _ => True
  | .extKeyUsage ps => ps ≠ [] ∧ ∀ p ∈ ps, p.valid
  | .cRLDistributionPoints ds => ds ≠ [] ∧ ∀ d ∈ ds, d.Syntax
  | .inhibitAnyPolicy _ => True
  | .freshestCRL ds => ds ≠ [] ∧ ∀ d ∈ ds, d.Syntax
  | .authorityInfoAccess as => as ≠ [] ∧ ∀ a ∈ as, a.Syntax
  | .subjectInfoAccess as => as ≠ [] ∧ ∀ a ∈ as, a.Syntax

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

RFC 5280 4.1:
  Extension  ::=  SEQUENCE  {
       extnID      OBJECT IDENTIFIER,
       critical    BOOLEAN DEFAULT FALSE,
       extnValue   OCTET STRING
                   -- contains the DER encoding of an ASN.1 value
                   -- corresponding to the extension type identified
                   -- by extnID
       }
-/
-- Also ITU-T X.690 clause 10 and clause 11 (not an RFC; its text is not quoted here).
/-- `bytes` is the extnValue of extension `oid` carrying `v`. -/
def ExtDecodes (oid : Oid) (bytes : Bytes) (v : ExtValue) : Prop :=
  v.oid = oid ∧ v.Syntax ∧ v.der.IsDer held ∧ v.der.encode = bytes

/-! ### The decoded certificate -/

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
/-- The meaning of an extension's value: decoded when recognized, otherwise
opaque (only its octets, in `Extension.extnValue`). -/
inductive ExtnContent where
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
  -/
  | known (v : ExtValue)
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
  | opaque
  deriving Repr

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
-/
/-- A decoded certificate: every field, plus one content per extension, in
order. -/
structure Parsed where
  /- RFC text (verbatim):
  RFC 5280 4.1:
    Certificate  ::=  SEQUENCE  {
         tbsCertificate       TBSCertificate,
         signatureAlgorithm   AlgorithmIdentifier,
         signatureValue       BIT STRING  }
  -/
  cert : Certificate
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
  -/
  contents : List ExtnContent
  deriving Repr

/- No RFC rule: accessor for the tbsCertificate -/
def Parsed.tbs (p : Parsed) : TBSCertificate := p.cert.tbsCertificate

/- No RFC rule: accessor for the extensions, empty when the field is absent -/
def Parsed.extensions (p : Parsed) : List Extension := p.tbs.extensions.getD []

/- No RFC rule: pairs each extension with its decoded content -/
def Parsed.pairs (p : Parsed) : List (Extension × ExtnContent) := p.extensions.zip p.contents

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
-/
/-- Contents line up with the extensions: recognized ones decode, the rest
are opaque. -/
def ContentsMatch (R : Recognition) : List Extension → List ExtnContent → Prop
  | [], [] => True
  | e :: es, k :: ks =>
    (if e.extnID ∈ R.oids then ∃ v, k = .known v ∧ ExtDecodes e.extnID e.extnValue v else k = .opaque) ∧
    ContentsMatch R es ks
  | _, _ => False

/- RFC text (verbatim):
RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.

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
-/
/-- A decoded certificate that a DER certificate denotes under `R`. -/
def Parsed.Valid (R : Recognition) (p : Parsed) : Prop :=
  p.cert.Syntax ∧ ContentsMatch R p.extensions p.contents

/- RFC text (verbatim):
RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.

RFC 5280 4.1.1.3:
  The signatureValue field contains a digital signature computed upon
  the ASN.1 DER encoded tbsCertificate.  The ASN.1 DER encoded
  tbsCertificate is used as the input to the signature function.  This
  signature value is encoded as a BIT STRING and included in the
  signature field.  The details of this process are specified for each
  of the algorithms listed in [RFC3279], [RFC4055], and [RFC4491].
-/
def Parsed.encode (p : Parsed) : Bytes := p.cert.der.encode

/-! ### Lookups used by the rules -/

/- No RFC rule: lookup of a decoded extension value and its criticality -/
/-- The certificate carries extension value `v` with criticality `crit`. -/
def Parsed.Has (p : Parsed) (crit : Bool) (v : ExtValue) : Prop :=
  ∃ e, (e, ExtnContent.known v) ∈ p.pairs ∧ e.critical = crit

/- No RFC rule: lookup of a decoded extension value, any criticality -/
def Parsed.HasV (p : Parsed) (v : ExtValue) : Prop := ∃ crit, p.Has crit v

/- No RFC rule: lookup of an extension by OID -/
def Parsed.HasOid (p : Parsed) (o : Oid) : Prop := ∃ e ∈ p.extensions, e.extnID = o

/- No RFC rule: lookup of a critical extension by OID -/
/-- Some extension with this OID is marked critical. -/
def Parsed.CriticalOid (p : Parsed) (o : Oid) : Prop := ∃ e ∈ p.extensions, e.extnID = o ∧ e.critical = true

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

RFC 5280 4.2.1.9:
  The cA boolean indicates whether the certified public key may be used
  to verify certificate signatures.  If the cA boolean is not asserted,
  then the keyCertSign bit in the key usage extension MUST NOT be
  asserted.  If the basic constraints extension is not present in a
  version 3 certificate, or the extension is present but the cA boolean
  is not asserted, then the certified public key MUST NOT be used to
  verify certificate signatures.
-/
def Parsed.isCA (p : Parsed) : Prop := ∃ pl, p.HasV (.basicConstraints true pl)

/- No RFC rule: lookup of the key usage extension -/
def Parsed.keyUsagePresent (p : Parsed) : Prop := ∃ bs, p.HasV (.keyUsage bs)

/- No RFC rule: lookup of one key usage bit -/
/-- Key usage bit `i` is asserted. -/
def Parsed.keyUsageBit (p : Parsed) (i : Nat) : Prop := ∃ bs, p.HasV (.keyUsage bs) ∧ bs.getD i false = true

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

RFC 5280 4.2.1.3:
  The keyCertSign bit is asserted when the subject public key is
  used for verifying signatures on public key certificates.  If the
  keyCertSign bit is asserted, then the cA bit in the basic
  constraints extension (Section 4.2.1.9) MUST also be asserted.
-/
def bitKeyCertSign : Nat := 5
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

RFC 5280 4.2.1.3:
  The cRLSign bit is asserted when the subject public key is used
  for verifying signatures on certificate revocation lists (e.g.,
  CRLs, delta CRLs, or ARLs).
-/
def bitCrlSign : Nat := 6

/- RFC text (verbatim):
RFC 5280 4.2.1.7:
  As with Section 4.2.1.6, this extension is used to associate Internet
  style identities with the certificate issuer.  Issuer alternative
  name MUST be encoded as in 4.2.1.6.  Issuer alternative names are not
  processed as part of the certification path validation algorithm in
  Section 6.  (That is, issuer alternative names are not used in name
  chaining and name constraints are not enforced.)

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
-/
/-- The general names of the subjectAltName and issuerAltName extensions,
the two whose names section 4.2.1.6 constrains ("Issuer alternative name
MUST be encoded as in 4.2.1.6", 4.2.1.7). -/
def Parsed.AltName (p : Parsed) (g : GeneralName) : Prop :=
  ∃ gs, (p.HasV (.subjectAltName gs) ∨ p.HasV (.issuerAltName gs)) ∧ g ∈ gs

/- No RFC rule: lookup of the subjectAltName general names -/
def Parsed.SubjectAltName (p : Parsed) (g : GeneralName) : Prop :=
  ∃ gs, p.HasV (.subjectAltName gs) ∧ g ∈ gs

/- No RFC rule: lookup of the permitted and excluded subtrees -/
def Parsed.Subtree (p : Parsed) (t : GeneralSubtree) : Prop :=
  ∃ pe ex, p.HasV (.nameConstraints pe ex) ∧ ((∃ ts, pe = some ts ∧ t ∈ ts) ∨ (∃ ts, ex = some ts ∧ t ∈ ts))

/- No RFC rule: lookup of the policy information terms -/
def Parsed.Policy (p : Parsed) (pi : PolicyInformation) : Prop :=
  ∃ ps, p.HasV (.certificatePolicies ps) ∧ pi ∈ ps

/- RFC text (verbatim):
RFC 5280 4.2.1.15:
  The same syntax is used for this extension and the
  cRLDistributionPoints extension, and is described in Section
  4.2.1.13.  The same conventions apply to both extensions.
-/
def Parsed.DistPoints (p : Parsed) (ds : List DistributionPoint) : Prop :=
  p.HasV (.cRLDistributionPoints ds) ∨ p.HasV (.freshestCRL ds)

/- No RFC rule: lookup of the general names at each place an extension carries them -/
/-- General name `g` appears at `site` in an extension with criticality
`crit`. -/
def Parsed.NameAt (p : Parsed) (crit : Bool) : NameSite → GeneralName → Prop
  | .altName, g => ∃ gs, (p.Has crit (.subjectAltName gs) ∨ p.Has crit (.issuerAltName gs)) ∧ g ∈ gs
  | .constraint, g =>
    ∃ pe ex t, p.Has crit (.nameConstraints pe ex) ∧
      ((∃ ts, pe = some ts ∧ t ∈ ts) ∨ (∃ ts, ex = some ts ∧ t ∈ ts)) ∧ t.base = g
  | .distributionPoint, g =>
    ∃ ds d gs, (p.Has crit (.cRLDistributionPoints ds) ∨ p.Has crit (.freshestCRL ds)) ∧ d ∈ ds ∧
      d.distributionPoint = some (.fullName gs) ∧ g ∈ gs
  | .crlIssuer, g =>
    ∃ ds d gs, (p.Has crit (.cRLDistributionPoints ds) ∨ p.Has crit (.freshestCRL ds)) ∧ d ∈ ds ∧
      d.cRLIssuer = some gs ∧ g ∈ gs
  | .authorityCertIssuer, g => ∃ k gs s, p.Has crit (.authorityKeyIdentifier k (some gs) s) ∧ g ∈ gs
  | .accessLocation, g =>
    ∃ ads a, (p.Has crit (.authorityInfoAccess ads) ∨ p.Has crit (.subjectInfoAccess ads)) ∧ a ∈ ads ∧
      a.accessLocation = g

/- No RFC rule: lookup of the attributes of the issuer and subject names -/
def Parsed.ATVs (p : Parsed) (a : ATV) : Prop :=
  (∃ r ∈ p.tbs.issuer, a ∈ r) ∨ (∃ r ∈ p.tbs.subject, a ∈ r)

/-! ### Naming attributes (4.1.2.4, Appendix A.1) -/

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  id-at OBJECT IDENTIFIER ::= { joint-iso-ccitt(2) ds(5) 4 }
-/
def idAt (n : Nat) : Oid := ⟨[2, 5, 4, n]⟩
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520name

  id-at-name                AttributeType ::= { id-at 41 }
  id-at-surname             AttributeType ::= { id-at  4 }
  id-at-givenName           AttributeType ::= { id-at 42 }
  id-at-initials            AttributeType ::= { id-at 43 }
  id-at-generationQualifier AttributeType ::= { id-at 44 }

  -- Naming attributes of type X520Name:
  --   X520name ::= DirectoryString (SIZE (1..ub-name))
  --
  -- Expanded to avoid parameterized type:
  X520name ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-name)),
        printableString   PrintableString (SIZE (1..ub-name)),
        universalString   UniversalString (SIZE (1..ub-name)),
        utf8String        UTF8String      (SIZE (1..ub-name)),
        bmpString         BMPString       (SIZE (1..ub-name)) }
-/
def oidAtName : Oid := idAt 41
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520name

  id-at-name                AttributeType ::= { id-at 41 }
  id-at-surname             AttributeType ::= { id-at  4 }
  id-at-givenName           AttributeType ::= { id-at 42 }
  id-at-initials            AttributeType ::= { id-at 43 }
  id-at-generationQualifier AttributeType ::= { id-at 44 }

  -- Naming attributes of type X520Name:
  --   X520name ::= DirectoryString (SIZE (1..ub-name))
  --
  -- Expanded to avoid parameterized type:
  X520name ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-name)),
        printableString   PrintableString (SIZE (1..ub-name)),
        universalString   UniversalString (SIZE (1..ub-name)),
        utf8String        UTF8String      (SIZE (1..ub-name)),
        bmpString         BMPString       (SIZE (1..ub-name)) }
-/
def oidAtSurname : Oid := idAt 4
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520name

  id-at-name                AttributeType ::= { id-at 41 }
  id-at-surname             AttributeType ::= { id-at  4 }
  id-at-givenName           AttributeType ::= { id-at 42 }
  id-at-initials            AttributeType ::= { id-at 43 }
  id-at-generationQualifier AttributeType ::= { id-at 44 }

  -- Naming attributes of type X520Name:
  --   X520name ::= DirectoryString (SIZE (1..ub-name))
  --
  -- Expanded to avoid parameterized type:
  X520name ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-name)),
        printableString   PrintableString (SIZE (1..ub-name)),
        universalString   UniversalString (SIZE (1..ub-name)),
        utf8String        UTF8String      (SIZE (1..ub-name)),
        bmpString         BMPString       (SIZE (1..ub-name)) }
-/
def oidAtGivenName : Oid := idAt 42
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520name

  id-at-name                AttributeType ::= { id-at 41 }
  id-at-surname             AttributeType ::= { id-at  4 }
  id-at-givenName           AttributeType ::= { id-at 42 }
  id-at-initials            AttributeType ::= { id-at 43 }
  id-at-generationQualifier AttributeType ::= { id-at 44 }

  -- Naming attributes of type X520Name:
  --   X520name ::= DirectoryString (SIZE (1..ub-name))
  --
  -- Expanded to avoid parameterized type:
  X520name ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-name)),
        printableString   PrintableString (SIZE (1..ub-name)),
        universalString   UniversalString (SIZE (1..ub-name)),
        utf8String        UTF8String      (SIZE (1..ub-name)),
        bmpString         BMPString       (SIZE (1..ub-name)) }
-/
def oidAtInitials : Oid := idAt 43

end

end X509Spec

end

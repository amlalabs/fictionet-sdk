import X509.Spec.Crl

section

set_option autoImplicit false

namespace X509Spec.Crl

open Classical

noncomputable section

/-! ## Part 1. Object identifiers -/

/- RFC text (verbatim):
RFC 5280 5.2.3:
   id-ce-cRLNumber OBJECT IDENTIFIER ::= { id-ce 20 }

   CRLNumber ::= INTEGER (0..MAX)
-/
def oidCrlNumber : Oid := idCe 20

/- RFC text (verbatim):
RFC 5280 5.3.1:
   id-ce-cRLReasons OBJECT IDENTIFIER ::= { id-ce 21 }

   -- reasonCode ::= { CRLReason }
-/
def oidCrlReasons : Oid := idCe 21

/- RFC text (verbatim):
RFC 5280 5.3.2:
   id-ce-invalidityDate OBJECT IDENTIFIER ::= { id-ce 24 }

   InvalidityDate ::=  GeneralizedTime
-/
def oidInvalidityDate : Oid := idCe 24

/- RFC text (verbatim):
RFC 5280 5.2.4:
   id-ce-deltaCRLIndicator OBJECT IDENTIFIER ::= { id-ce 27 }

   BaseCRLNumber ::= CRLNumber
-/
def oidDeltaCrlIndicator : Oid := idCe 27

/- RFC text (verbatim):
RFC 5280 5.2.5:
   id-ce-issuingDistributionPoint OBJECT IDENTIFIER ::= { id-ce 28 }
-/
def oidIssuingDistributionPoint : Oid := idCe 28

/- RFC text (verbatim):
RFC 5280 5.3.3:
   id-ce-certificateIssuer   OBJECT IDENTIFIER ::= { id-ce 29 }

   CertificateIssuer ::=     GeneralNames
-/
def oidCertificateIssuer : Oid := idCe 29

/- RFC text (verbatim):
RFC 5280 5.2:
   The extensions defined by ANSI X9, ISO/IEC, and ITU-T for X.509 v2
   CRLs [X.509] [X9.55] provide methods for associating additional
   attributes with CRLs.  The X.509 v2 CRL format also allows
   communities to define private extensions to carry information unique
   to those communities.  Each extension in a CRL may be designated as
   critical or non-critical.  If a CRL contains a critical extension
   that the application cannot process, then the application MUST NOT
   use that CRL to determine the status of certificates.  However,
   applications may ignore unrecognized non-critical extensions.  The
   following subsections present those extensions used within Internet
   CRLs.  Communities may elect to include extensions in CRLs that are
   not defined in this specification.  However, caution should be
   exercised in adopting any critical extensions in CRLs that might be
   used in a general context.

RFC 5280 5.2.1:
   The syntax for this CRL extension is defined in Section 4.2.1.1.

RFC 5280 5.2.2:
   The OID and syntax for this CRL extension are defined in Section
   4.2.1.7.

RFC 5280 5.2.6:
   id-ce-freshestCRL OBJECT IDENTIFIER ::=  { id-ce 46 }

   FreshestCRL ::= CRLDistributionPoints

RFC 5280 5.2.7:
   This section defines the use of the Authority Information Access
   extension in a CRL.  The syntax and semantics defined in Section
   4.2.2.1 for the certificate extension are also used for the CRL
   extension.
-/
/-- The CRL extensions section 5.2 defines. -/
def knownCrlExtensionOids : List Oid :=
  [oidAuthorityKeyIdentifier, oidIssuerAltName, oidCrlNumber, oidDeltaCrlIndicator,
   oidIssuingDistributionPoint, oidFreshestCrl, oidAuthorityInfoAccess]

/- RFC text (verbatim):
RFC 5280 5.3:
   The CRL entry extensions defined by ISO/IEC, ITU-T, and ANSI X9 for
   X.509 v2 CRLs provide methods for associating additional attributes
   with CRL entries [X.509] [X9.55].  The X.509 v2 CRL format also
   allows communities to define private CRL entry extensions to carry
   information unique to those communities.  Each extension in a CRL
   entry may be designated as critical or non-critical.  If a CRL
   contains a critical CRL entry extension that the application cannot
   process, then the application MUST NOT use that CRL to determine the
   status of any certificates.  However, applications may ignore
   unrecognized non-critical CRL entry extensions.

RFC 5280 5.3:
   The following subsections present recommended extensions used within
   Internet CRL entries and standard locations for information.
   Communities may elect to use additional CRL entry extensions;
   however, caution should be exercised in adopting any critical CRL
   entry extensions in CRLs that might be used in a general context.
-/
/-- The CRL entry extensions section 5.3 defines. -/
def knownEntryExtensionOids : List Oid := [oidCrlReasons, oidInvalidityDate, oidCertificateIssuer]


/- No RFC rule: the entry extensions, empty when absent -/
def RevokedCertificate.extensions (r : RevokedCertificate) : List Extension :=
  r.crlEntryExtensions.getD []

/- RFC text (verbatim):
RFC 5280 5.1:
   TBSCertList  ::=  SEQUENCE  {
        version                 Version OPTIONAL,
                                     -- if present, MUST be v2
        signature               AlgorithmIdentifier,
        issuer                  Name,
        thisUpdate              Time,
        nextUpdate              Time OPTIONAL,
        revokedCertificates     SEQUENCE OF SEQUENCE  {
             userCertificate         CertificateSerialNumber,
             revocationDate          Time,
             crlEntryExtensions      Extensions OPTIONAL
                                      -- if present, version MUST be v2
                                  }  OPTIONAL,
        crlExtensions           [0]  EXPLICIT Extensions OPTIONAL
                                      -- if present, version MUST be v2
                                  }

   -- Version, Time, CertificateSerialNumber, and Extensions
   -- are all defined in the ASN.1 in Section 4.1

   -- AlgorithmIdentifier is defined in Section 4.1.1.2

RFC 5280 4.1:
   Time ::= CHOICE {
        utcTime        UTCTime,
        generalTime    GeneralizedTime }

RFC 5280 4.1:
   Extensions  ::=  SEQUENCE SIZE (1..MAX) OF Extension

   Extension  ::=  SEQUENCE  {
        extnID      OBJECT IDENTIFIER,
        critical    BOOLEAN DEFAULT FALSE,
        extnValue   OCTET STRING
                    -- contains the DER encoding of an ASN.1 value
                    -- corresponding to the extension type identified
                    -- by extnID
        }

RFC 5280 5.1.2.4:
   Where encoded as UTCTime, thisUpdate MUST be specified and
   interpreted as defined in Section 4.1.2.5.1.  Where encoded as
   GeneralizedTime, thisUpdate MUST be specified and interpreted as
   defined in Section 4.1.2.5.2.

RFC 5280 5.1.2.7:
   This field may only appear if the version is 2 (Section 5.1.2.1).  If
   present, this field is a sequence of one or more CRL extensions.  CRL
   extensions are discussed in Section 5.2.
-/
/-- The value constraints of the ASN.1 types that the encoding does not
carry: valid OIDs, Extensions SIZE (1..MAX) for both extension lists, the
SET OF order of each RDN, the time forms of 4.1.2.5.1 and 4.1.2.5.2
(`Time.Syntax`), and DER well-formedness of every TLV. -/
def CertificateList.Syntax (c : CertificateList) : Prop :=
  let t := c.tbsCertList
  t.signature.algorithm.valid ∧ c.signatureAlgorithm.algorithm.valid ∧
  t.issuer.Syntax ∧ t.thisUpdate.Syntax ∧ (∀ n, t.nextUpdate = some n → n.Syntax) ∧
  (∀ rs, t.revokedCertificates = some rs → ∀ r ∈ rs, r.revocationDate.Syntax ∧
    ∀ es, r.crlEntryExtensions = some es → es ≠ [] ∧ ∀ e ∈ es, e.extnID.valid) ∧
  (∀ es, t.crlExtensions = some es → es ≠ [] ∧ ∀ e ∈ es, e.extnID.valid) ∧
  c.der.IsDer held

/- RFC text (verbatim):
RFC 5280 5.1:
   The X.509 v2 CRL syntax is as follows.  For signature calculation,
   the data that is to be signed is ASN.1 DER encoded.  ASN.1 DER
   encoding is a tag, length, value encoding system for each element.
-/
/-- The input is the encoding of the CRL `c`. -/
def CrlDenotes (input : Bytes) (c : CertificateList) : Prop := c.Syntax ∧ c.der.encode = input

/- RFC text (verbatim):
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

RFC 5280 6.3.2:
      (a)  reasons_mask:  This variable contains the set of revocation
           reasons supported by the CRLs and delta CRLs processed so
           far.  The legal members of the set are the possible
           revocation reason values minus unspecified: keyCompromise,
           cACompromise, affiliationChanged, superseded,
           cessationOfOperation, certificateHold, privilegeWithdrawn,
           and aACompromise.  The special value all-reasons is used to
           denote the set of all legal members.  This variable is
           initialized to the empty set.
-/
/-- The ReasonFlags bit naming the same reason. unspecified and
removeFromCRL have none. -/
def CRLReason.flagBit : CRLReason → Option Nat
  | .unspecified => none
  | .keyCompromise => some 1
  | .cACompromise => some 2
  | .affiliationChanged => some 3
  | .superseded => some 4
  | .cessationOfOperation => some 5
  | .certificateHold => some 6
  | .removeFromCRL => none
  | .privilegeWithdrawn => some 7
  | .aACompromise => some 8

/- RFC text (verbatim):
RFC 5280 5.2.5:
   The syntax and semantics for the distributionPoint field are the same
   as for the distributionPoint field in the cRLDistributionPoints
   extension (Section 4.2.1.13).  If the distributionPoint field is
   present, then it MUST include at least one of names from the
   corresponding distributionPoint field of the cRLDistributionPoints

   extension of every certificate that is within the scope of this CRL.
   The identical encoding MUST be used in the distributionPoint fields
   of the certificate and the CRL.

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
/-- The DistributionPointName syntax of 4.2.1.13 and ReasonFlags without
trailing zero bits (a named bit list). -/
def IssuingDistributionPoint.Syntax (i : IssuingDistributionPoint) : Prop :=
  (∀ n, i.distributionPoint = some n →
    match n with
    | .fullName gs => GeneralNamesSyntax gs
    | .nameRelativeToCRLIssuer r => RDN.Syntax r) ∧
  (∀ r, i.onlySomeReasons = some r → Asn1Spec.BitStringContent true (bitContent r) r)

/- RFC text (verbatim):
RFC 5280 5.2.3:
   id-ce-cRLNumber OBJECT IDENTIFIER ::= { id-ce 20 }

RFC 5280 5.2.4:
   id-ce-deltaCRLIndicator OBJECT IDENTIFIER ::= { id-ce 27 }

RFC 5280 5.2.5:
   id-ce-issuingDistributionPoint OBJECT IDENTIFIER ::= { id-ce 28 }

RFC 5280 5.2.6:
   id-ce-freshestCRL OBJECT IDENTIFIER ::=  { id-ce 46 }
-/
def CrlExtValue.oid : CrlExtValue → Oid
  | .authorityKeyIdentifier .. => oidAuthorityKeyIdentifier
  | .issuerAltName .. => oidIssuerAltName
  | .crlNumber .. => oidCrlNumber
  | .deltaCrlIndicator .. => oidDeltaCrlIndicator
  | .issuingDistributionPoint .. => oidIssuingDistributionPoint
  | .freshestCRL .. => oidFreshestCrl
  | .authorityInfoAccess .. => oidAuthorityInfoAccess

/- RFC text (verbatim):
RFC 5280 5.2.3:
   CRLNumber ::= INTEGER (0..MAX)

RFC 5280 5.2.4:
   BaseCRLNumber ::= CRLNumber

RFC 5280 5.2.1:
   The syntax for this CRL extension is defined in Section 4.2.1.1.

RFC 5280 5.2.2:
   The OID and syntax for this CRL extension are defined in Section
   4.2.1.7.

RFC 5280 5.2.6:
   The same syntax is used for this extension as the
   cRLDistributionPoints certificate extension, and is described in
   Section 4.2.1.13.  However, only the distribution point field is
   meaningful in this context.  The reasons and cRLIssuer fields MUST be
   omitted from this CRL extension.

RFC 5280 5.2.7:
   This section defines the use of the Authority Information Access
   extension in a CRL.  The syntax and semantics defined in Section
   4.2.2.1 for the certificate extension are also used for the CRL
   extension.
-/
/-- CRLNumber ::= INTEGER (0..MAX), and BaseCRLNumber ::= CRLNumber; the
other values have the constraints of their types. -/
def CrlExtValue.Syntax : CrlExtValue → Prop
  | .authorityKeyIdentifier k i s => (ExtValue.authorityKeyIdentifier k i s).Syntax
  | .issuerAltName gs => (ExtValue.issuerAltName gs).Syntax
  | .crlNumber n => 0 ≤ n
  | .deltaCrlIndicator n => 0 ≤ n
  | .issuingDistributionPoint i => i.Syntax
  | .freshestCRL ds => (ExtValue.freshestCRL ds).Syntax
  | .authorityInfoAccess as => (ExtValue.authorityInfoAccess as).Syntax

/- RFC text (verbatim):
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
/-- `bytes` is the extnValue of CRL extension `oid` carrying `v`. -/
def CrlExtDecodes (oid : Oid) (bytes : Bytes) (v : CrlExtValue) : Prop :=
  v.oid = oid ∧ v.Syntax ∧ v.der.IsDer held ∧ v.der.encode = bytes

/- RFC text (verbatim):
RFC 5280 5.3.1:
   id-ce-cRLReasons OBJECT IDENTIFIER ::= { id-ce 21 }

RFC 5280 5.3.2:
   id-ce-invalidityDate OBJECT IDENTIFIER ::= { id-ce 24 }

RFC 5280 5.3.3:
   id-ce-certificateIssuer   OBJECT IDENTIFIER ::= { id-ce 29 }
-/
def EntryExtValue.oid : EntryExtValue → Oid
  | .reasonCode .. => oidCrlReasons
  | .invalidityDate .. => oidInvalidityDate
  | .certificateIssuer .. => oidCertificateIssuer

/- RFC text (verbatim):
RFC 5280 5.3.2:
   The GeneralizedTime values included in this field MUST be expressed
   in Greenwich Mean Time (Zulu), and MUST be specified and interpreted
   as defined in Section 4.1.2.5.2.

RFC 5280 5.3.3:
   id-ce-certificateIssuer   OBJECT IDENTIFIER ::= { id-ce 29 }

   CertificateIssuer ::=     GeneralNames
-/
def EntryExtValue.Syntax : EntryExtValue → Prop
  | .reasonCode _ => True
  | .invalidityDate d => DateTime.Valid d
  | .certificateIssuer gs => GeneralNamesSyntax gs

/- RFC text (verbatim):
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
/-- `bytes` is the extnValue of CRL entry extension `oid` carrying `v`. -/
def EntryExtDecodes (oid : Oid) (bytes : Bytes) (v : EntryExtValue) : Prop :=
  v.oid = oid ∧ v.Syntax ∧ v.der.IsDer held ∧ v.der.encode = bytes

/-! ## Part 4. The decoded CRL -/

/- RFC text (verbatim):
RFC 5280 5.2:
   The extensions defined by ANSI X9, ISO/IEC, and ITU-T for X.509 v2
   CRLs [X.509] [X9.55] provide methods for associating additional
   attributes with CRLs.  The X.509 v2 CRL format also allows
   communities to define private extensions to carry information unique
   to those communities.  Each extension in a CRL may be designated as
   critical or non-critical.  If a CRL contains a critical extension
   that the application cannot process, then the application MUST NOT
   use that CRL to determine the status of certificates.  However,
   applications may ignore unrecognized non-critical extensions.  The
   following subsections present those extensions used within Internet
   CRLs.  Communities may elect to include extensions in CRLs that are
   not defined in this specification.  However, caution should be
   exercised in adopting any critical extensions in CRLs that might be
   used in a general context.
-/
/-- A CRL extension's meaning: decoded when recognized, otherwise opaque. -/
inductive CrlExtnContent where
  /- RFC text (verbatim):
RFC 5280 5.2:
   The extensions defined by ANSI X9, ISO/IEC, and ITU-T for X.509 v2
   CRLs [X.509] [X9.55] provide methods for associating additional
   attributes with CRLs.  The X.509 v2 CRL format also allows
   communities to define private extensions to carry information unique
   to those communities.  Each extension in a CRL may be designated as
   critical or non-critical.  If a CRL contains a critical extension
   that the application cannot process, then the application MUST NOT
   use that CRL to determine the status of certificates.  However,
   applications may ignore unrecognized non-critical extensions.  The
   following subsections present those extensions used within Internet
   CRLs.  Communities may elect to include extensions in CRLs that are
   not defined in this specification.  However, caution should be
   exercised in adopting any critical extensions in CRLs that might be
   used in a general context.
  -/
  | known (v : CrlExtValue)
  /- RFC text (verbatim):
RFC 5280 5.2:
   The extensions defined by ANSI X9, ISO/IEC, and ITU-T for X.509 v2
   CRLs [X.509] [X9.55] provide methods for associating additional
   attributes with CRLs.  The X.509 v2 CRL format also allows
   communities to define private extensions to carry information unique
   to those communities.  Each extension in a CRL may be designated as
   critical or non-critical.  If a CRL contains a critical extension
   that the application cannot process, then the application MUST NOT
   use that CRL to determine the status of certificates.  However,
   applications may ignore unrecognized non-critical extensions.  The
   following subsections present those extensions used within Internet
   CRLs.  Communities may elect to include extensions in CRLs that are
   not defined in this specification.  However, caution should be
   exercised in adopting any critical extensions in CRLs that might be
   used in a general context.
  -/
  | opaque
  deriving Repr

/- RFC text (verbatim):
RFC 5280 5.3:
   The CRL entry extensions defined by ISO/IEC, ITU-T, and ANSI X9 for
   X.509 v2 CRLs provide methods for associating additional attributes
   with CRL entries [X.509] [X9.55].  The X.509 v2 CRL format also
   allows communities to define private CRL entry extensions to carry
   information unique to those communities.  Each extension in a CRL
   entry may be designated as critical or non-critical.  If a CRL
   contains a critical CRL entry extension that the application cannot
   process, then the application MUST NOT use that CRL to determine the
   status of any certificates.  However, applications may ignore
   unrecognized non-critical CRL entry extensions.
-/
/-- A CRL entry extension's meaning: decoded when recognized, otherwise
opaque. -/
inductive EntryExtnContent where
  /- RFC text (verbatim):
RFC 5280 5.3:
   The CRL entry extensions defined by ISO/IEC, ITU-T, and ANSI X9 for
   X.509 v2 CRLs provide methods for associating additional attributes
   with CRL entries [X.509] [X9.55].  The X.509 v2 CRL format also
   allows communities to define private CRL entry extensions to carry
   information unique to those communities.  Each extension in a CRL
   entry may be designated as critical or non-critical.  If a CRL
   contains a critical CRL entry extension that the application cannot
   process, then the application MUST NOT use that CRL to determine the
   status of any certificates.  However, applications may ignore
   unrecognized non-critical CRL entry extensions.
  -/
  | known (v : EntryExtValue)
  /- RFC text (verbatim):
RFC 5280 5.3:
   The CRL entry extensions defined by ISO/IEC, ITU-T, and ANSI X9 for
   X.509 v2 CRLs provide methods for associating additional attributes
   with CRL entries [X.509] [X9.55].  The X.509 v2 CRL format also
   allows communities to define private CRL entry extensions to carry
   information unique to those communities.  Each extension in a CRL
   entry may be designated as critical or non-critical.  If a CRL
   contains a critical CRL entry extension that the application cannot
   process, then the application MUST NOT use that CRL to determine the
   status of any certificates.  However, applications may ignore
   unrecognized non-critical CRL entry extensions.
  -/
  | opaque
  deriving Repr

/- RFC text (verbatim):
RFC 5280 5.1.1.1:
   The first field in the sequence is the tbsCertList.  This field is
   itself a sequence containing the name of the issuer, issue date,
   issue date of the next list, the optional list of revoked
   certificates, and optional CRL extensions.  When there are no revoked
   certificates, the revoked certificates list is absent.  When one or
   more certificates are revoked, each entry on the revoked certificate
   list is defined by a sequence of user certificate serial number,
   revocation date, and optional CRL entry extensions.
-/
/-- A decoded CRL: every field, one content per CRL extension in order, and
for each entry one content per entry extension in order. -/
structure ParsedCrl where
  /- RFC text (verbatim):
RFC 5280 5.1.1:
   The CertificateList is a SEQUENCE of three required fields.  The
   fields are described in detail in the following subsections.
  -/
  crl : CertificateList
  /- RFC text (verbatim):
RFC 5280 5.1.2.7:
   This field may only appear if the version is 2 (Section 5.1.2.1).  If
   present, this field is a sequence of one or more CRL extensions.  CRL
   extensions are discussed in Section 5.2.
  -/
  contents : List CrlExtnContent
  /- RFC text (verbatim):
RFC 5280 5.1.2.6:
   When there are no revoked certificates, the revoked certificates list
   MUST be absent.  Otherwise, revoked certificates are listed by their
   serial numbers.  Certificates revoked by the CA are uniquely
   identified by the certificate serial number.  The date on which the
   revocation occurred is specified.  The time for revocationDate MUST
   be expressed as described in Section 5.1.2.4.  Additional information
   may be supplied in CRL entry extensions; CRL entry extensions are
   discussed in Section 5.3.
  -/
  entryContents : List (List EntryExtnContent)
  deriving Repr

/- No RFC rule: field access -/
def ParsedCrl.tbs (p : ParsedCrl) : TBSCertList := p.crl.tbsCertList

/- No RFC rule: the CRL extensions, empty when absent -/
def ParsedCrl.extensions (p : ParsedCrl) : List Extension := p.tbs.crlExtensions.getD []

/- No RFC rule: the CRL entries, empty when the list is absent -/
def ParsedCrl.entries (p : ParsedCrl) : List RevokedCertificate := p.tbs.revokedCertificates.getD []

/- No RFC rule: each CRL extension with its content -/
def ParsedCrl.pairs (p : ParsedCrl) : List (Extension × CrlExtnContent) := p.extensions.zip p.contents

/- No RFC rule: each entry with its extensions and their contents -/
def ParsedCrl.entryPairs (p : ParsedCrl) :
    List (RevokedCertificate × List (Extension × EntryExtnContent)) :=
  (p.entries.zip p.entryContents).map fun (r, ks) => (r, r.extensions.zip ks)

/- No RFC rule: the DER octets of the decoded CRL -/
def ParsedCrl.encode (p : ParsedCrl) : Bytes := p.crl.der.encode

/- No RFC rule: the three times of a CRL that 5.1.2.4 governs -/
def ParsedCrl.times (p : ParsedCrl) : List Time :=
  p.tbs.thisUpdate :: p.tbs.nextUpdate.toList ++ p.entries.map RevokedCertificate.revocationDate

/-! ## Part 5. What an application recognizes and processes (5, 5.2, 5.3) -/

/- RFC text (verbatim):
RFC 5280 5.2:
   The extensions defined by ANSI X9, ISO/IEC, and ITU-T for X.509 v2
   CRLs [X.509] [X9.55] provide methods for associating additional
   attributes with CRLs.  The X.509 v2 CRL format also allows
   communities to define private extensions to carry information unique
   to those communities.  Each extension in a CRL may be designated as
   critical or non-critical.  If a CRL contains a critical extension
   that the application cannot process, then the application MUST NOT
   use that CRL to determine the status of certificates.  However,
   applications may ignore unrecognized non-critical extensions.  The
   following subsections present those extensions used within Internet
   CRLs.  Communities may elect to include extensions in CRLs that are
   not defined in this specification.  However, caution should be
   exercised in adopting any critical extensions in CRLs that might be
   used in a general context.
-/
/-- The places in a CRL where a general name appears. -/
inductive CrlNameSite where
  /- RFC text (verbatim):
RFC 5280 5.2.2:
   The issuer alternative name extension allows additional identities to
   be associated with the issuer of the CRL.  Defined options include an
   electronic mail address (rfc822Name), a DNS name, an IP address, and
   a URI.  Multiple instances of a name form and multiple name forms may

   be included.  Whenever such identities are used, the issuer
   alternative name extension MUST be used; however, a DNS name MAY be
   represented in the issuer field using the domainComponent attribute
   as described in Section 4.1.2.4.
  -/
  | issuerAltName
  /- RFC text (verbatim):
RFC 5280 5.2.5:
   The syntax and semantics for the distributionPoint field are the same
   as for the distributionPoint field in the cRLDistributionPoints
   extension (Section 4.2.1.13).  If the distributionPoint field is
   present, then it MUST include at least one of names from the
   corresponding distributionPoint field of the cRLDistributionPoints

   extension of every certificate that is within the scope of this CRL.
   The identical encoding MUST be used in the distributionPoint fields
   of the certificate and the CRL.
  -/
  | issuingDistributionPoint
  /- RFC text (verbatim):
RFC 5280 5.2.6:
   The same syntax is used for this extension as the
   cRLDistributionPoints certificate extension, and is described in
   Section 4.2.1.13.  However, only the distribution point field is
   meaningful in this context.  The reasons and cRLIssuer fields MUST be
   omitted from this CRL extension.
  -/
  | freshestCrl
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   This section defines the use of the Authority Information Access
   extension in a CRL.  The syntax and semantics defined in Section
   4.2.2.1 for the certificate extension are also used for the CRL
   extension.
  -/
  | accessLocation
  /- RFC text (verbatim):
RFC 5280 5.3.3:
   This CRL entry extension identifies the certificate issuer associated
   with an entry in an indirect CRL, that is, a CRL that has the
   indirectCRL indicator set in its issuing distribution point
   extension.  When present, the certificate issuer CRL entry extension
   includes one or more names from the issuer field and/or issuer
   alternative name extension of the certificate that corresponds to the
   CRL entry.  If this extension is not present on the first entry in an
   indirect CRL, the certificate issuer defaults to the CRL issuer.  On

   subsequent entries in an indirect CRL, if this extension is not
   present, the certificate issuer for the entry is the same as that for
   the preceding entry.  This field is defined as follows:
  -/
  | certificateIssuer
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 5.2.5:
   The issuing distribution point is a critical CRL extension that
   identifies the CRL distribution point and scope for a particular CRL,
   and it indicates whether the CRL covers revocation for end entity
   certificates only, CA certificates only, attribute certificates only,
   or a limited set of reason codes.  Although the extension is
   critical, conforming implementations are not required to support this
   extension.  However, implementations that do not support this
   extension MUST either treat the status of any certificate not listed
   on this CRL as unknown or locate another CRL that does not contain
   any unrecognized critical extensions.

RFC 5280 5.2.5:
   IssuingDistributionPoint ::= SEQUENCE {
        distributionPoint          [0] DistributionPointName OPTIONAL,
        onlyContainsUserCerts      [1] BOOLEAN DEFAULT FALSE,
        onlyContainsCACerts        [2] BOOLEAN DEFAULT FALSE,
        onlySomeReasons            [3] ReasonFlags OPTIONAL,
        indirectCRL                [4] BOOLEAN DEFAULT FALSE,
        onlyContainsAttributeCerts [5] BOOLEAN DEFAULT FALSE }

        -- at most one of onlyContainsUserCerts, onlyContainsCACerts,
        -- and onlyContainsAttributeCerts may be set to TRUE.
-/
/-- The scope-narrowing fields of an issuing distribution point. -/
inductive IdpField where
  /- RFC text (verbatim):
RFC 5280 5.2.5:
        onlyContainsUserCerts      [1] BOOLEAN DEFAULT FALSE,
  -/
  | onlyContainsUserCerts
  /- RFC text (verbatim):
RFC 5280 5.2.5:
        onlyContainsCACerts        [2] BOOLEAN DEFAULT FALSE,
  -/
  | onlyContainsCACerts
  /- RFC text (verbatim):
RFC 5280 5.2.5:
        onlySomeReasons            [3] ReasonFlags OPTIONAL,
  -/
  | onlySomeReasons
  /- RFC text (verbatim):
RFC 5280 5.2.5:
        indirectCRL                [4] BOOLEAN DEFAULT FALSE,
  -/
  | indirectCRL
  /- RFC text (verbatim):
RFC 5280 5.2.5:
        onlyContainsAttributeCerts [5] BOOLEAN DEFAULT FALSE }
  -/
  | onlyContainsAttributeCerts
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 5.2.5:
   IssuingDistributionPoint ::= SEQUENCE {
        distributionPoint          [0] DistributionPointName OPTIONAL,
        onlyContainsUserCerts      [1] BOOLEAN DEFAULT FALSE,
        onlyContainsCACerts        [2] BOOLEAN DEFAULT FALSE,
        onlySomeReasons            [3] ReasonFlags OPTIONAL,
        indirectCRL                [4] BOOLEAN DEFAULT FALSE,
        onlyContainsAttributeCerts [5] BOOLEAN DEFAULT FALSE }

        -- at most one of onlyContainsUserCerts, onlyContainsCACerts,
        -- and onlyContainsAttributeCerts may be set to TRUE.
-/
/-- The field is present with a value other than its default. -/
def IssuingDistributionPoint.Asserts (i : IssuingDistributionPoint) : IdpField → Prop
  | .onlyContainsUserCerts => i.onlyContainsUserCerts = true
  | .onlyContainsCACerts => i.onlyContainsCACerts = true
  | .onlySomeReasons => i.onlySomeReasons.isSome = true
  | .indirectCRL => i.indirectCRL = true
  | .onlyContainsAttributeCerts => i.onlyContainsAttributeCerts = true

end
end X509Spec.Crl

end

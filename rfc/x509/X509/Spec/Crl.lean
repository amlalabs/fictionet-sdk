import X509.Spec.ProtoSpec

section

/-!
# The CRL profile of RFC 5280 section 5

RFC 5280 section 5 (5.1 CRL fields, 5.2 CRL extensions, 5.3 CRL entry
extensions) and the CRL ASN.1 of Appendix A, stated on the DER octets of a
CRL. Section 6.3 (CRL validation) is in `X509CrlValidation`.

The DER, Name, GeneralName, DistributionPoint, Extension, Time and
AlgorithmIdentifier definitions are the ones of `X509ProtoSpec` (section 4.1
and Appendix A, which section 5.1 names: "Version, Time,
CertificateSerialNumber, and Extensions are all defined in the ASN.1 in
Section 4.1"). The authority key identifier, issuer alternative name,
freshest CRL and authority information access CRL extensions have the
syntax of their certificate extensions (sections 5.2.1, 5.2.2, 5.2.6,
5.2.7), so they are decoded as the `ExtValue` of `X509ProtoSpec`.

The file has the receiver/issuer split of `X509ProtoSpec`:

* Receiver (`CrlParserSpec`): MUST reject input that is not the DER encoding
  of a `CertificateList`, and a recognized CRL or CRL entry extension whose
  value is not the DER encoding of its type. MAY reject a CRL that breaks a
  MUST of section 5 checkable from the CRL alone (`CrlRule`), that uses a
  form the RFC lets applications refuse (`CrlChoice`), or that it must not
  use (`ParsedCrl.Unusable`: "If a CRL contains a critical extension that the
  application cannot process, then the application MUST NOT use that CRL to
  determine the status of certificates", 5.2; the same for entry extensions,
  5.3; an unsupported issuing distribution point, 5.2.5). MUST accept every
  other CRL with its exact decoded value. A MUST that binds only the CRL
  issuer while applications are required to process CRLs that break it
  (`CrlIssuerOnlyRule`: version 1 CRLs, which "Conforming applications that
  support CRLs are REQUIRED to process", section 5; UTCTime through 2049)
  is never a reason to reject.
* Issuer (`CrlEncoderSpec`): a CRL issuer's encoder produces exactly the
  DER encoding of a conforming CRL (`CrlConforming`): every CRL and entry
  extension of section 5 decodes to its type, and the CRL breaks no
  `CrlRule`, no `CrlIssuerOnlyRule` and no `CrlIssuanceRule`. The issuance
  rules are judged against `CrlIssuanceContext`, the facts only the CRL
  issuer knows: the CRLs it issued, every CRL's scope, the certificates and
  their revocation state over time.
* SHOULDs are stated with their own strength: `CrlShould` (the CRL
  issuer's), `CrlRecognition.Recommended` and `X509CrlValidation`'s
  `DeltaChoice.Latest` (the application's). None is a reason to reject and
  none is part of `CrlConforming`.

## MUST and SHOULD table

| RFC 5280 section | Rule | Definition |
| --- | --- | --- |
| 5, 5.1, Appendix A.1 | A CRL is the complete DER CertificateList sequence, with the optional fields, explicit [0] crlExtensions and Extensions SIZE (1..MAX). | `CertificateList.Syntax`, `CertificateList.der`, `CrlDenotes` |
| 5 | Issued CRLs are version 2 and include nextUpdate, the CRL number and the authority key identifier. | `CrlIssuerOnlyRule.version1`, `CrlRule.nextUpdateMissing`, `CrlRule.crlNumberMissing`, `CrlRule.authorityKeyIdentifierMissing` |
| 5 | Applications that support CRLs process version 1 and version 2 complete CRLs. | `CrlIssuerOnlyRule`, `CrlParserSpec` |
| 5, 5.2.4 | A delta CRL has the scope of its base CRL. | `CrlIssuanceRule.deltaScopeDiffers` |
| 5 | A complete CRL lists all unexpired certificates in its scope revoked for a reason the scope covers. | `CrlIssuanceRule.completeCrlMissingEntry` |
| 5.1 ASN.1, 5.1.2.1, 5.1.2.7 | version, if present, is v2; extensions and entry extensions require v2. | `CrlRule.versionNotV2`, `CrlRule.extensionsWithoutV2` |
| 5.1.1.2, 5.1.2.2 | signatureAlgorithm equals tbsCertList.signature. | `CrlRule.signatureAlgorithmMismatch` |
| 5.1.1.3 | Applications that check CRLs support CRL issuer paths with the certificate-signing key (MUST) and with a separate key (SHOULD). | `CrlRecognition.separateCrlKeys`, `CrlRecognition.Recommended`, `X509CrlValidation.CrlIssuerKey` |
| 5.1.2.3 | The issuer is a non-empty DN, encoded as the certificate issuer field. | `CrlRule.issuerEmpty`, `CrlRule.attributeValueSyntax`, `CrlIssuanceRule.issuerDirectoryStringEncoding` |
| 5.1.2.4, 5.1.2.5, 5.1.2.6 | thisUpdate, nextUpdate and revocationDate: UTCTime through 2049, GeneralizedTime from 2050, both processed; 4.1.2.5.1 and 4.1.2.5.2 forms. | `CrlIssuerOnlyRule.generalizedTimeBefore2050`, `Time.Syntax`, `CrlRule.fractionalSeconds`, `CrlParserSpec` |
| 5.1.2.5 | nextUpdate is present; it is no earlier than in previous CRLs (SHOULD). | `CrlRule.nextUpdateMissing`, `CrlShould.nextUpdateEarlier` |
| 5.1.2.6 | With no revoked certificates the list is absent. | `CrlRule.revokedListEmpty` |
| 5.2, 5.3 | A CRL with a critical CRL or entry extension the application cannot process is not used. | `UnusableReason`, `ParsedCrl.Unusable`, `ParsedCrl.Usable` |
| 5.2.1 | The authority key identifier uses the key identifier method and is in every CRL. | `CrlRule.authorityKeyIdentifierMissing`, `CrlRule.authorityKeyIdentifierNoKeyId` |
| 5.2.2 | Issuer identities other than the DN use issuerAltName; it is encoded as in 4.2.1.6; it is non-critical (SHOULD). | `CrlIssuanceRule.issuerIdentityNotInAltName`, `CrlRule.issuerAltNameEncoding`, `CrlShould.issuerAltNameCritical` |
| 5.2.3 | The CRL number is present and non-critical, at most 20 octets from issuers, handled through 20 octets by verifiers. | `CrlRule.crlNumberMissing`, `CrlRule.crlNumberCritical`, `CrlRule.crlNumberTooLong`, `CrlExtValue.crlNumber`, `CrlParserSpec` |
| 5.2.3 | Complete and delta CRLs share one increasing numbering; same time means same number and same information; different times mean different numbers. | `CrlIssuanceRule.crlNumberNotIncreasing`, `CrlIssuanceRule.simultaneousNumberDiffers`, `CrlIssuanceRule.simultaneousInformationDiffers`, `CrlIssuanceRule.crlNumberReused` |
| 5.2.4 | The base CRL is published as complete; a delta has a critical indicator, the base's scope and reasons, the same issuing distribution point and signing key. | `CrlIssuanceRule.deltaBaseNotPublished`, `CrlIssuanceRule.deltaIndicatorMissing`, `CrlRule.deltaIndicatorNotCritical`, `CrlIssuanceRule.deltaScopeDiffers`, `CrlIssuanceRule.deltaIdpDiffers`, `CrlIssuanceRule.deltaKeyDiffers` |
| 5.2.4 | A delta and an appropriate complete CRL reflect the current status; changed certificates are listed by cases (a) to (d); a released hold is listed as removeFromCRL; a notice first on a delta stays until a complete CRL carries it. | `CrlIssuanceRule.deltaInaccurate`, `CrlIssuanceRule.deltaChangeNotListed`, `CrlIssuanceRule.deltaReleasedHoldNotListed`, `CrlIssuanceRule.deltaNoticeDropped` |
| 5.2.4 | A complete and a delta CRL combine under conditions (a) to (d); applications that support deltas combine a complete CRL with the most current delta, the latest thisUpdate (SHOULD). | `Combinable`, `X509CrlValidation.deltaFor`, `X509CrlValidation.DeltaChoice`, `X509CrlValidation.DeltaChoice.Latest` |
| 5.2.5 | An application without issuing distribution point support treats unlisted certificates as unknown or uses another CRL. | `UnusableReason.unsupportedIssuingDistributionPoint`, `UnusableReason.unprocessableIdpField` |
| 5.2.5 | onlySomeReasons means revoked certificates in scope have a reason other than unspecified; distributionPoint carries a name of each certificate's DP with identical encoding; without it all revoked unexpired certificates of the issuer in scope are listed. | `CrlIssuanceRule.unspecifiedReasonInPartition`, `CrlIssuanceRule.idpNameNotInCertificate`, `CrlIssuanceRule.idpWithoutNameMissingEntry` |
| 5.2.5 | indirectCRL, onlyContainsUserCerts and onlyContainsCACerts match the scope; those scopes hold no v1 or v2 certificates; onlyContainsAttributeCerts is FALSE; at most one only* flag; never an empty sequence. | `CrlIssuanceRule.indirectFlagWrong`, `CrlIssuanceRule.onlyUserCertsFlagMissing`, `CrlIssuanceRule.onlyCACertsFlagMissing`, `CrlIssuanceRule.restrictedScopeOldVersion`, `CrlRule.idpAttributeCerts`, `CrlRule.idpSeveralOnly`, `CrlRule.idpEmpty` |
| 5.2.6 | Freshest CRL is non-critical, absent from delta CRLs, without reasons and cRLIssuer, and points at deltas of the same scope. | `CrlRule.freshestCrlCritical`, `CrlRule.freshestCrlInDelta`, `CrlRule.freshestCrlReasonsOrIssuer`, `CrlIssuanceRule.freshestScopeDiffers` |
| 5.2.7 | AIA is non-critical, includes caIssuers and no other method; HTTP/FTP locations are URIs to a DER certificate or certs-only CMS; LDAP URIs have dn and attributes; at least one HTTP or LDAP URI, LDAP as a URI with a host (SHOULD). | `CrlRule.authorityInfoAccessCritical`, `CrlRule.authorityInfoAccessNoCaIssuers`, `CrlRule.authorityInfoAccessOtherMethod`, `CrlIssuanceRule.accessLocationForm`, `CrlIssuanceRule.accessCertificateResource`, `CrlRule.accessLdapUrl`, `CrlIssuanceRule.ldapCertTarget`, `CrlShould.accessNoHttpOrLdap`, `CrlShould.accessLdapNotUri`, `CrlShould.accessLdapNoHost` |
| 5.2.7 | Applications supporting HTTP or FTP accept DER certificates (CMS: SHOULD); directoryName support finds the certificate in any of the three attributes. | `CertificateRetrievalSpec`, `DirectoryLookupSpec` |
| 5.3 | Reason codes and invalidity dates are included when available (SHOULD). | `CrlShould.reasonCodeOmitted`, `CrlShould.invalidityDateOmitted` |
| 5.3.1 | reasonCode is absent rather than unspecified (SHOULD); removeFromCRL appears only in delta CRLs. | `CrlShould.reasonCodeUnspecified`, `CrlRule.removeFromCrlOutsideDelta` |
| 5.3.2 | A first-posted revocation date is not before earlier CRLs (SHOULD); invalidity dates are GeneralizedTime as in 4.1.2.5.2. | `CrlShould.revocationDateBeforeEarlierCrl`, `EntryExtValue.invalidityDate`, `CrlRule.fractionalSeconds` |
| 5.3.3 | certificateIssuer defaults to the CRL issuer, then to the preceding entry; it holds the certificate's issuer DN with identical encoding; it is critical; applications recognize it (RECOMMENDED). | `ParsedCrl.entryIssuers`, `CrlIssuanceRule.certificateIssuerDnMissing`, `CrlIssuanceRule.entryIssuerMismatch`, `CrlRule.certificateIssuerNotCritical`, `CrlRecognition.Recommended` |

Scope and dependencies:

* Signature verification and the algorithm-specific contents of
  AlgorithmIdentifier (5.1.1.2, 5.1.1.3, 5.1.2.2) are delegated by the RFC
  to RFC 3279, RFC 4055 and RFC 4491, as for certificates. CRL signatures
  are checked in section 6.3 with the same `SignatureVerification`
  parameter as path validation.
* Issuer state is an input, not a scope exclusion: `CrlIssuanceContext`
  describes every CRL the issuer issued, every certificate, every CRL's
  scope (which section 5 leaves to the CRL issuer: "a set of certificates
  based on arbitrary local information") and the revocation state of every
  certificate over time. These relations describe the actual world.
* The HTTP media types and FTP file name suffixes of section 5.2.7 are
  SHOULDs on the server that answers a URI, not on the CRL; nothing in
  rfc/x509 models an HTTP response or an FTP file name, and they are not
  stated here.
* X.509 itself does not restrict how often an extension occurs in a CRL;
  section 5 has no rule against a repeated CRL extension, and none is
  stated. Lookups take the first decoded instance.
* The hold instruction code CRL entry extension (Appendix A.2,
  id-ce-holdInstructionCode) has no text in section 5.3; it is not among
  the recognized entry extensions, so it is opaque here.
-/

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


/-! ## Part 2. CRL structure (5.1, Appendix A.1) -/

/- RFC text (verbatim):
RFC 5280 5.1:
        revokedCertificates     SEQUENCE OF SEQUENCE  {
             userCertificate         CertificateSerialNumber,
             revocationDate          Time,
             crlEntryExtensions      Extensions OPTIONAL
                                      -- if present, version MUST be v2
                                  }  OPTIONAL,

RFC 5280 5.1.1.1:
   The first field in the sequence is the tbsCertList.  This field is
   itself a sequence containing the name of the issuer, issue date,
   issue date of the next list, the optional list of revoked
   certificates, and optional CRL extensions.  When there are no revoked
   certificates, the revoked certificates list is absent.  When one or
   more certificates are revoked, each entry on the revoked certificate
   list is defined by a sequence of user certificate serial number,
   revocation date, and optional CRL entry extensions.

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
/-- One entry of revokedCertificates. -/
structure RevokedCertificate where
  /- RFC text (verbatim):
RFC 5280 5.1:
             userCertificate         CertificateSerialNumber,
  -/
  userCertificate : Int
  /- RFC text (verbatim):
RFC 5280 5.1:
             revocationDate          Time,
  -/
  revocationDate : Time
  /- RFC text (verbatim):
RFC 5280 5.1:
             crlEntryExtensions      Extensions OPTIONAL
                                      -- if present, version MUST be v2
  -/
  crlEntryExtensions : Option (List Extension)
  deriving Repr

/- RFC text (verbatim):
RFC 5280 5.1:
        revokedCertificates     SEQUENCE OF SEQUENCE  {
             userCertificate         CertificateSerialNumber,
             revocationDate          Time,
             crlEntryExtensions      Extensions OPTIONAL
                                      -- if present, version MUST be v2
                                  }  OPTIONAL,
-/
def RevokedCertificate.der (r : RevokedCertificate) : Node :=
  seqDer ([intDer r.userCertificate, r.revocationDate.der] ++
    optDer r.crlEntryExtensions (fun es => seqDer (es.map Extension.der)))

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

RFC 5280 5.1.2:
   The certificate list to be signed, or TBSCertList, is a sequence of
   required and optional fields.  The required fields identify the CRL
   issuer, the algorithm used to sign the CRL, and the date and time the
   CRL was issued.

   Optional fields include the date and time by which the CRL issuer
   will issue the next CRL, lists of revoked certificates, and CRL
   extensions.  The revoked certificate list is optional to support the
   case where a CA has not revoked any unexpired certificates that it
   has issued.  This profile requires conforming CRL issuers to include
   the nextUpdate field and the CRL number and authority key identifier
   CRL extensions in all CRLs issued.
-/
/-- TBSCertList. `version` is OPTIONAL, not DEFAULT, so a present value is
encoded; it is the INTEGER value (v1 = 0, v2 = 1). -/
structure TBSCertList where
  /- RFC text (verbatim):
RFC 5280 5.1:
        version                 Version OPTIONAL,
                                     -- if present, MUST be v2

RFC 5280 4.1:
   Version  ::=  INTEGER  {  v1(0), v2(1), v3(2)  }

RFC 5280 5.1.2.1:
   This optional field describes the version of the encoded CRL.  When
   extensions are used, as required by this profile, this field MUST be
   present and MUST specify version 2 (the integer value is 1).
  -/
  version : Option Int
  /- RFC text (verbatim):
RFC 5280 5.1:
        signature               AlgorithmIdentifier,

RFC 5280 5.1.2.2:
   This field contains the algorithm identifier for the algorithm used
   to sign the CRL.  [RFC3279], [RFC4055], and [RFC4491] list OIDs for
   the most popular signature algorithms used in the Internet PKI.

   This field MUST contain the same algorithm identifier as the
   signatureAlgorithm field in the sequence CertificateList (Section
   5.1.1.2).
  -/
  signature : AlgorithmIdentifier
  /- RFC text (verbatim):
RFC 5280 5.1:
        issuer                  Name,

RFC 5280 5.1.2.3:
   The issuer name identifies the entity that has signed and issued the
   CRL.  The issuer identity is carried in the issuer field.
   Alternative name forms may also appear in the issuerAltName extension
   (Section 5.2.2).  The issuer field MUST contain a non-empty X.500
   distinguished name (DN).  The issuer field is defined as the X.501
   type Name, and MUST follow the encoding rules for the issuer name
   field in the certificate (Section 4.1.2.4).
  -/
  issuer : DName
  /- RFC text (verbatim):
RFC 5280 5.1:
        thisUpdate              Time,

RFC 5280 5.1.2.4:
   This field indicates the issue date of this CRL.  thisUpdate may be
   encoded as UTCTime or GeneralizedTime.
  -/
  thisUpdate : Time
  /- RFC text (verbatim):
RFC 5280 5.1:
        nextUpdate              Time OPTIONAL,

RFC 5280 5.1.2.5:
   This field indicates the date by which the next CRL will be issued.
   The next CRL could be issued before the indicated date, but it will
   not be issued any later than the indicated date.  CRL issuers SHOULD
   issue CRLs with a nextUpdate time equal to or later than all previous
   CRLs.  nextUpdate may be encoded as UTCTime or GeneralizedTime.
  -/
  nextUpdate : Option Time
  /- RFC text (verbatim):
RFC 5280 5.1:
        revokedCertificates     SEQUENCE OF SEQUENCE  {
             userCertificate         CertificateSerialNumber,
             revocationDate          Time,
             crlEntryExtensions      Extensions OPTIONAL
                                      -- if present, version MUST be v2
                                  }  OPTIONAL,
  -/
  revokedCertificates : Option (List RevokedCertificate)
  /- RFC text (verbatim):
RFC 5280 5.1:
        crlExtensions           [0]  EXPLICIT Extensions OPTIONAL
                                      -- if present, version MUST be v2

RFC 5280 5.1.2.7:
   This field may only appear if the version is 2 (Section 5.1.2.1).  If
   present, this field is a sequence of one or more CRL extensions.  CRL
   extensions are discussed in Section 5.2.
  -/
  crlExtensions : Option (List Extension)
  deriving Repr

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
-/
def TBSCertList.der (t : TBSCertList) : Node :=
  seqDer (optDer t.version intDer ++ [t.signature.der, t.issuer.der, t.thisUpdate.der] ++
    optDer t.nextUpdate Time.der ++
    optDer t.revokedCertificates (fun rs => seqDer (rs.map RevokedCertificate.der)) ++
    optDer t.crlExtensions (fun es => .cons (Tag.ctx 0) [seqDer (es.map Extension.der)]))

/- RFC text (verbatim):
RFC 5280 5.1:
   The X.509 v2 CRL syntax is as follows.  For signature calculation,
   the data that is to be signed is ASN.1 DER encoded.  ASN.1 DER
   encoding is a tag, length, value encoding system for each element.

RFC 5280 5.1:
   CertificateList  ::=  SEQUENCE  {
        tbsCertList          TBSCertList,
        signatureAlgorithm   AlgorithmIdentifier,
        signatureValue       BIT STRING  }

RFC 5280 5.1.1:
   The CertificateList is a SEQUENCE of three required fields.  The
   fields are described in detail in the following subsections.
-/
structure CertificateList where
  /- RFC text (verbatim):
RFC 5280 5.1:
        tbsCertList          TBSCertList,
  -/
  tbsCertList : TBSCertList
  /- RFC text (verbatim):
RFC 5280 5.1:
        signatureAlgorithm   AlgorithmIdentifier,

RFC 5280 5.1.1.2:
   The signatureAlgorithm field contains the algorithm identifier for
   the algorithm used by the CRL issuer to sign the CertificateList.
   The field is of type AlgorithmIdentifier, which is defined in Section
   4.1.1.2.  [RFC3279], [RFC4055], and [RFC4491] list supported
   algorithms for this specification, but other signature algorithms MAY
   also be supported.
  -/
  signatureAlgorithm : AlgorithmIdentifier
  /- RFC text (verbatim):
RFC 5280 5.1:
        signatureValue       BIT STRING  }

RFC 5280 5.1.1.3:
   The signatureValue field contains a digital signature computed upon
   the ASN.1 DER encoded tbsCertList.  The ASN.1 DER encoded tbsCertList
   is used as the input to the signature function.  This signature value
   is encoded as a BIT STRING and included in the CRL signatureValue
   field.  The details of this process are specified for each of the
   supported algorithms in [RFC3279], [RFC4055], and [RFC4491].
  -/
  signatureValue : List Bool
  deriving Repr

/- RFC text (verbatim):
RFC 5280 5.1:
   CertificateList  ::=  SEQUENCE  {
        tbsCertList          TBSCertList,
        signatureAlgorithm   AlgorithmIdentifier,
        signatureValue       BIT STRING  }

RFC 5280 5.1.1.3:
   The signatureValue field contains a digital signature computed upon
   the ASN.1 DER encoded tbsCertList.  The ASN.1 DER encoded tbsCertList
   is used as the input to the signature function.  This signature value
   is encoded as a BIT STRING and included in the CRL signatureValue
   field.  The details of this process are specified for each of the
   supported algorithms in [RFC3279], [RFC4055], and [RFC4491].
-/
def CertificateList.der (c : CertificateList) : Node :=
  seqDer [c.tbsCertList.der, c.signatureAlgorithm.der, bitsDer c.signatureValue]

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

/-! ## Part 3. CRL and CRL entry extension values (5.2, 5.3, Appendix A.2) -/

/- RFC text (verbatim):
RFC 5280 5.3.1:
   The reasonCode is a non-critical CRL entry extension that identifies
   the reason for the certificate revocation.  CRL issuers are strongly
   encouraged to include meaningful reason codes in CRL entries;
   however, the reason code CRL entry extension SHOULD be absent instead
   of using the unspecified (0) reasonCode value.

RFC 5280 5.3.1:
   The removeFromCRL (8) reasonCode value may only appear in delta CRLs
   and indicates that a certificate is to be removed from a CRL because
   either the certificate expired or was removed from hold.  All other
   reason codes may appear in any CRL and indicate that the specified
   certificate should be considered revoked.

RFC 5280 5.3.1:
   CRLReason ::= ENUMERATED {
        unspecified             (0),
        keyCompromise           (1),
        cACompromise            (2),
        affiliationChanged      (3),
        superseded              (4),
        cessationOfOperation    (5),
        certificateHold         (6),
             -- value 7 is not used
        removeFromCRL           (8),
        privilegeWithdrawn      (9),
        aACompromise           (10) }
-/
inductive CRLReason where
  /- RFC text (verbatim):
RFC 5280 5.3.1:
        unspecified             (0),
  -/
  | unspecified
  /- RFC text (verbatim):
RFC 5280 5.3.1:
        keyCompromise           (1),
  -/
  | keyCompromise
  /- RFC text (verbatim):
RFC 5280 5.3.1:
        cACompromise            (2),
  -/
  | cACompromise
  /- RFC text (verbatim):
RFC 5280 5.3.1:
        affiliationChanged      (3),
  -/
  | affiliationChanged
  /- RFC text (verbatim):
RFC 5280 5.3.1:
        superseded              (4),
  -/
  | superseded
  /- RFC text (verbatim):
RFC 5280 5.3.1:
        cessationOfOperation    (5),
  -/
  | cessationOfOperation
  /- RFC text (verbatim):
RFC 5280 5.3.1:
        certificateHold         (6),
             -- value 7 is not used
  -/
  | certificateHold
  /- RFC text (verbatim):
RFC 5280 5.3.1:
        removeFromCRL           (8),
  -/
  | removeFromCRL
  /- RFC text (verbatim):
RFC 5280 5.3.1:
        privilegeWithdrawn      (9),
  -/
  | privilegeWithdrawn
  /- RFC text (verbatim):
RFC 5280 5.3.1:
        aACompromise           (10) }
  -/
  | aACompromise
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 5.3.1:
   CRLReason ::= ENUMERATED {
        unspecified             (0),
        keyCompromise           (1),
        cACompromise            (2),
        affiliationChanged      (3),
        superseded              (4),
        cessationOfOperation    (5),
        certificateHold         (6),
             -- value 7 is not used
        removeFromCRL           (8),
        privilegeWithdrawn      (9),
        aACompromise           (10) }
-/
def CRLReason.value : CRLReason → Nat
  | .unspecified => 0
  | .keyCompromise => 1
  | .cACompromise => 2
  | .affiliationChanged => 3
  | .superseded => 4
  | .cessationOfOperation => 5
  | .certificateHold => 6
  | .removeFromCRL => 8
  | .privilegeWithdrawn => 9
  | .aACompromise => 10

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
   The syntax and semantics for the distributionPoint field are the same
   as for the distributionPoint field in the cRLDistributionPoints
   extension (Section 4.2.1.13).  If the distributionPoint field is
   present, then it MUST include at least one of names from the
   corresponding distributionPoint field of the cRLDistributionPoints

   extension of every certificate that is within the scope of this CRL.
   The identical encoding MUST be used in the distributionPoint fields
   of the certificate and the CRL.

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
structure IssuingDistributionPoint where
  /- RFC text (verbatim):
RFC 5280 5.2.5:
        distributionPoint          [0] DistributionPointName OPTIONAL,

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
  distributionPoint : Option DistributionPointName
  /- RFC text (verbatim):
RFC 5280 5.2.5:
        onlyContainsUserCerts      [1] BOOLEAN DEFAULT FALSE,
  -/
  onlyContainsUserCerts : Bool
  /- RFC text (verbatim):
RFC 5280 5.2.5:
        onlyContainsCACerts        [2] BOOLEAN DEFAULT FALSE,
  -/
  onlyContainsCACerts : Bool
  /- RFC text (verbatim):
RFC 5280 5.2.5:
        onlySomeReasons            [3] ReasonFlags OPTIONAL,

RFC 5280 5.2.5:
   The reason codes associated with a distribution point MUST be
   specified in onlySomeReasons.  If onlySomeReasons does not appear,
   the distribution point MUST contain revocations for all reason codes.
   CAs may use CRL distribution points to partition the CRL on the basis
   of compromise and routine revocation.  In this case, the revocations
   with reason code keyCompromise (1), cACompromise (2), and
   aACompromise (8) appear in one distribution point, and the
   revocations with other reason codes appear in another distribution
   point.
  -/
  onlySomeReasons : Option (List Bool)
  /- RFC text (verbatim):
RFC 5280 5.2.5:
        indirectCRL                [4] BOOLEAN DEFAULT FALSE,
  -/
  indirectCRL : Bool
  /- RFC text (verbatim):
RFC 5280 5.2.5:
        onlyContainsAttributeCerts [5] BOOLEAN DEFAULT FALSE }
  -/
  onlyContainsAttributeCerts : Bool
  deriving Repr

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
/-- Implicit tags (Appendix A.2); distributionPoint [0] is explicit, since
DistributionPointName is a CHOICE. A BOOLEAN DEFAULT FALSE is omitted when
FALSE (X.690 clause 11.5, text not in rfc-audit/rfc). -/
def IssuingDistributionPoint.der (i : IssuingDistributionPoint) : Node :=
  seqDer (optDer i.distributionPoint (fun n => .cons (Tag.ctx 0) [n.der]) ++
    (if i.onlyContainsUserCerts then [.prim (Tag.ctx 1) (boolContent true)] else []) ++
    (if i.onlyContainsCACerts then [.prim (Tag.ctx 2) (boolContent true)] else []) ++
    optDer i.onlySomeReasons (fun r => .prim (Tag.ctx 3) (bitContent r)) ++
    (if i.indirectCRL then [.prim (Tag.ctx 4) (boolContent true)] else []) ++
    (if i.onlyContainsAttributeCerts then [.prim (Tag.ctx 5) (boolContent true)] else []))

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
/-- The decoded value of each CRL extension of section 5.2. The four with
certificate-extension syntax carry the arguments of the `ExtValue`
constructor of `X509ProtoSpec`. -/
inductive CrlExtValue where
  /- RFC text (verbatim):
RFC 5280 5.2.1:
   The authority key identifier extension provides a means of
   identifying the public key corresponding to the private key used to
   sign a CRL.  The identification can be based on either the key
   identifier (the subject key identifier in the CRL signer's
   certificate) or the issuer name and serial number.  This extension is
   especially useful where an issuer has more than one signing key,
   either due to multiple concurrent key pairs or due to changeover.

RFC 5280 5.2.1:
   The syntax for this CRL extension is defined in Section 4.2.1.1.
  -/
  | authorityKeyIdentifier (keyIdentifier : Option Bytes) (authorityCertIssuer : Option (List GeneralName))
      (authorityCertSerialNumber : Option Int)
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

RFC 5280 5.2.2:
   The OID and syntax for this CRL extension are defined in Section
   4.2.1.7.
  -/
  | issuerAltName (names : List GeneralName)
  /- RFC text (verbatim):
RFC 5280 5.2.3:
   The CRL number is a non-critical CRL extension that conveys a
   monotonically increasing sequence number for a given CRL scope and
   CRL issuer.  This extension allows users to easily determine when a
   particular CRL supersedes another CRL.  CRL numbers also support the
   identification of complementary complete CRLs and delta CRLs.  CRL
   issuers conforming to this profile MUST include this extension in all
   CRLs and MUST mark this extension as non-critical.

RFC 5280 5.2.3:
   id-ce-cRLNumber OBJECT IDENTIFIER ::= { id-ce 20 }

   CRLNumber ::= INTEGER (0..MAX)
  -/
  | crlNumber (n : Int)
  /- RFC text (verbatim):
RFC 5280 5.2.4:
   The delta CRL indicator extension contains the single value of type
   BaseCRLNumber.  The CRL number identifies the CRL, complete for a
   given scope, that was used as the starting point in the generation of
   this delta CRL.  A conforming CRL issuer MUST publish the referenced
   base CRL as a complete CRL.  The delta CRL contains all updates to
   the revocation status for that same scope.  The combination of a
   delta CRL plus the referenced base CRL is equivalent to a complete
   CRL, for the applicable scope, at the time of publication of the
   delta CRL.

RFC 5280 5.2.4:
   id-ce-deltaCRLIndicator OBJECT IDENTIFIER ::= { id-ce 27 }

   BaseCRLNumber ::= CRLNumber
  -/
  | deltaCrlIndicator (baseCrlNumber : Int)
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
   id-ce-issuingDistributionPoint OBJECT IDENTIFIER ::= { id-ce 28 }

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
  | issuingDistributionPoint (idp : IssuingDistributionPoint)
  /- RFC text (verbatim):
RFC 5280 5.2.6:
   The freshest CRL extension identifies how delta CRL information for
   this complete CRL is obtained.  Conforming CRL issuers MUST mark this
   extension as non-critical.  This extension MUST NOT appear in delta
   CRLs.

RFC 5280 5.2.6:
   The same syntax is used for this extension as the
   cRLDistributionPoints certificate extension, and is described in
   Section 4.2.1.13.  However, only the distribution point field is
   meaningful in this context.  The reasons and cRLIssuer fields MUST be
   omitted from this CRL extension.

RFC 5280 5.2.6:
   id-ce-freshestCRL OBJECT IDENTIFIER ::=  { id-ce 46 }

   FreshestCRL ::= CRLDistributionPoints
  -/
  | freshestCRL (points : List DistributionPoint)
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   This section defines the use of the Authority Information Access
   extension in a CRL.  The syntax and semantics defined in Section
   4.2.2.1 for the certificate extension are also used for the CRL
   extension.
  -/
  | authorityInfoAccess (descriptions : List AccessDescription)
  deriving Repr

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
RFC 5280 5.2.1:
   The syntax for this CRL extension is defined in Section 4.2.1.1.

RFC 5280 5.2.2:
   The OID and syntax for this CRL extension are defined in Section
   4.2.1.7.

RFC 5280 5.2.3:
   CRLNumber ::= INTEGER (0..MAX)

RFC 5280 5.2.4:
   BaseCRLNumber ::= CRLNumber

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
def CrlExtValue.der : CrlExtValue → Node
  | .authorityKeyIdentifier k i s => (ExtValue.authorityKeyIdentifier k i s).der
  | .issuerAltName gs => (ExtValue.issuerAltName gs).der
  | .crlNumber n => intDer n
  | .deltaCrlIndicator n => intDer n
  | .issuingDistributionPoint i => i.der
  | .freshestCRL ds => (ExtValue.freshestCRL ds).der
  | .authorityInfoAccess as => (ExtValue.authorityInfoAccess as).der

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
inductive EntryExtValue where
  /- RFC text (verbatim):
RFC 5280 5.3.1:
   The reasonCode is a non-critical CRL entry extension that identifies
   the reason for the certificate revocation.  CRL issuers are strongly
   encouraged to include meaningful reason codes in CRL entries;
   however, the reason code CRL entry extension SHOULD be absent instead
   of using the unspecified (0) reasonCode value.

RFC 5280 5.3.1:
   id-ce-cRLReasons OBJECT IDENTIFIER ::= { id-ce 21 }

   -- reasonCode ::= { CRLReason }

   CRLReason ::= ENUMERATED {
  -/
  | reasonCode (r : CRLReason)
  /- RFC text (verbatim):
RFC 5280 5.3.2:
   The invalidity date is a non-critical CRL entry extension that
   provides the date on which it is known or suspected that the private
   key was compromised or that the certificate otherwise became invalid.
   This date may be earlier than the revocation date in the CRL entry,
   which is the date at which the CA processed the revocation.  When a
   revocation is first posted by a CRL issuer in a CRL, the invalidity
   date may precede the date of issue of earlier CRLs, but the
   revocation date SHOULD NOT precede the date of issue of earlier CRLs.
   Whenever this information is available, CRL issuers are strongly
   encouraged to share it with CRL users.

RFC 5280 5.3.2:
   The GeneralizedTime values included in this field MUST be expressed
   in Greenwich Mean Time (Zulu), and MUST be specified and interpreted
   as defined in Section 4.1.2.5.2.

   id-ce-invalidityDate OBJECT IDENTIFIER ::= { id-ce 24 }

   InvalidityDate ::=  GeneralizedTime
  -/
  | invalidityDate (d : DateTime)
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

RFC 5280 5.3.3:
   id-ce-certificateIssuer   OBJECT IDENTIFIER ::= { id-ce 29 }

   CertificateIssuer ::=     GeneralNames
  -/
  | certificateIssuer (names : List GeneralName)
  deriving Repr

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
RFC 5280 5.3.1:
   CRLReason ::= ENUMERATED {
        unspecified             (0),
        keyCompromise           (1),
        cACompromise            (2),
        affiliationChanged      (3),
        superseded              (4),
        cessationOfOperation    (5),
        certificateHold         (6),
             -- value 7 is not used
        removeFromCRL           (8),
        privilegeWithdrawn      (9),
        aACompromise           (10) }

RFC 5280 5.3.2:
   InvalidityDate ::=  GeneralizedTime

RFC 5280 5.3.3:
   CertificateIssuer ::=     GeneralNames
-/
/-- CRLReason is ENUMERATED (universal tag 10 with INTEGER content, X.690
clause 8.4, text not in rfc-audit/rfc); InvalidityDate is GeneralizedTime;
CertificateIssuer is GeneralNames. -/
def EntryExtValue.der : EntryExtValue → Node
  | .reasonCode r => .prim (Tag.univ 10) (intContent r.value)
  | .invalidityDate d => .prim (Tag.univ 24) (genContent d)
  | .certificateIssuer gs => seqDer (generalNamesChildren gs)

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

/- RFC text (verbatim):
RFC 5280 5:
   Conforming CAs are not required to issue CRLs if other revocation or
   certificate status mechanisms are provided.  When CRLs are issued,
   the CRLs MUST be version 2 CRLs, include the date by which the next
   CRL will be issued in the nextUpdate field (Section 5.1.2.5), include
   the CRL number extension (Section 5.2.3), and include the authority
   key identifier extension (Section 5.2.1).  Conforming applications
   that support CRLs are REQUIRED to process both version 1 and version
   2 complete CRLs that provide revocation information for all
   certificates issued by one CA.  Conforming applications are not
   required to support processing of delta CRLs, indirect CRLs, or CRLs
   with a scope other than all certificates issued by one CA.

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
   Support for the CRL entry extensions defined in this specification is
   optional for conforming CRL issuers and applications.  However, CRL
   issuers SHOULD include reason codes (Section 5.3.1) and invalidity
   dates (Section 5.3.2) whenever this information is available.
-/
/-- What a CRL-using application recognizes and can process. Which CRL and
entry extensions it recognizes is its choice: section 5 does not require
delta, indirect or partitioned CRLs, and section 5.3 makes the entry
extensions optional. -/
structure CrlRecognition where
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
  oids : List Oid
  /- No RFC rule: only extensions this file defines can be decoded -/
  defined : ∀ o ∈ oids, o ∈ knownCrlExtensionOids
  /- RFC text (verbatim):
RFC 5280 5.3:
   Support for the CRL entry extensions defined in this specification is
   optional for conforming CRL issuers and applications.  However, CRL
   issuers SHOULD include reason codes (Section 5.3.1) and invalidity
   dates (Section 5.3.2) whenever this information is available.
  -/
  entryOids : List Oid
  /- No RFC rule: only entry extensions this file defines can be decoded -/
  entryDefined : ∀ o ∈ entryOids, o ∈ knownEntryExtensionOids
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
  processesNameForm : CrlNameSite → NameForm → Bool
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
  processesOtherName : CrlNameSite → Oid → Bool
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
  processesRelativeName : Bool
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

RFC 5280 5:
   Conforming CAs are not required to issue CRLs if other revocation or
   certificate status mechanisms are provided.  When CRLs are issued,
   the CRLs MUST be version 2 CRLs, include the date by which the next
   CRL will be issued in the nextUpdate field (Section 5.1.2.5), include
   the CRL number extension (Section 5.2.3), and include the authority
   key identifier extension (Section 5.2.1).  Conforming applications
   that support CRLs are REQUIRED to process both version 1 and version
   2 complete CRLs that provide revocation information for all
   certificates issued by one CA.  Conforming applications are not
   required to support processing of delta CRLs, indirect CRLs, or CRLs
   with a scope other than all certificates issued by one CA.
  -/
  processesIdpField : IdpField → Bool
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   When present in a CRL, this extension MUST include at least one
   AccessDescription specifying id-ad-caIssuers as the accessMethod.
   The id-ad-caIssuers OID is used when the information available lists
   certificates that can be used to verify the signature on the CRL
   (i.e., certificates that have a subject name that matches the issuer
   name on the CRL and that have a subject public key that corresponds
   to the private key used to sign the CRL).  Access method types other
   than id-ad-caIssuers MUST NOT be included.  At least one instance of
   AccessDescription SHOULD specify an accessLocation that is an HTTP
   [RFC2616] or LDAP [RFC4516] URI.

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
  processesAccessMethod : Oid → Bool
  /- RFC text (verbatim):
RFC 5280 5.1.1.3:
   CAs that are also CRL issuers MAY use one private key to digitally
   sign certificates and CRLs, or MAY use separate private keys to
   digitally sign certificates and CRLs.  When separate private keys are
   employed, each of the public keys associated with these private keys
   is placed in a separate certificate, one with the keyCertSign bit set
   in the key usage extension, and one with the cRLSign bit set in the
   key usage extension (Section 4.2.1.3).  When separate private keys
   are employed, certificates issued by the CA contain one authority key
   identifier, and the corresponding CRLs contain a different authority
   key identifier.  The use of separate CA certificates for validation
   of certificate signatures and CRL signatures can offer improved
   security characteristics; however, it imposes a burden on
   applications, and it might limit interoperability.  Many applications
   construct a certification path, and then validate the certification
   path (Section 6).  CRL checking in turn requires a separate
   certification path to be constructed and validated for the CA's CRL
   signature validation certificate.  Applications that perform CRL
   checking MUST support certification path validation when certificates
   and CRLs are digitally signed with the same CA private key.  These
   applications SHOULD support certification path validation when
   certificates and CRLs are digitally signed with different CA private
   keys.
  -/
  separateCrlKeys : Bool

/- RFC text (verbatim):
RFC 5280 5.1.1.3:
   CAs that are also CRL issuers MAY use one private key to digitally
   sign certificates and CRLs, or MAY use separate private keys to
   digitally sign certificates and CRLs.  When separate private keys are
   employed, each of the public keys associated with these private keys
   is placed in a separate certificate, one with the keyCertSign bit set
   in the key usage extension, and one with the cRLSign bit set in the
   key usage extension (Section 4.2.1.3).  When separate private keys
   are employed, certificates issued by the CA contain one authority key
   identifier, and the corresponding CRLs contain a different authority
   key identifier.  The use of separate CA certificates for validation
   of certificate signatures and CRL signatures can offer improved
   security characteristics; however, it imposes a burden on
   applications, and it might limit interoperability.  Many applications
   construct a certification path, and then validate the certification
   path (Section 6).  CRL checking in turn requires a separate
   certification path to be constructed and validated for the CA's CRL
   signature validation certificate.  Applications that perform CRL
   checking MUST support certification path validation when certificates
   and CRLs are digitally signed with the same CA private key.  These
   applications SHOULD support certification path validation when
   certificates and CRLs are digitally signed with different CA private
   keys.

RFC 5280 5.3.3:
   CRL issuers MUST mark this extension as critical since an
   implementation that ignored this extension could not correctly
   attribute CRL entries to certificates.  This specification RECOMMENDS
   that implementations recognize this extension.
-/
/-- The application's SHOULD and RECOMMENDED capabilities: certification
path validation for CRLs signed with a key other than the certificate
signing key (5.1.1.3), and recognition of the certificate issuer entry
extension (5.3.3). Neither is required. -/
def CrlRecognition.Recommended (R : CrlRecognition) : Prop :=
  R.separateCrlKeys = true ∧ oidCertificateIssuer ∈ R.entryOids

/- No RFC rule: every CRL and entry extension of section 5 decoded and processed -/
def CrlRecognition.full : CrlRecognition where
  oids := knownCrlExtensionOids
  defined := fun _ h => h
  entryOids := knownEntryExtensionOids
  entryDefined := fun _ h => h
  processesNameForm := fun _ _ => true
  processesOtherName := fun _ _ => true
  processesRelativeName := true
  processesIdpField := fun _ => true
  processesAccessMethod := fun _ => true
  separateCrlKeys := true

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
/-- The application can process this general name at this place. -/
def CrlRecognition.ProcessesName (R : CrlRecognition) (site : CrlNameSite) : GeneralName → Prop
  | .otherName o _ => R.processesOtherName site o = true
  | g => R.processesNameForm site g.form = true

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
/-- CRL extension contents line up with the extensions: recognized ones
decode, the rest are opaque. -/
def CrlContentsMatch (R : CrlRecognition) : List Extension → List CrlExtnContent → Prop
  | [], [] => True
  | e :: es, k :: ks =>
    (if e.extnID ∈ R.oids then ∃ v, k = .known v ∧ CrlExtDecodes e.extnID e.extnValue v
     else k = .opaque) ∧
    CrlContentsMatch R es ks
  | _, _ => False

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
/-- Entry extension contents line up with one entry's extensions. -/
def EntryContentsMatch (R : CrlRecognition) : List Extension → List EntryExtnContent → Prop
  | [], [] => True
  | e :: es, k :: ks =>
    (if e.extnID ∈ R.entryOids then ∃ v, k = .known v ∧ EntryExtDecodes e.extnID e.extnValue v
     else k = .opaque) ∧
    EntryContentsMatch R es ks
  | _, _ => False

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
/-- One list of entry extension contents per entry. -/
def EntriesMatch (R : CrlRecognition) : List RevokedCertificate → List (List EntryExtnContent) → Prop
  | [], [] => True
  | r :: rs, ks :: kss => EntryContentsMatch R r.extensions ks ∧ EntriesMatch R rs kss
  | _, _ => False

/- RFC text (verbatim):
RFC 5280 5.1:
   The X.509 v2 CRL syntax is as follows.  For signature calculation,
   the data that is to be signed is ASN.1 DER encoded.  ASN.1 DER
   encoding is a tag, length, value encoding system for each element.
-/
/-- A decoded CRL that a DER CRL denotes under `R`. -/
def ParsedCrl.Valid (R : CrlRecognition) (p : ParsedCrl) : Prop :=
  p.crl.Syntax ∧ CrlContentsMatch R p.extensions p.contents ∧ EntriesMatch R p.entries p.entryContents

/-! ### Lookups used by the rules -/

/- No RFC rule: the CRL carries extension value `v` with criticality `crit` -/
def ParsedCrl.Has (p : ParsedCrl) (crit : Bool) (v : CrlExtValue) : Prop :=
  ∃ e, (e, CrlExtnContent.known v) ∈ p.pairs ∧ e.critical = crit

/- No RFC rule: the CRL carries extension value `v` -/
def ParsedCrl.HasV (p : ParsedCrl) (v : CrlExtValue) : Prop := ∃ crit, p.Has crit v

/- No RFC rule: some CRL extension has this OID -/
def ParsedCrl.HasOid (p : ParsedCrl) (o : Oid) : Prop := ∃ e ∈ p.extensions, e.extnID = o

/- No RFC rule: some CRL extension with this OID is critical -/
def ParsedCrl.CriticalOid (p : ParsedCrl) (o : Oid) : Prop :=
  ∃ e ∈ p.extensions, e.extnID = o ∧ e.critical = true

/- No RFC rule: the decoded CRL extension values in order -/
def ParsedCrl.values (p : ParsedCrl) : List CrlExtValue :=
  p.contents.filterMap fun k => match k with
    | .known v => some v
    | .opaque => none

/- RFC text (verbatim):
RFC 5280 5.2.3:
   The CRL number is a non-critical CRL extension that conveys a
   monotonically increasing sequence number for a given CRL scope and
   CRL issuer.  This extension allows users to easily determine when a
   particular CRL supersedes another CRL.  CRL numbers also support the
   identification of complementary complete CRLs and delta CRLs.  CRL
   issuers conforming to this profile MUST include this extension in all
   CRLs and MUST mark this extension as non-critical.
-/
def ParsedCrl.crlNumber? (p : ParsedCrl) : Option Int :=
  p.values.findSome? fun v => match v with
    | .crlNumber n => some n
    | _ => none

/- RFC text (verbatim):
RFC 5280 5.2.4:
   The delta CRL indicator extension contains the single value of type
   BaseCRLNumber.  The CRL number identifies the CRL, complete for a
   given scope, that was used as the starting point in the generation of
   this delta CRL.  A conforming CRL issuer MUST publish the referenced
   base CRL as a complete CRL.  The delta CRL contains all updates to
   the revocation status for that same scope.  The combination of a
   delta CRL plus the referenced base CRL is equivalent to a complete
   CRL, for the applicable scope, at the time of publication of the
   delta CRL.
-/
def ParsedCrl.baseCrlNumber? (p : ParsedCrl) : Option Int :=
  p.values.findSome? fun v => match v with
    | .deltaCrlIndicator n => some n
    | _ => none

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
-/
def ParsedCrl.idp? (p : ParsedCrl) : Option IssuingDistributionPoint :=
  p.values.findSome? fun v => match v with
    | .issuingDistributionPoint i => some i
    | _ => none

/- RFC text (verbatim):
RFC 5280 5.2.4:
   The delta CRL indicator is a critical CRL extension that identifies a
   CRL as being a delta CRL.  Delta CRLs contain updates to revocation
   information previously distributed, rather than all the information
   that would appear in a complete CRL.  The use of delta CRLs can
   significantly reduce network load and processing time in some
   environments.  Delta CRLs are generally smaller than the CRLs they
   update, so applications that obtain delta CRLs consume less network
   bandwidth than applications that obtain the corresponding complete
   CRLs.  Applications that store revocation information in a format
   other than the CRL structure can add new revocation information to
   the local database without reprocessing information.
-/
/-- A delta CRL: one with the delta CRL indicator, recognized or not. -/
def ParsedCrl.IsDelta (p : ParsedCrl) : Prop := p.HasOid oidDeltaCrlIndicator

/- RFC text (verbatim):
RFC 5280 5.2.6:
   The freshest CRL extension identifies how delta CRL information for
   this complete CRL is obtained.  Conforming CRL issuers MUST mark this
   extension as non-critical.  This extension MUST NOT appear in delta
   CRLs.
-/
def ParsedCrl.HasFreshest (p : ParsedCrl) : Prop := ∃ ds, p.HasV (.freshestCRL ds)

/- No RFC rule: the octets of the first extension with this OID -/
def ParsedCrl.extensionOctets? (p : ParsedCrl) (o : Oid) : Option Bytes :=
  (p.extensions.find? fun e => e.extnID = o).map fun e => e.der.encode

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
   If the DistributionPointName contains multiple values, each name
   describes a different mechanism to obtain the same CRL.  For example,
   the same CRL could be available for retrieval through both LDAP and
   HTTP.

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
/-- The names a DistributionPointName of this CRL denotes: a fullName is its
general names, and a nameRelativeToCRLIssuer is appended to the CRL's issuer
DN (the semantics of 4.2.1.13, which 5.2.5 and 5.2.6 adopt). -/
def ParsedCrl.pointNames (p : ParsedCrl) : DistributionPointName → List GeneralName
  | .fullName gs => gs
  | .nameRelativeToCRLIssuer r => [.directoryName (p.tbs.issuer ++ [r])]

/- No RFC rule: the decoded entry extension values in order -/
def entryValues (ps : List (Extension × EntryExtnContent)) : List EntryExtValue :=
  ps.filterMap fun (_, k) => match k with
    | .known v => some v
    | .opaque => none

/- RFC text (verbatim):
RFC 5280 5.3.1:
   The reasonCode is a non-critical CRL entry extension that identifies
   the reason for the certificate revocation.  CRL issuers are strongly
   encouraged to include meaningful reason codes in CRL entries;
   however, the reason code CRL entry extension SHOULD be absent instead
   of using the unspecified (0) reasonCode value.
-/
def entryReason? (ps : List (Extension × EntryExtnContent)) : Option CRLReason :=
  (entryValues ps).findSome? fun v => match v with
    | .reasonCode r => some r
    | _ => none

/- RFC text (verbatim):
RFC 5280 5.3.2:
   The invalidity date is a non-critical CRL entry extension that
   provides the date on which it is known or suspected that the private
   key was compromised or that the certificate otherwise became invalid.
   This date may be earlier than the revocation date in the CRL entry,
   which is the date at which the CA processed the revocation.  When a
   revocation is first posted by a CRL issuer in a CRL, the invalidity
   date may precede the date of issue of earlier CRLs, but the
   revocation date SHOULD NOT precede the date of issue of earlier CRLs.
   Whenever this information is available, CRL issuers are strongly
   encouraged to share it with CRL users.
-/
def entryInvalidityDate? (ps : List (Extension × EntryExtnContent)) : Option DateTime :=
  (entryValues ps).findSome? fun v => match v with
    | .invalidityDate d => some d
    | _ => none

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
def entryCertificateIssuer? (ps : List (Extension × EntryExtnContent)) : Option (List GeneralName) :=
  (entryValues ps).findSome? fun v => match v with
    | .certificateIssuer gs => some gs
    | _ => none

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
/-- The certificate issuer of each entry, from `current` on: an entry with
the certificate issuer extension names its own; an entry without it has the
preceding entry's. -/
def entryIssuersFrom (current : List GeneralName) :
    List (List (Extension × EntryExtnContent)) → List (List GeneralName)
  | [] => []
  | ps :: rest =>
    let here := (entryCertificateIssuer? ps).getD current
    here :: entryIssuersFrom here rest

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
/-- The certificate issuer of each entry: the first entry defaults to the
CRL issuer. -/
def ParsedCrl.entryIssuers (p : ParsedCrl) : List (List GeneralName) :=
  entryIssuersFrom [.directoryName p.tbs.issuer] (p.entryPairs.map Prod.snd)

/- No RFC rule: each entry with its extensions and its certificate issuer -/
def ParsedCrl.entryRecords (p : ParsedCrl) :
    List (RevokedCertificate × List (Extension × EntryExtnContent) × List GeneralName) :=
  (p.entryPairs.zip p.entryIssuers).map fun ((r, ps), gs) => (r, ps, gs)

/- No RFC rule: a general name `g` appears at `site` with criticality `crit` -/
def ParsedCrl.NameAt (p : ParsedCrl) (crit : Bool) : CrlNameSite → GeneralName → Prop
  | .issuerAltName, g => ∃ gs, p.Has crit (.issuerAltName gs) ∧ g ∈ gs
  | .issuingDistributionPoint, g =>
    ∃ i gs, p.Has crit (.issuingDistributionPoint i) ∧ i.distributionPoint = some (.fullName gs) ∧ g ∈ gs
  | .freshestCrl, g =>
    ∃ ds d gs, p.Has crit (.freshestCRL ds) ∧ d ∈ ds ∧
      ((d.distributionPoint = some (.fullName gs) ∨ d.cRLIssuer = some gs) ∧ g ∈ gs)
  | .accessLocation, g => ∃ ads a, p.Has crit (.authorityInfoAccess ads) ∧ a ∈ ads ∧ a.accessLocation = g
  | .certificateIssuer, g =>
    ∃ r ps e gs, (r, ps) ∈ p.entryPairs ∧ (e, EntryExtnContent.known (.certificateIssuer gs)) ∈ ps ∧
      e.critical = crit ∧ g ∈ gs

/-! ### CRLs an application must not use (5.2, 5.2.5, 5.3) -/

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
inductive UnusableReason where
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
  | unrecognizedCritical (oid : Oid)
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
  | unprocessableCriticalName (site : CrlNameSite)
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
  | unprocessableCriticalRelativeName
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
  | unprocessableCriticalAccessMethod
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
  -/
  | unsupportedIssuingDistributionPoint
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

RFC 5280 5:
   Conforming CAs are not required to issue CRLs if other revocation or
   certificate status mechanisms are provided.  When CRLs are issued,
   the CRLs MUST be version 2 CRLs, include the date by which the next
   CRL will be issued in the nextUpdate field (Section 5.1.2.5), include
   the CRL number extension (Section 5.2.3), and include the authority
   key identifier extension (Section 5.2.1).  Conforming applications
   that support CRLs are REQUIRED to process both version 1 and version
   2 complete CRLs that provide revocation information for all
   certificates issued by one CA.  Conforming applications are not
   required to support processing of delta CRLs, indirect CRLs, or CRLs
   with a scope other than all certificates issued by one CA.
  -/
  | unprocessableIdpField (f : IdpField)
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
  | unrecognizedCriticalEntry (oid : Oid)
  deriving Repr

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
/-- When the application must not use the CRL to determine the status of
certificates. An issuing distribution point the application does not
support makes the CRL unusable whatever its criticality: 5.2.5 asks such an
application to treat every unlisted certificate as unknown or to find
another CRL, and not using the CRL does both. -/
def ParsedCrl.Unusable (R : CrlRecognition) (p : ParsedCrl) : UnusableReason → Prop
  | .unrecognizedCritical o =>
    ∃ e, (e, CrlExtnContent.opaque) ∈ p.pairs ∧ e.extnID = o ∧ e.critical = true
  | .unprocessableCriticalName site => ∃ g, p.NameAt true site g ∧ ¬ R.ProcessesName site g
  | .unprocessableCriticalRelativeName =>
    R.processesRelativeName = false ∧
    ((∃ i r, p.Has true (.issuingDistributionPoint i) ∧
        i.distributionPoint = some (.nameRelativeToCRLIssuer r)) ∨
     (∃ ds d r, p.Has true (.freshestCRL ds) ∧ d ∈ ds ∧
        d.distributionPoint = some (.nameRelativeToCRLIssuer r)))
  | .unprocessableCriticalAccessMethod =>
    ∃ ads a, p.Has true (.authorityInfoAccess ads) ∧ a ∈ ads ∧
      R.processesAccessMethod a.accessMethod = false
  | .unsupportedIssuingDistributionPoint =>
    oidIssuingDistributionPoint ∉ R.oids ∧ p.HasOid oidIssuingDistributionPoint
  | .unprocessableIdpField f =>
    ∃ i, p.HasV (.issuingDistributionPoint i) ∧ i.Asserts f ∧ R.processesIdpField f = false
  | .unrecognizedCriticalEntry o =>
    ∃ r ps e, (r, ps) ∈ p.entryPairs ∧ (e, EntryExtnContent.opaque) ∈ ps ∧ e.extnID = o ∧
      e.critical = true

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
def ParsedCrl.Usable (R : CrlRecognition) (p : ParsedCrl) : Prop := ∀ u, ¬ p.Unusable R u

/-! ## Part 6. The rules of section 5 -/

/- RFC text (verbatim):
RFC 5280 4.2.1.7:
   As with Section 4.2.1.6, this extension is used to associate Internet
   style identities with the certificate issuer.  Issuer alternative
   name MUST be encoded as in 4.2.1.6.  Issuer alternative names are not
   processed as part of the certification path validation algorithm in
   Section 6.  (That is, issuer alternative names are not used in name
   chaining and name constraints are not enforced.)
-/
/-- A general name breaks the encoding rules of 4.2.1.6 that 4.2.1.7 applies
to issuer alternative names: the same checks as `CertRule.altNameEmpty`,
`altNameIPAddressLength`, `altNameDnsSyntax`, `altNameRfc822Syntax`,
`altNameUriSyntax` and `attributeValueSyntax`. -/
def BreaksAltNameEncoding : GeneralName → Prop
  | .rfc822Name s => s = [] ∨ ¬ Mailbox s.codes
  | .dNSName s => s = [] ∨ ¬ ((DnsPreferred s.codes ∧ s.codes ≠ [32]) ∨ DnsWildcard s.codes)
  | .uniformResourceIdentifier s => s = [] ∨ ¬ Uri5280 s.codes
  | .iPAddress b => b.length ≠ 4 ∧ b.length ≠ 16
  | .directoryName n => n = [] ∨ ∃ r ∈ n, ∃ a ∈ r, ¬ AttributeValueOk a.type a.value
  | _ => False

/- RFC text (verbatim):
RFC 5280 5:
   Conforming CAs are not required to issue CRLs if other revocation or
   certificate status mechanisms are provided.  When CRLs are issued,
   the CRLs MUST be version 2 CRLs, include the date by which the next
   CRL will be issued in the nextUpdate field (Section 5.1.2.5), include
   the CRL number extension (Section 5.2.3), and include the authority
   key identifier extension (Section 5.2.1).  Conforming applications
   that support CRLs are REQUIRED to process both version 1 and version
   2 complete CRLs that provide revocation information for all
   certificates issued by one CA.  Conforming applications are not
   required to support processing of delta CRLs, indirect CRLs, or CRLs
   with a scope other than all certificates issued by one CA.
-/
/-- Each MUST or MUST NOT of section 5 that can be checked from the CRL
alone and that the RFC does not require applications to accept when
broken. A conforming CRL issuer never issues a CRL that breaks one; an
application may reject one that does. -/
inductive CrlRule where
  /- RFC text (verbatim):
RFC 5280 5.1.1.2:
   This field MUST contain the same algorithm identifier as the
   signature field in the sequence tbsCertList (Section 5.1.2.2).

RFC 5280 5.1.2.2:
   This field MUST contain the same algorithm identifier as the
   signatureAlgorithm field in the sequence CertificateList (Section
   5.1.1.2).
  -/
  | signatureAlgorithmMismatch
  /- RFC text (verbatim):
RFC 5280 5.1:
        version                 Version OPTIONAL,
                                     -- if present, MUST be v2

RFC 5280 5.1.2.1:
   This optional field describes the version of the encoded CRL.  When
   extensions are used, as required by this profile, this field MUST be
   present and MUST specify version 2 (the integer value is 1).
  -/
  | versionNotV2
  /- RFC text (verbatim):
RFC 5280 5.1:
        revokedCertificates     SEQUENCE OF SEQUENCE  {
             userCertificate         CertificateSerialNumber,
             revocationDate          Time,
             crlEntryExtensions      Extensions OPTIONAL
                                      -- if present, version MUST be v2
                                  }  OPTIONAL,
        crlExtensions           [0]  EXPLICIT Extensions OPTIONAL
                                      -- if present, version MUST be v2

RFC 5280 5.1.2.7:
   This field may only appear if the version is 2 (Section 5.1.2.1).  If
   present, this field is a sequence of one or more CRL extensions.  CRL
   extensions are discussed in Section 5.2.
  -/
  | extensionsWithoutV2
  /- RFC text (verbatim):
RFC 5280 5.1.2.3:
   The issuer name identifies the entity that has signed and issued the
   CRL.  The issuer identity is carried in the issuer field.
   Alternative name forms may also appear in the issuerAltName extension
   (Section 5.2.2).  The issuer field MUST contain a non-empty X.500
   distinguished name (DN).  The issuer field is defined as the X.501
   type Name, and MUST follow the encoding rules for the issuer name
   field in the certificate (Section 4.1.2.4).
  -/
  | issuerEmpty
  /- RFC text (verbatim):
RFC 5280 5.1.2.3:
   The issuer name identifies the entity that has signed and issued the
   CRL.  The issuer identity is carried in the issuer field.
   Alternative name forms may also appear in the issuerAltName extension
   (Section 5.2.2).  The issuer field MUST contain a non-empty X.500
   distinguished name (DN).  The issuer field is defined as the X.501
   type Name, and MUST follow the encoding rules for the issuer name
   field in the certificate (Section 4.1.2.4).
  -/
  | attributeValueSyntax
  /- RFC text (verbatim):
RFC 5280 5.1.2.4:
   Where encoded as UTCTime, thisUpdate MUST be specified and
   interpreted as defined in Section 4.1.2.5.1.  Where encoded as
   GeneralizedTime, thisUpdate MUST be specified and interpreted as
   defined in Section 4.1.2.5.2.

RFC 5280 5.1.2.5:
   Where encoded as UTCTime, nextUpdate MUST be specified and
   interpreted as defined in Section 4.1.2.5.1.  Where encoded as
   GeneralizedTime, nextUpdate MUST be specified and interpreted as
   defined in Section 4.1.2.5.2.

RFC 5280 5.1.2.6:
   When there are no revoked certificates, the revoked certificates list
   MUST be absent.  Otherwise, revoked certificates are listed by their
   serial numbers.  Certificates revoked by the CA are uniquely
   identified by the certificate serial number.  The date on which the
   revocation occurred is specified.  The time for revocationDate MUST
   be expressed as described in Section 5.1.2.4.  Additional information
   may be supplied in CRL entry extensions; CRL entry extensions are
   discussed in Section 5.3.

RFC 5280 5.3.2:
   The GeneralizedTime values included in this field MUST be expressed
   in Greenwich Mean Time (Zulu), and MUST be specified and interpreted
   as defined in Section 4.1.2.5.2.

RFC 5280 4.1.2.5.2:
   For the purposes of this profile, GeneralizedTime values MUST be
   expressed in Greenwich Mean Time (Zulu) and MUST include seconds
   (i.e., times are YYYYMMDDHHMMSSZ), even where the number of seconds
   is zero.  GeneralizedTime values MUST NOT include fractional seconds.
  -/
  | fractionalSeconds
  /- RFC text (verbatim):
RFC 5280 5.1.2.5:
   Conforming CRL issuers MUST include the nextUpdate field in all CRLs.
   Note that the ASN.1 syntax of TBSCertList describes this field as
   OPTIONAL, which is consistent with the ASN.1 structure defined in
   [X.509].  The behavior of clients processing CRLs that omit
   nextUpdate is not specified by this profile.
  -/
  | nextUpdateMissing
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
  | revokedListEmpty
  /- RFC text (verbatim):
RFC 5280 5:
   Conforming CAs are not required to issue CRLs if other revocation or
   certificate status mechanisms are provided.  When CRLs are issued,
   the CRLs MUST be version 2 CRLs, include the date by which the next
   CRL will be issued in the nextUpdate field (Section 5.1.2.5), include
   the CRL number extension (Section 5.2.3), and include the authority
   key identifier extension (Section 5.2.1).  Conforming applications
   that support CRLs are REQUIRED to process both version 1 and version
   2 complete CRLs that provide revocation information for all
   certificates issued by one CA.  Conforming applications are not
   required to support processing of delta CRLs, indirect CRLs, or CRLs
   with a scope other than all certificates issued by one CA.

RFC 5280 5.2:
   Conforming CRL issuers are REQUIRED to include the authority key
   identifier (Section 5.2.1) and the CRL number (Section 5.2.3)
   extensions in all CRLs issued.

RFC 5280 5.2.1:
   Conforming CRL issuers MUST use the key identifier method, and MUST
   include this extension in all CRLs issued.
  -/
  | authorityKeyIdentifierMissing
  /- RFC text (verbatim):
RFC 5280 5.2.1:
   Conforming CRL issuers MUST use the key identifier method, and MUST
   include this extension in all CRLs issued.
  -/
  | authorityKeyIdentifierNoKeyId
  /- RFC text (verbatim):
RFC 5280 5.2.2:
   The OID and syntax for this CRL extension are defined in Section
   4.2.1.7.

RFC 5280 4.2.1.7:
   As with Section 4.2.1.6, this extension is used to associate Internet
   style identities with the certificate issuer.  Issuer alternative
   name MUST be encoded as in 4.2.1.6.  Issuer alternative names are not
   processed as part of the certification path validation algorithm in
   Section 6.  (That is, issuer alternative names are not used in name
   chaining and name constraints are not enforced.)
  -/
  | issuerAltNameEncoding
  /- RFC text (verbatim):
RFC 5280 5:
   Conforming CAs are not required to issue CRLs if other revocation or
   certificate status mechanisms are provided.  When CRLs are issued,
   the CRLs MUST be version 2 CRLs, include the date by which the next
   CRL will be issued in the nextUpdate field (Section 5.1.2.5), include
   the CRL number extension (Section 5.2.3), and include the authority
   key identifier extension (Section 5.2.1).  Conforming applications
   that support CRLs are REQUIRED to process both version 1 and version
   2 complete CRLs that provide revocation information for all
   certificates issued by one CA.  Conforming applications are not
   required to support processing of delta CRLs, indirect CRLs, or CRLs
   with a scope other than all certificates issued by one CA.

RFC 5280 5.2:
   Conforming CRL issuers are REQUIRED to include the authority key
   identifier (Section 5.2.1) and the CRL number (Section 5.2.3)
   extensions in all CRLs issued.

RFC 5280 5.2.3:
   The CRL number is a non-critical CRL extension that conveys a
   monotonically increasing sequence number for a given CRL scope and
   CRL issuer.  This extension allows users to easily determine when a
   particular CRL supersedes another CRL.  CRL numbers also support the
   identification of complementary complete CRLs and delta CRLs.  CRL
   issuers conforming to this profile MUST include this extension in all
   CRLs and MUST mark this extension as non-critical.
  -/
  | crlNumberMissing
  /- RFC text (verbatim):
RFC 5280 5.2.3:
   The CRL number is a non-critical CRL extension that conveys a
   monotonically increasing sequence number for a given CRL scope and
   CRL issuer.  This extension allows users to easily determine when a
   particular CRL supersedes another CRL.  CRL numbers also support the
   identification of complementary complete CRLs and delta CRLs.  CRL
   issuers conforming to this profile MUST include this extension in all
   CRLs and MUST mark this extension as non-critical.
  -/
  | crlNumberCritical
  /- RFC text (verbatim):
RFC 5280 5.2.3:
   Given the requirements above, CRL numbers can be expected to contain
   long integers.  CRL verifiers MUST be able to handle CRLNumber values
   up to 20 octets.  Conforming CRL issuers MUST NOT use CRLNumber
   values longer than 20 octets.

RFC 5280 5.2.4:
   BaseCRLNumber ::= CRLNumber
  -/
  | crlNumberTooLong
  /- RFC text (verbatim):
RFC 5280 5.2.4:
   When a conforming CRL issuer generates a delta CRL, the delta CRL
   MUST include a critical delta CRL indicator extension.
  -/
  | deltaIndicatorNotCritical
  /- RFC text (verbatim):
RFC 5280 5.2.5:
   Conforming CRLs issuers MUST NOT issue CRLs where the DER encoding of
   the issuing distribution point extension is an empty sequence.  That
   is, if onlyContainsUserCerts, onlyContainsCACerts, indirectCRL, and
   onlyContainsAttributeCerts are all FALSE, then either the
   distributionPoint field or the onlySomeReasons field MUST be present.
  -/
  | idpEmpty
  /- RFC text (verbatim):
RFC 5280 5.2.5:
        -- at most one of onlyContainsUserCerts, onlyContainsCACerts,
        -- and onlyContainsAttributeCerts may be set to TRUE.
  -/
  | idpSeveralOnly
  /- RFC text (verbatim):
RFC 5280 5.2.5:
   If the scope of the CRL only includes end entity public key
   certificates, then onlyContainsUserCerts MUST be set to TRUE.  If the
   scope of the CRL only includes CA certificates, then
   onlyContainsCACerts MUST be set to TRUE.  If either
   onlyContainsUserCerts or onlyContainsCACerts is set to TRUE, then the
   scope of the CRL MUST NOT include any version 1 or version 2
   certificates.  Conforming CRLs issuers MUST set the
   onlyContainsAttributeCerts boolean to FALSE.
  -/
  | idpAttributeCerts
  /- RFC text (verbatim):
RFC 5280 5.2.6:
   The freshest CRL extension identifies how delta CRL information for
   this complete CRL is obtained.  Conforming CRL issuers MUST mark this
   extension as non-critical.  This extension MUST NOT appear in delta
   CRLs.
  -/
  | freshestCrlCritical
  /- RFC text (verbatim):
RFC 5280 5.2.6:
   The freshest CRL extension identifies how delta CRL information for
   this complete CRL is obtained.  Conforming CRL issuers MUST mark this
   extension as non-critical.  This extension MUST NOT appear in delta
   CRLs.
  -/
  | freshestCrlInDelta
  /- RFC text (verbatim):
RFC 5280 5.2.6:
   The same syntax is used for this extension as the
   cRLDistributionPoints certificate extension, and is described in
   Section 4.2.1.13.  However, only the distribution point field is
   meaningful in this context.  The reasons and cRLIssuer fields MUST be
   omitted from this CRL extension.
  -/
  | freshestCrlReasonsOrIssuer
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   This CRL extension MUST be marked as non-critical.
  -/
  | authorityInfoAccessCritical
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   When present in a CRL, this extension MUST include at least one
   AccessDescription specifying id-ad-caIssuers as the accessMethod.
   The id-ad-caIssuers OID is used when the information available lists
   certificates that can be used to verify the signature on the CRL
   (i.e., certificates that have a subject name that matches the issuer
   name on the CRL and that have a subject public key that corresponds
   to the private key used to sign the CRL).  Access method types other
   than id-ad-caIssuers MUST NOT be included.  At least one instance of
   AccessDescription SHOULD specify an accessLocation that is an HTTP
   [RFC2616] or LDAP [RFC4516] URI.
  -/
  | authorityInfoAccessNoCaIssuers
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   When present in a CRL, this extension MUST include at least one
   AccessDescription specifying id-ad-caIssuers as the accessMethod.
   The id-ad-caIssuers OID is used when the information available lists
   certificates that can be used to verify the signature on the CRL
   (i.e., certificates that have a subject name that matches the issuer
   name on the CRL and that have a subject public key that corresponds
   to the private key used to sign the CRL).  Access method types other
   than id-ad-caIssuers MUST NOT be included.  At least one instance of
   AccessDescription SHOULD specify an accessLocation that is an HTTP
   [RFC2616] or LDAP [RFC4516] URI.
  -/
  | authorityInfoAccessOtherMethod
  /- RFC text (verbatim):
RFC 5280 5.2.7:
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
  -/
  | accessLdapUrl
  /- RFC text (verbatim):
RFC 5280 5.3.1:
   The removeFromCRL (8) reasonCode value may only appear in delta CRLs
   and indicates that a certificate is to be removed from a CRL because
   either the certificate expired or was removed from hold.  All other
   reason codes may appear in any CRL and indicate that the specified
   certificate should be considered revoked.
  -/
  | removeFromCrlOutsideDelta
  /- RFC text (verbatim):
RFC 5280 5.3.3:
   CRL issuers MUST mark this extension as critical since an
   implementation that ignored this extension could not correctly
   attribute CRL entries to certificates.  This specification RECOMMENDS
   that implementations recognize this extension.
  -/
  | certificateIssuerNotCritical
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 5:
   Conforming CAs are not required to issue CRLs if other revocation or
   certificate status mechanisms are provided.  When CRLs are issued,
   the CRLs MUST be version 2 CRLs, include the date by which the next
   CRL will be issued in the nextUpdate field (Section 5.1.2.5), include
   the CRL number extension (Section 5.2.3), and include the authority
   key identifier extension (Section 5.2.1).  Conforming applications
   that support CRLs are REQUIRED to process both version 1 and version
   2 complete CRLs that provide revocation information for all
   certificates issued by one CA.  Conforming applications are not
   required to support processing of delta CRLs, indirect CRLs, or CRLs
   with a scope other than all certificates issued by one CA.
-/
def ParsedCrl.Violates (p : ParsedCrl) : CrlRule → Prop
  | .signatureAlgorithmMismatch =>
    p.crl.signatureAlgorithm.der.encode ≠ p.tbs.signature.der.encode
  | .versionNotV2 => ∃ v, p.tbs.version = some v ∧ v ≠ 1
  | .extensionsWithoutV2 =>
    (p.tbs.crlExtensions.isSome = true ∨ ∃ r ∈ p.entries, r.crlEntryExtensions.isSome = true) ∧
      p.tbs.version ≠ some 1
  | .issuerEmpty => p.tbs.issuer = []
  | .attributeValueSyntax => ∃ r ∈ p.tbs.issuer, ∃ a ∈ r, ¬ AttributeValueOk a.type a.value
  | .fractionalSeconds =>
    (∃ t ∈ p.times, t.dateTime.frac ≠ []) ∨
    ∃ r ps d, (r, ps) ∈ p.entryPairs ∧ EntryExtValue.invalidityDate d ∈ entryValues ps ∧ d.frac ≠ []
  | .nextUpdateMissing => p.tbs.nextUpdate = none
  | .revokedListEmpty => p.tbs.revokedCertificates = some []
  | .authorityKeyIdentifierMissing =>
    p.tbs.version = some 1 ∧ ¬ p.HasOid oidAuthorityKeyIdentifier
  | .authorityKeyIdentifierNoKeyId => ∃ i s, p.HasV (.authorityKeyIdentifier none i s)
  | .issuerAltNameEncoding =>
    ∃ gs g, p.HasV (.issuerAltName gs) ∧ g ∈ gs ∧ BreaksAltNameEncoding g
  | .crlNumberMissing => p.tbs.version = some 1 ∧ ¬ p.HasOid oidCrlNumber
  | .crlNumberCritical => p.CriticalOid oidCrlNumber
  | .crlNumberTooLong =>
    ∃ n, (p.HasV (.crlNumber n) ∨ p.HasV (.deltaCrlIndicator n)) ∧ (intContent n).length > 20
  | .deltaIndicatorNotCritical =>
    ∃ e ∈ p.extensions, e.extnID = oidDeltaCrlIndicator ∧ e.critical = false
  | .idpEmpty => p.HasV (.issuingDistributionPoint ⟨none, false, false, none, false, false⟩)
  | .idpSeveralOnly =>
    ∃ i, p.HasV (.issuingDistributionPoint i) ∧
      1 < ([i.onlyContainsUserCerts, i.onlyContainsCACerts, i.onlyContainsAttributeCerts].filter id).length
  | .idpAttributeCerts =>
    ∃ i, p.HasV (.issuingDistributionPoint i) ∧ i.onlyContainsAttributeCerts = true
  | .freshestCrlCritical => p.CriticalOid oidFreshestCrl
  | .freshestCrlInDelta => p.IsDelta ∧ p.HasOid oidFreshestCrl
  | .freshestCrlReasonsOrIssuer =>
    ∃ ds d, p.HasV (.freshestCRL ds) ∧ d ∈ ds ∧ (d.reasons.isSome = true ∨ d.cRLIssuer.isSome = true)
  | .authorityInfoAccessCritical => p.CriticalOid oidAuthorityInfoAccess
  | .authorityInfoAccessNoCaIssuers =>
    ∃ ads, p.HasV (.authorityInfoAccess ads) ∧ ¬ ∃ a ∈ ads, a.accessMethod = oidAdCaIssuers
  | .authorityInfoAccessOtherMethod =>
    ∃ ads a, p.HasV (.authorityInfoAccess ads) ∧ a ∈ ads ∧ a.accessMethod ≠ oidAdCaIssuers
  | .accessLdapUrl =>
    ∃ ads a s, p.HasV (.authorityInfoAccess ads) ∧ a ∈ ads ∧
      a.accessLocation = .uniformResourceIdentifier s ∧ UsesLdapScheme s.codes ∧
      ¬ ∃ dn sels, LdapUrl s.codes (some dn) (some sels) ∧ dn ≠ [] ∧ ∀ x ∈ sels, AttributeDescription x
  | .removeFromCrlOutsideDelta =>
    ¬ p.IsDelta ∧ ∃ r ps, (r, ps) ∈ p.entryPairs ∧ EntryExtValue.reasonCode .removeFromCRL ∈ entryValues ps
  | .certificateIssuerNotCritical =>
    ∃ r ps e gs, (r, ps) ∈ p.entryPairs ∧ (e, EntryExtnContent.known (.certificateIssuer gs)) ∈ ps ∧
      e.critical = false

/- RFC text (verbatim):
RFC 5280 5:
   Conforming CAs are not required to issue CRLs if other revocation or
   certificate status mechanisms are provided.  When CRLs are issued,
   the CRLs MUST be version 2 CRLs, include the date by which the next
   CRL will be issued in the nextUpdate field (Section 5.1.2.5), include
   the CRL number extension (Section 5.2.3), and include the authority
   key identifier extension (Section 5.2.1).  Conforming applications
   that support CRLs are REQUIRED to process both version 1 and version
   2 complete CRLs that provide revocation information for all
   certificates issued by one CA.  Conforming applications are not
   required to support processing of delta CRLs, indirect CRLs, or CRLs
   with a scope other than all certificates issued by one CA.

RFC 5280 5.1.2.4:
   CRL issuers conforming to this profile MUST encode thisUpdate as
   UTCTime for dates through the year 2049.  CRL issuers conforming to

   this profile MUST encode thisUpdate as GeneralizedTime for dates in
   the year 2050 or later.  Conforming applications MUST be able to
   process dates that are encoded in either UTCTime or GeneralizedTime.
-/
/-- MUSTs of section 5 that bind only the CRL issuer, where the RFC requires
applications to process CRLs that break them. A conforming CRL issuer never
issues such a CRL; an application never rejects one for it. -/
inductive CrlIssuerOnlyRule where
  /- RFC text (verbatim):
RFC 5280 5:
   Conforming CAs are not required to issue CRLs if other revocation or
   certificate status mechanisms are provided.  When CRLs are issued,
   the CRLs MUST be version 2 CRLs, include the date by which the next
   CRL will be issued in the nextUpdate field (Section 5.1.2.5), include
   the CRL number extension (Section 5.2.3), and include the authority
   key identifier extension (Section 5.2.1).  Conforming applications
   that support CRLs are REQUIRED to process both version 1 and version
   2 complete CRLs that provide revocation information for all
   certificates issued by one CA.  Conforming applications are not
   required to support processing of delta CRLs, indirect CRLs, or CRLs
   with a scope other than all certificates issued by one CA.
  -/
  /-- "the CRLs MUST be version 2 CRLs", while applications "are REQUIRED to
  process both version 1 and version 2 complete CRLs". A version 1 CRL has no
  version field and no extensions, so it also lacks the CRL number and
  authority key identifier those MUSTs require; for a version 2 CRL their
  absence is a `CrlRule`. -/
  | version1
  /- RFC text (verbatim):
RFC 5280 5.1.2.4:
   CRL issuers conforming to this profile MUST encode thisUpdate as
   UTCTime for dates through the year 2049.  CRL issuers conforming to

   this profile MUST encode thisUpdate as GeneralizedTime for dates in
   the year 2050 or later.  Conforming applications MUST be able to
   process dates that are encoded in either UTCTime or GeneralizedTime.

RFC 5280 5.1.2.5:
   CRL issuers conforming to this profile MUST encode nextUpdate as
   UTCTime for dates through the year 2049.  CRL issuers conforming to
   this profile MUST encode nextUpdate as GeneralizedTime for dates in
   the year 2050 or later.  Conforming applications MUST be able to
   process dates that are encoded in either UTCTime or GeneralizedTime.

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
  | generalizedTimeBefore2050
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 5:
   Conforming CAs are not required to issue CRLs if other revocation or
   certificate status mechanisms are provided.  When CRLs are issued,
   the CRLs MUST be version 2 CRLs, include the date by which the next
   CRL will be issued in the nextUpdate field (Section 5.1.2.5), include
   the CRL number extension (Section 5.2.3), and include the authority
   key identifier extension (Section 5.2.1).  Conforming applications
   that support CRLs are REQUIRED to process both version 1 and version
   2 complete CRLs that provide revocation information for all
   certificates issued by one CA.  Conforming applications are not
   required to support processing of delta CRLs, indirect CRLs, or CRLs
   with a scope other than all certificates issued by one CA.

RFC 5280 5.1.2.4:
   CRL issuers conforming to this profile MUST encode thisUpdate as
   UTCTime for dates through the year 2049.  CRL issuers conforming to

   this profile MUST encode thisUpdate as GeneralizedTime for dates in
   the year 2050 or later.  Conforming applications MUST be able to
   process dates that are encoded in either UTCTime or GeneralizedTime.
-/
def ParsedCrl.ViolatesIssuerOnly (p : ParsedCrl) : CrlIssuerOnlyRule → Prop
  | .version1 => p.tbs.version = none
  | .generalizedTimeBefore2050 => ∃ t ∈ p.times, ∃ d, t = .gen d ∧ d.year ≤ 2049

/- RFC text (verbatim):
RFC 5280 5.1:
   -- Version, Time, CertificateSerialNumber, and Extensions
   -- are all defined in the ASN.1 in Section 4.1
-/
/-- Forms an application may refuse in a CRL although no MUST forbids them:
the same as `Choice.leapSecond` and `Choice.opaqueNotDer` for certificates,
since the CRL uses the Time and Extensions types of section 4.1. -/
inductive CrlChoice where
  /- RFC text (verbatim):
RFC 5280 5.1.2.4:
   Where encoded as UTCTime, thisUpdate MUST be specified and
   interpreted as defined in Section 4.1.2.5.1.  Where encoded as
   GeneralizedTime, thisUpdate MUST be specified and interpreted as
   defined in Section 4.1.2.5.2.
  -/
  | leapSecond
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
  | opaqueNotDer
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 5.1:
   -- Version, Time, CertificateSerialNumber, and Extensions
   -- are all defined in the ASN.1 in Section 4.1
-/
def ParsedCrl.Uses (p : ParsedCrl) : CrlChoice → Prop
  | .leapSecond =>
    (∃ t ∈ p.times, t.dateTime.second = 60) ∨
    ∃ r ps d, (r, ps) ∈ p.entryPairs ∧ EntryExtValue.invalidityDate d ∈ entryValues ps ∧ d.second = 60
  | .opaqueNotDer =>
    (∃ e, (e, CrlExtnContent.opaque) ∈ p.pairs ∧ ¬ ∃ d : Node, d.IsDer held ∧ d.encode = e.extnValue) ∨
    ∃ r ps e, (r, ps) ∈ p.entryPairs ∧ (e, EntryExtnContent.opaque) ∈ ps ∧ ¬ ∃ d : Node, d.IsDer held ∧ d.encode = e.extnValue

/-! ## Part 7. The receiver contract -/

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
inductive CrlRejection where
  /- RFC text (verbatim):
RFC 5280 5.1:
   The X.509 v2 CRL syntax is as follows.  For signature calculation,
   the data that is to be signed is ASN.1 DER encoded.  ASN.1 DER
   encoding is a tag, length, value encoding system for each element.
  -/
  | notDer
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
  | malformedExtension (oid : Oid)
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
  | malformedEntryExtension (oid : Oid)
  /- RFC text (verbatim):
RFC 5280 5:
   Conforming CAs are not required to issue CRLs if other revocation or
   certificate status mechanisms are provided.  When CRLs are issued,
   the CRLs MUST be version 2 CRLs, include the date by which the next
   CRL will be issued in the nextUpdate field (Section 5.1.2.5), include
   the CRL number extension (Section 5.2.3), and include the authority
   key identifier extension (Section 5.2.1).  Conforming applications
   that support CRLs are REQUIRED to process both version 1 and version
   2 complete CRLs that provide revocation information for all
   certificates issued by one CA.  Conforming applications are not
   required to support processing of delta CRLs, indirect CRLs, or CRLs
   with a scope other than all certificates issued by one CA.
  -/
  | rule (r : CrlRule)
  /- RFC text (verbatim):
RFC 5280 5.1:
   -- Version, Time, CertificateSerialNumber, and Extensions
   -- are all defined in the ASN.1 in Section 4.1
  -/
  | choice (c : CrlChoice)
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
  | unusable (u : UnusableReason)
  deriving Repr

/- RFC text (verbatim):
RFC 5280 5.1:
   The X.509 v2 CRL syntax is as follows.  For signature calculation,
   the data that is to be signed is ASN.1 DER encoded.  ASN.1 DER
   encoding is a tag, length, value encoding system for each element.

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
/-- When a rejection is allowed. -/
def CrlJustified (R : CrlRecognition) (input : Bytes) : CrlRejection → Prop
  | .notDer => ¬ ∃ c, CrlDenotes input c
  | .malformedExtension o =>
    ∃ c, CrlDenotes input c ∧ o ∈ R.oids ∧
      ∃ e ∈ c.tbsCertList.crlExtensions.getD [], e.extnID = o ∧ ¬ ∃ v, CrlExtDecodes o e.extnValue v
  | .malformedEntryExtension o =>
    ∃ c, CrlDenotes input c ∧ o ∈ R.entryOids ∧
      ∃ r ∈ c.tbsCertList.revokedCertificates.getD [], ∃ e ∈ r.extensions,
        e.extnID = o ∧ ¬ ∃ v, EntryExtDecodes o e.extnValue v
  | .rule r =>
    ∃ p : ParsedCrl, (p.Valid R ∨ p.Valid CrlRecognition.full) ∧ p.encode = input ∧ p.Violates r
  | .choice ch => ∃ p : ParsedCrl, p.Valid R ∧ p.encode = input ∧ p.Uses ch
  | .unusable u => ∃ p : ParsedCrl, p.Valid R ∧ p.encode = input ∧ p.Unusable R u

/- RFC text (verbatim):
RFC 5280 5:
   Conforming CAs are not required to issue CRLs if other revocation or
   certificate status mechanisms are provided.  When CRLs are issued,
   the CRLs MUST be version 2 CRLs, include the date by which the next
   CRL will be issued in the nextUpdate field (Section 5.1.2.5), include
   the CRL number extension (Section 5.2.3), and include the authority
   key identifier extension (Section 5.2.1).  Conforming applications
   that support CRLs are REQUIRED to process both version 1 and version
   2 complete CRLs that provide revocation information for all
   certificates issued by one CA.  Conforming applications are not
   required to support processing of delta CRLs, indirect CRLs, or CRLs
   with a scope other than all certificates issued by one CA.

RFC 5280 5.1.2.4:
   this profile MUST encode thisUpdate as GeneralizedTime for dates in
   the year 2050 or later.  Conforming applications MUST be able to
   process dates that are encoded in either UTCTime or GeneralizedTime.

RFC 5280 5.2.3:
   Given the requirements above, CRL numbers can be expected to contain
   long integers.  CRL verifiers MUST be able to handle CRLNumber values
   up to 20 octets.  Conforming CRL issuers MUST NOT use CRLNumber
   values longer than 20 octets.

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
/-- A CRL parser for recognition set `R`:

* every accepted input is the DER encoding of the returned value, which is
  valid under `R`;
* every rejection is justified;
* every CRL that is valid, usable, breaks no `CrlRule` under either the
  local or the full decoding and uses no refusable form is accepted with
  exactly its value. A `CrlIssuerOnlyRule` is not among the conditions:
  version 1 CRLs and GeneralizedTime dates before 2050 must be accepted,
  and so must CRL numbers through 20 octets (`CrlRule.crlNumberTooLong`
  needs more). -/
def CrlParserSpec (R : CrlRecognition) (parse : Bytes → Except CrlRejection ParsedCrl) : Prop :=
  (∀ input p, parse input = .ok p → p.Valid R ∧ p.encode = input) ∧
  (∀ input r, parse input = .error r → CrlJustified R input r) ∧
  (∀ p, p.Valid R → p.Usable R →
    (∀ q : ParsedCrl, (q.Valid R ∨ q.Valid CrlRecognition.full) → q.encode = p.encode →
      ∀ r, ¬ q.Violates r) →
    (∀ ch, ¬ p.Uses ch) →
    parse p.encode = .ok p)

/-! ## Part 8. Combining a complete CRL and a delta CRL (5.2.4) -/

/- RFC text (verbatim):
RFC 5280 5.2.4:
   A complete CRL and a delta CRL MAY be combined if the following four
   conditions are satisfied:

      (a)  The complete CRL and delta CRL have the same issuer.

      (b)  The complete CRL and delta CRL have the same scope.  The two
           CRLs have the same scope if either of the following
           conditions are met:

         (1)  The issuingDistributionPoint extension is omitted from
              both the complete CRL and the delta CRL.

         (2)  The issuingDistributionPoint extension is present in both
              the complete CRL and the delta CRL, and the values for
              each of the fields in the extensions are the same in both
              CRLs.

      (c)  The CRL number of the complete CRL is equal to or greater
           than the BaseCRLNumber specified in the delta CRL.  That is,
           the complete CRL contains (at a minimum) all the revocation
           information held by the referenced base CRL.

      (d)  The CRL number of the complete CRL is less than the CRL
           number of the delta CRL.  That is, the delta CRL follows the
           complete CRL in the numbering sequence.
-/
/-- A complete CRL `c` and a delta CRL `d` may be combined: the same issuer,
the same scope (no issuing distribution point in either, or the same field
values in both), the complete CRL's number at least the delta's base, and
below the delta's number. -/
def Combinable (M : NameMatching) (c d : ParsedCrl) : Prop :=
  DnMatch M c.tbs.issuer d.tbs.issuer ∧
  ((c.idp? = none ∧ d.idp? = none) ∨ ∃ i, c.idp? = some i ∧ d.idp? = some i) ∧
  ∃ nc nd base, c.crlNumber? = some nc ∧ d.crlNumber? = some nd ∧ d.baseCrlNumber? = some base ∧
    base ≤ nc ∧ nc < nd

/- RFC text (verbatim):
RFC 5280 5.2.4:
   An application that supports delta CRLs MUST be able to construct a
   current complete CRL by combining a previously issued complete CRL
   and the most current delta CRL.  An application that supports delta
   CRLs MAY also be able to construct a current complete CRL by
   combining a previously locally constructed complete CRL and the
   current delta CRL.  A delta CRL is considered to be the current one
   if the current time is between the times contained in the thisUpdate
   and nextUpdate fields.  Under some circumstances, the CRL issuer may
   publish one or more delta CRLs before the time indicated by the
   nextUpdate field.  If more than one current delta CRL for a given
   scope is encountered, the application SHOULD consider the one with
   the latest value in thisUpdate to be the most current one.
-/
/-- "A delta CRL is considered to be the current one if the current time is
between the times contained in the thisUpdate and nextUpdate fields." -/
def ParsedCrl.CurrentDelta (d : ParsedCrl) (t : DateTime) : Prop :=
  DateTime.Le d.tbs.thisUpdate.dateTime t ∧ ∃ n, d.tbs.nextUpdate = some n ∧ DateTime.Le t n.dateTime

/-! ## Part 9. The CRL issuer's obligations -/

/- RFC text (verbatim):
RFC 5280 5:
   CRL issuers issue CRLs.  The CRL issuer is either the CA or an entity
   that has been authorized by the CA to issue CRLs.  CAs publish CRLs
   to provide status information about the certificates they issued.
   However, a CA may delegate this responsibility to another trusted
   authority.

RFC 5280 5:
   Each CRL has a particular scope.  The CRL scope is the set of
   certificates that could appear on a given CRL.  For example, the
   scope could be "all certificates issued by CA X", "all CA
   certificates issued by CA X", "all certificates issued by CA X that
   have been revoked for reasons of key compromise and CA compromise",
   or a set of certificates based on arbitrary local information, such
   as "all certificates issued to the NIST employees located in
   Boulder".
-/
/-- A CRL as issued, with the real entity that issued it and the key that
signed it. An observation about issuance, not an assertion that the CRL
conforms. -/
structure IssuedCrlRecord where
  /- RFC text (verbatim):
RFC 5280 5.1:
   The X.509 v2 CRL syntax is as follows.  For signature calculation,
   the data that is to be signed is ASN.1 DER encoded.  ASN.1 DER
   encoding is a tag, length, value encoding system for each element.
  -/
  parsed : ParsedCrl
  /- RFC text (verbatim):
RFC 5280 5.1:
   The X.509 v2 CRL syntax is as follows.  For signature calculation,
   the data that is to be signed is ASN.1 DER encoded.  ASN.1 DER
   encoding is a tag, length, value encoding system for each element.
  -/
  decoded : parsed.crl.Syntax
  /- RFC text (verbatim):
RFC 5280 5:
   CRL issuers issue CRLs.  The CRL issuer is either the CA or an entity
   that has been authorized by the CA to issue CRLs.  CAs publish CRLs
   to provide status information about the certificates they issued.
   However, a CA may delegate this responsibility to another trusted
   authority.

RFC 5280 5.1.2.3:
   The issuer name identifies the entity that has signed and issued the
   CRL.  The issuer identity is carried in the issuer field.
   Alternative name forms may also appear in the issuerAltName extension
   (Section 5.2.2).  The issuer field MUST contain a non-empty X.500
   distinguished name (DN).  The issuer field is defined as the X.501
   type Name, and MUST follow the encoding rules for the issuer name
   field in the certificate (Section 4.1.2.4).
  -/
  issuer : Entity
  /- RFC text (verbatim):
RFC 5280 5.1.1.3:
   CAs that are also CRL issuers MAY use one private key to digitally
   sign certificates and CRLs, or MAY use separate private keys to
   digitally sign certificates and CRLs.  When separate private keys are
   employed, each of the public keys associated with these private keys
   is placed in a separate certificate, one with the keyCertSign bit set
   in the key usage extension, and one with the cRLSign bit set in the
   key usage extension (Section 4.2.1.3).  When separate private keys
   are employed, certificates issued by the CA contain one authority key
   identifier, and the corresponding CRLs contain a different authority
   key identifier.  The use of separate CA certificates for validation
   of certificate signatures and CRL signatures can offer improved
   security characteristics; however, it imposes a burden on
   applications, and it might limit interoperability.  Many applications
   construct a certification path, and then validate the certification
   path (Section 6).  CRL checking in turn requires a separate
   certification path to be constructed and validated for the CA's CRL
   signature validation certificate.  Applications that perform CRL
   checking MUST support certification path validation when certificates
   and CRLs are digitally signed with the same CA private key.  These
   applications SHOULD support certification path validation when
   certificates and CRLs are digitally signed with different CA private
   keys.
  -/
  signingKey : SubjectPublicKeyInfo

/- No RFC rule: the issue date of a CRL -/
def IssuedCrlRecord.thisUpdate (c : IssuedCrlRecord) : DateTime := c.parsed.tbs.thisUpdate.dateTime

/- RFC text (verbatim):
RFC 5280 5.2.5:
   The reason codes associated with a distribution point MUST be
   specified in onlySomeReasons.  If onlySomeReasons does not appear,
   the distribution point MUST contain revocations for all reason codes.
   CAs may use CRL distribution points to partition the CRL on the basis
   of compromise and routine revocation.  In this case, the revocations
   with reason code keyCompromise (1), cACompromise (2), and
   aACompromise (8) appear in one distribution point, and the
   revocations with other reason codes appear in another distribution
   point.
-/
/-- The CRL covers revocations for this reason: every reason when
onlySomeReasons is absent, otherwise the reasons it names. -/
def IssuedCrlRecord.Covers (c : IssuedCrlRecord) (r : CRLReason) : Prop :=
  match c.parsed.idp?.bind IssuingDistributionPoint.onlySomeReasons with
  | none => True
  | some flags => ∃ i, r.flagBit = some i ∧ flags.getD i false = true

/- RFC text (verbatim):
RFC 5280 5:
   A complete CRL lists all unexpired certificates, within its scope,
   that have been revoked for one of the revocation reasons covered by
   the CRL scope.  A full and complete CRL lists all unexpired
   certificates issued by a CA that have been revoked for any reason.
   (Note that since CAs and CRL issuers are identified by name, the
   scope of a CRL is not affected by the key used to sign the CRL or the
   key(s) used to sign certificates.)

RFC 5280 5:
   If the scope of the CRL includes one or more certificates issued by
   an entity other than the CRL issuer, then it is an indirect CRL.  The
   scope of an indirect CRL may be limited to certificates issued by a
   single CA or may include certificates issued by multiple CAs.  If the
   issuer of the indirect CRL is a CA, then the scope of the indirect
   CRL MAY also include certificates issued by the issuer of the CRL.

RFC 5280 5:
   The CRL issuer MAY also generate delta CRLs.  A delta CRL only lists
   those certificates, within its scope, whose revocation status has
   changed since the issuance of a referenced complete CRL.  The
   referenced complete CRL is referred to as a base CRL.  The scope of a
   delta CRL MUST be the same as the base CRL that it references.
-/
/-- Facts the CRL issuer knows that are not in the CRL. They describe the
actual world, including every relevant record. -/
structure CrlIssuanceContext where
  /- No RFC rule: the CRL being judged -/
  current : IssuedCrlRecord
  /- RFC text (verbatim):
RFC 5280 5:
   CRL issuers issue CRLs.  The CRL issuer is either the CA or an entity
   that has been authorized by the CA to issue CRLs.  CAs publish CRLs
   to provide status information about the certificates they issued.
   However, a CA may delegate this responsibility to another trusted
   authority.
  -/
  crls : IssuedCrlRecord → Prop
  /- RFC text (verbatim):
RFC 5280 5:
   CRL issuers issue CRLs.  The CRL issuer is either the CA or an entity
   that has been authorized by the CA to issue CRLs.  CAs publish CRLs
   to provide status information about the certificates they issued.
   However, a CA may delegate this responsibility to another trusted
   authority.
  -/
  certificates : IssuedCertificate → Prop
  /- RFC text (verbatim):
RFC 5280 5.1.2.3:
   The issuer name identifies the entity that has signed and issued the
   CRL.  The issuer identity is carried in the issuer field.
   Alternative name forms may also appear in the issuerAltName extension
   (Section 5.2.2).  The issuer field MUST contain a non-empty X.500
   distinguished name (DN).  The issuer field is defined as the X.501
   type Name, and MUST follow the encoding rules for the issuer name
   field in the certificate (Section 4.1.2.4).
  -/
  matching : NameMatching
  /- RFC text (verbatim):
RFC 5280 4.1.2.4:
   The DirectoryString type is defined as a choice of PrintableString,
   TeletexString, BMPString, UTF8String, and UniversalString.  CAs
   conforming to this profile MUST use either the PrintableString or
   UTF8String encoding of DirectoryString, with two exceptions.  When
   CAs have previously issued certificates with issuer fields with
   attributes encoded using TeletexString, BMPString, or
   UniversalString, then the CA MAY continue to use these encodings of
   the DirectoryString to preserve backward compatibility.  Also, new

   CAs that are added to a domain where existing CAs issue certificates
   with issuer fields with attributes encoded using TeletexString,
   BMPString, or UniversalString MAY encode attributes that they share
   with the existing CAs using the same encodings as the existing CAs
   use.
  -/
  namingDomain : Entity → Nat
  /- RFC text (verbatim):
RFC 5280 5:
   Each CRL has a particular scope.  The CRL scope is the set of
   certificates that could appear on a given CRL.  For example, the
   scope could be "all certificates issued by CA X", "all CA
   certificates issued by CA X", "all certificates issued by CA X that
   have been revoked for reasons of key compromise and CA compromise",
   or a set of certificates based on arbitrary local information, such
   as "all certificates issued to the NIST employees located in
   Boulder".
  -/
  scope : IssuedCrlRecord → IssuedCertificate → Prop
  /- RFC text (verbatim):
RFC 5280 5.2.4:
   The status of a certificate is considered to have changed if it is
   revoked (for any revocation reason, including certificateHold), if it
   is released from hold, or if its revocation reason changes.
  -/
  /-- The revocation state of a certificate at an instant: the reason in
  effect (certificateHold while on hold), or none when it is not revoked. -/
  revocation : IssuedCertificate → DateTime → Option CRLReason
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
  /-- The certificate the i-th entry of a CRL corresponds to. -/
  entryFor : IssuedCrlRecord → Nat → Option IssuedCertificate
  /- RFC text (verbatim):
RFC 5280 5.3:
   Support for the CRL entry extensions defined in this specification is
   optional for conforming CRL issuers and applications.  However, CRL
   issuers SHOULD include reason codes (Section 5.3.1) and invalidity
   dates (Section 5.3.2) whenever this information is available.
  -/
  reasonAvailable : IssuedCertificate → Prop
  /- RFC text (verbatim):
RFC 5280 5.3:
   Support for the CRL entry extensions defined in this specification is
   optional for conforming CRL issuers and applications.  However, CRL
   issuers SHOULD include reason codes (Section 5.3.1) and invalidity
   dates (Section 5.3.2) whenever this information is available.

RFC 5280 5.3.2:
   The invalidity date is a non-critical CRL entry extension that
   provides the date on which it is known or suspected that the private
   key was compromised or that the certificate otherwise became invalid.
   This date may be earlier than the revocation date in the CRL entry,
   which is the date at which the CA processed the revocation.  When a
   revocation is first posted by a CRL issuer in a CRL, the invalidity
   date may precede the date of issue of earlier CRLs, but the
   revocation date SHOULD NOT precede the date of issue of earlier CRLs.
   Whenever this information is available, CRL issuers are strongly
   encouraged to share it with CRL users.
  -/
  invalidityDate : IssuedCertificate → Option DateTime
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
  /-- Identities associated with the issuer of the current CRL. -/
  issuerIdentities : GeneralName → Prop
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   Where the information is available via HTTP or FTP, accessLocation
   MUST be a uniformResourceIdentifier and the URI MUST point to either
   a single DER encoded certificate as specified in [RFC2585] or a
   collection of certificates in a BER or DER encoded "certs-only" CMS
   message as specified in [RFC2797].

RFC 5280 5.2.7:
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
  -/
  accessVia : AccessDescription → AccessTransport
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   Where the information is available via HTTP or FTP, accessLocation
   MUST be a uniformResourceIdentifier and the URI MUST point to either
   a single DER encoded certificate as specified in [RFC2585] or a
   collection of certificates in a BER or DER encoded "certs-only" CMS
   message as specified in [RFC2797].
  -/
  retrieves : GeneralName → Option RetrievedResource
  /- RFC text (verbatim):
RFC 5280 5.2.7:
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
  -/
  ldapCertLocation : AccessDescription → List Nat → List (List Nat) → Prop
  /- RFC text (verbatim):
RFC 5280 5.2.6:
   Each distribution point name provides the location at which a delta
   CRL for this complete CRL can be found.  The scope of these delta
   CRLs MUST be the same as the scope of this complete CRL.  The
   contents of this CRL extension are only used to locate delta CRLs;
   the contents are not used to validate the CRL or the referenced delta
   CRLs.  The encoding conventions defined for distribution points in
   Section 4.2.1.13 apply to this extension.
  -/
  /-- The delta CRLs found at a location. -/
  deltaAt : GeneralName → IssuedCrlRecord → Prop
  /- RFC text (verbatim):
RFC 5280 5.2.4:
   When a conforming CRL issuer generates a delta CRL, the delta CRL
   MUST include a critical delta CRL indicator extension.
  -/
  /-- The CRL issuer generated this CRL as a delta CRL. -/
  generatedAsDelta : IssuedCrlRecord → Prop

/- No RFC rule: strict order of instants -/
def Earlier (a b : DateTime) : Prop := ¬ DateTime.Le b a

/- RFC text (verbatim):
RFC 5280 5:
   A complete CRL lists all unexpired certificates, within its scope,
   that have been revoked for one of the revocation reasons covered by
   the CRL scope.  A full and complete CRL lists all unexpired
   certificates issued by a CA that have been revoked for any reason.
   (Note that since CAs and CRL issuers are identified by name, the
   scope of a CRL is not affected by the key used to sign the CRL or the
   key(s) used to sign certificates.)
-/
/-- The certificate has not expired at `t`. -/
def UnexpiredAt (c : IssuedCertificate) (t : DateTime) : Prop :=
  DateTime.Le t c.parsed.tbs.validity.notAfter.dateTime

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

RFC 5280 5.3.1:
   The reasonCode is a non-critical CRL entry extension that identifies
   the reason for the certificate revocation.  CRL issuers are strongly
   encouraged to include meaningful reason codes in CRL entries;
   however, the reason code CRL entry extension SHOULD be absent instead
   of using the unspecified (0) reasonCode value.
-/
/-- CRL `c` has an entry for `cert`, with reason code `r` (none when the
entry has no reason code). -/
def CrlIssuanceContext.Lists (ctx : CrlIssuanceContext) (c : IssuedCrlRecord)
    (cert : IssuedCertificate) (r : Option CRLReason) : Prop :=
  ∃ i e ps, c.parsed.entryPairs[i]? = some (e, ps) ∧ ctx.entryFor c i = some cert ∧ entryReason? ps = r

/- RFC text (verbatim):
RFC 5280 5.3.1:
   The removeFromCRL (8) reasonCode value may only appear in delta CRLs
   and indicates that a certificate is to be removed from a CRL because
   either the certificate expired or was removed from hold.  All other
   reason codes may appear in any CRL and indicate that the specified
   certificate should be considered revoked.
-/
/-- CRL `c` lists `cert` as revoked: an entry whose reason is not
removeFromCRL. -/
def CrlIssuanceContext.ListsRevoked (ctx : CrlIssuanceContext) (c : IssuedCrlRecord)
    (cert : IssuedCertificate) : Prop :=
  ∃ r, ctx.Lists c cert r ∧ r ≠ some .removeFromCRL

/- RFC text (verbatim):
RFC 5280 5:
   Each CRL has a particular scope.  The CRL scope is the set of
   certificates that could appear on a given CRL.  For example, the
   scope could be "all certificates issued by CA X", "all CA
   certificates issued by CA X", "all certificates issued by CA X that
   have been revoked for reasons of key compromise and CA compromise",
   or a set of certificates based on arbitrary local information, such
   as "all certificates issued to the NIST employees located in
   Boulder".

RFC 5280 5.2.4:
   When a delta CRL is issued, it MUST cover the same set of reasons and
   the same set of certificates that were covered by the base CRL it
   references.  That is, the scope of the delta CRL MUST be the same as
   the scope of the complete CRL referenced as the base.  The referenced
   base CRL and the delta CRL MUST omit the issuing distribution point
   extension or contain identical issuing distribution point extensions.
   Further, the CRL issuer MUST use the same private key to sign the
   delta CRL and any complete CRL that it can be used to update.
-/
/-- Two CRLs have the same scope: the same certificates and the same
reasons. -/
def CrlIssuanceContext.SameScope (ctx : CrlIssuanceContext) (a b : IssuedCrlRecord) : Prop :=
  (∀ cert, ctx.scope a cert ↔ ctx.scope b cert) ∧ (∀ r, a.Covers r ↔ b.Covers r)

/- RFC text (verbatim):
RFC 5280 5.2.4:
   The delta CRL indicator extension contains the single value of type
   BaseCRLNumber.  The CRL number identifies the CRL, complete for a
   given scope, that was used as the starting point in the generation of
   this delta CRL.  A conforming CRL issuer MUST publish the referenced
   base CRL as a complete CRL.  The delta CRL contains all updates to
   the revocation status for that same scope.  The combination of a
   delta CRL plus the referenced base CRL is equivalent to a complete
   CRL, for the applicable scope, at the time of publication of the
   delta CRL.
-/
/-- `b` is the base CRL that delta `d` references: a complete CRL the same
issuer issued with the delta's BaseCRLNumber. -/
def CrlIssuanceContext.BaseOf (ctx : CrlIssuanceContext) (d b : IssuedCrlRecord) : Prop :=
  ctx.crls b ∧ ¬ b.parsed.IsDelta ∧ b.issuer = d.issuer ∧
    ∃ n, d.parsed.baseCrlNumber? = some n ∧ b.parsed.crlNumber? = some n

/- RFC text (verbatim):
RFC 5280 5.2.4:
   When a delta CRL is combined with a complete CRL or a locally
   constructed CRL, the resulting locally constructed CRL has the CRL
   number specified in the CRL number extension found in the delta CRL
   used in its construction.  In addition, the resulting locally
   constructed CRL has the thisUpdate and nextUpdate times specified in

   the corresponding fields of the delta CRL used in its construction.
   In addition, the locally constructed CRL inherits the issuing
   distribution point from the delta CRL.
-/
/-- The locally constructed CRL of complete CRL `b` and delta CRL `d` lists
`cert` as revoked: the delta's entry decides when it has one (removeFromCRL
removes it), and otherwise the complete CRL's. -/
def CrlIssuanceContext.CombinedRevoked (ctx : CrlIssuanceContext) (b d : IssuedCrlRecord)
    (cert : IssuedCertificate) : Prop :=
  ctx.ListsRevoked d cert ∨ ((¬ ∃ r, ctx.Lists d cert r) ∧ ctx.ListsRevoked b cert)

/- RFC text (verbatim):
RFC 5280 5.2.4:
   CRL issuers MUST ensure that the combination of a delta CRL and any
   appropriate complete CRL accurately reflects the current revocation
   status.  The CRL issuer MUST include an entry in the delta CRL for
   each certificate within the scope of the delta CRL whose status has
   changed since the generation of the referenced base CRL:

      (a)  If the certificate is revoked for a reason included in the
           scope of the CRL, list the certificate as revoked.

      (b)  If the certificate is valid and was listed on the referenced
           base CRL or any subsequent CRL with reason code
           certificateHold, and the reason code certificateHold is
           included in the scope of the CRL, list the certificate with
           the reason code removeFromCRL.

      (c)  If the certificate is revoked for a reason outside the scope
           of the CRL, but the certificate was listed on the referenced
           base CRL or any subsequent CRL with a reason code included in
           the scope of this CRL, list the certificate as revoked but
           omit the reason code.

      (d)  If the certificate is revoked for a reason outside the scope
           of the CRL and the certificate was neither listed on the
           referenced base CRL nor any subsequent CRL with a reason code
           included in the scope of this CRL, do not list the
           certificate on this CRL.
-/
/-- `cert` was listed, with a reason code satisfying `P`, on base CRL `b` or a
CRL of the same issuer and scope issued after it and before `d`. -/
def CrlIssuanceContext.ListedSince (ctx : CrlIssuanceContext) (b d : IssuedCrlRecord)
    (cert : IssuedCertificate) (P : Option CRLReason → Prop) : Prop :=
  ∃ c r, ctx.crls c ∧ c.issuer = d.issuer ∧ ctx.SameScope c d ∧
    DateTime.Le b.thisUpdate c.thisUpdate ∧ Earlier c.thisUpdate d.thisUpdate ∧
    ctx.Lists c cert r ∧ P r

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
/-- The domainComponent values of a DN, in order. -/
def dcLabels (n : DName) : List (List Nat) :=
  n.flatMap fun r => r.filterMap fun a =>
    if a.type = oidDomainComponent then
      match a.value with
      | .prim _ c => some (Bytes.codes c)
      | .cons _ _ => none
    else none

/- RFC text (verbatim):
RFC 5280 5:
   Conforming CAs are not required to issue CRLs if other revocation or
   certificate status mechanisms are provided.  When CRLs are issued,
   the CRLs MUST be version 2 CRLs, include the date by which the next
   CRL will be issued in the nextUpdate field (Section 5.1.2.5), include
   the CRL number extension (Section 5.2.3), and include the authority
   key identifier extension (Section 5.2.1).  Conforming applications
   that support CRLs are REQUIRED to process both version 1 and version
   2 complete CRLs that provide revocation information for all
   certificates issued by one CA.  Conforming applications are not
   required to support processing of delta CRLs, indirect CRLs, or CRLs
   with a scope other than all certificates issued by one CA.
-/
/-- Each MUST of section 5 that needs facts only the CRL issuer knows. -/
inductive CrlIssuanceRule where
  /- No RFC rule: the facts describe the CRL being judged -/
  | contextFactsInconsistent
  /- RFC text (verbatim):
RFC 5280 5.1.2.3:
   (Section 5.2.2).  The issuer field MUST contain a non-empty X.500
   distinguished name (DN).  The issuer field is defined as the X.501
   type Name, and MUST follow the encoding rules for the issuer name
   field in the certificate (Section 4.1.2.4).

RFC 5280 4.1.2.4:
   The DirectoryString type is defined as a choice of PrintableString,
   TeletexString, BMPString, UTF8String, and UniversalString.  CAs
   conforming to this profile MUST use either the PrintableString or
   UTF8String encoding of DirectoryString, with two exceptions.  When
   CAs have previously issued certificates with issuer fields with
   attributes encoded using TeletexString, BMPString, or
   UniversalString, then the CA MAY continue to use these encodings of
   the DirectoryString to preserve backward compatibility.  Also, new

   CAs that are added to a domain where existing CAs issue certificates
   with issuer fields with attributes encoded using TeletexString,
   BMPString, or UniversalString MAY encode attributes that they share
   with the existing CAs using the same encodings as the existing CAs
   use.
  -/
  | issuerDirectoryStringEncoding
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
  | issuerIdentityNotInAltName
  /- RFC text (verbatim):
RFC 5280 5:
   A complete CRL lists all unexpired certificates, within its scope,
   that have been revoked for one of the revocation reasons covered by
   the CRL scope.  A full and complete CRL lists all unexpired
   certificates issued by a CA that have been revoked for any reason.
   (Note that since CAs and CRL issuers are identified by name, the
   scope of a CRL is not affected by the key used to sign the CRL or the
   key(s) used to sign certificates.)
  -/
  /-- The definition of a complete CRL, which every CRL without the delta
  CRL indicator claims to be. -/
  | completeCrlMissingEntry
  /- RFC text (verbatim):
RFC 5280 5.2.4:
   The delta CRL indicator extension contains the single value of type
   BaseCRLNumber.  The CRL number identifies the CRL, complete for a
   given scope, that was used as the starting point in the generation of
   this delta CRL.  A conforming CRL issuer MUST publish the referenced
   base CRL as a complete CRL.  The delta CRL contains all updates to
   the revocation status for that same scope.  The combination of a
   delta CRL plus the referenced base CRL is equivalent to a complete
   CRL, for the applicable scope, at the time of publication of the
   delta CRL.
  -/
  | deltaBaseNotPublished
  /- RFC text (verbatim):
RFC 5280 5.2.4:
   When a conforming CRL issuer generates a delta CRL, the delta CRL
   MUST include a critical delta CRL indicator extension.
  -/
  | deltaIndicatorMissing
  /- RFC text (verbatim):
RFC 5280 5:
   The CRL issuer MAY also generate delta CRLs.  A delta CRL only lists
   those certificates, within its scope, whose revocation status has
   changed since the issuance of a referenced complete CRL.  The
   referenced complete CRL is referred to as a base CRL.  The scope of a
   delta CRL MUST be the same as the base CRL that it references.

RFC 5280 5.2.4:
   When a delta CRL is issued, it MUST cover the same set of reasons and
   the same set of certificates that were covered by the base CRL it
   references.  That is, the scope of the delta CRL MUST be the same as
   the scope of the complete CRL referenced as the base.  The referenced
   base CRL and the delta CRL MUST omit the issuing distribution point
   extension or contain identical issuing distribution point extensions.
   Further, the CRL issuer MUST use the same private key to sign the
   delta CRL and any complete CRL that it can be used to update.
  -/
  | deltaScopeDiffers
  /- RFC text (verbatim):
RFC 5280 5.2.4:
   When a delta CRL is issued, it MUST cover the same set of reasons and
   the same set of certificates that were covered by the base CRL it
   references.  That is, the scope of the delta CRL MUST be the same as
   the scope of the complete CRL referenced as the base.  The referenced
   base CRL and the delta CRL MUST omit the issuing distribution point
   extension or contain identical issuing distribution point extensions.
   Further, the CRL issuer MUST use the same private key to sign the
   delta CRL and any complete CRL that it can be used to update.
  -/
  | deltaIdpDiffers
  /- RFC text (verbatim):
RFC 5280 5.2.4:
   When a delta CRL is issued, it MUST cover the same set of reasons and
   the same set of certificates that were covered by the base CRL it
   references.  That is, the scope of the delta CRL MUST be the same as
   the scope of the complete CRL referenced as the base.  The referenced
   base CRL and the delta CRL MUST omit the issuing distribution point
   extension or contain identical issuing distribution point extensions.
   Further, the CRL issuer MUST use the same private key to sign the
   delta CRL and any complete CRL that it can be used to update.
  -/
  | deltaKeyDiffers
  /- RFC text (verbatim):
RFC 5280 5.2.4:
   CRL issuers MUST ensure that the combination of a delta CRL and any
   appropriate complete CRL accurately reflects the current revocation
   status.  The CRL issuer MUST include an entry in the delta CRL for
   each certificate within the scope of the delta CRL whose status has
   changed since the generation of the referenced base CRL:

      (a)  If the certificate is revoked for a reason included in the
           scope of the CRL, list the certificate as revoked.

      (b)  If the certificate is valid and was listed on the referenced
           base CRL or any subsequent CRL with reason code
           certificateHold, and the reason code certificateHold is
           included in the scope of the CRL, list the certificate with
           the reason code removeFromCRL.

      (c)  If the certificate is revoked for a reason outside the scope
           of the CRL, but the certificate was listed on the referenced
           base CRL or any subsequent CRL with a reason code included in
           the scope of this CRL, list the certificate as revoked but
           omit the reason code.

      (d)  If the certificate is revoked for a reason outside the scope
           of the CRL and the certificate was neither listed on the
           referenced base CRL nor any subsequent CRL with a reason code
           included in the scope of this CRL, do not list the
           certificate on this CRL.
  -/
  | deltaInaccurate
  /- RFC text (verbatim):
RFC 5280 5.2.4:
   CRL issuers MUST ensure that the combination of a delta CRL and any
   appropriate complete CRL accurately reflects the current revocation
   status.  The CRL issuer MUST include an entry in the delta CRL for
   each certificate within the scope of the delta CRL whose status has
   changed since the generation of the referenced base CRL:

      (a)  If the certificate is revoked for a reason included in the
           scope of the CRL, list the certificate as revoked.

      (b)  If the certificate is valid and was listed on the referenced
           base CRL or any subsequent CRL with reason code
           certificateHold, and the reason code certificateHold is
           included in the scope of the CRL, list the certificate with
           the reason code removeFromCRL.

      (c)  If the certificate is revoked for a reason outside the scope
           of the CRL, but the certificate was listed on the referenced
           base CRL or any subsequent CRL with a reason code included in
           the scope of this CRL, list the certificate as revoked but
           omit the reason code.

      (d)  If the certificate is revoked for a reason outside the scope
           of the CRL and the certificate was neither listed on the
           referenced base CRL nor any subsequent CRL with a reason code
           included in the scope of this CRL, do not list the
           certificate on this CRL.

RFC 5280 5.2.4:
   The status of a certificate is considered to have changed if it is
   revoked (for any revocation reason, including certificateHold), if it
   is released from hold, or if its revocation reason changes.
  -/
  | deltaChangeNotListed
  /- RFC text (verbatim):
RFC 5280 5.2.4:
   It is appropriate to list a certificate with reason code
   removeFromCRL on a delta CRL even if the certificate was not on hold
   in the referenced base CRL.  If the certificate was placed on hold in
   any CRL issued after the base but before this delta CRL and then
   released from hold, it MUST be listed on the delta CRL with
   revocation reason removeFromCRL.
  -/
  | deltaReleasedHoldNotListed
  /- RFC text (verbatim):
RFC 5280 5.2.4:
   If a certificate revocation notice first appears on a delta CRL, then
   it is possible for the certificate validity period to expire before
   the next complete CRL for the same scope is issued.  In this case,
   the revocation notice MUST be included in all subsequent delta CRLs
   until the revocation notice is included on at least one explicitly
   issued complete CRL for this scope.
  -/
  | deltaNoticeDropped
  /- RFC text (verbatim):
RFC 5280 5.2.3:
   The CRL number is a non-critical CRL extension that conveys a
   monotonically increasing sequence number for a given CRL scope and
   CRL issuer.  This extension allows users to easily determine when a
   particular CRL supersedes another CRL.  CRL numbers also support the
   identification of complementary complete CRLs and delta CRLs.  CRL
   issuers conforming to this profile MUST include this extension in all
   CRLs and MUST mark this extension as non-critical.

RFC 5280 5.2.3:
   If a CRL issuer generates delta CRLs in addition to complete CRLs for
   a given scope, the complete CRLs and delta CRLs MUST share one
   numbering sequence.  If a delta CRL and a complete CRL that cover the
   same scope are issued at the same time, they MUST have the same CRL
   number and provide the same revocation information.  That is, the
   combination of the delta CRL and an acceptable complete CRL MUST
   provide the same revocation information as the simultaneously issued
   complete CRL.
  -/
  | crlNumberNotIncreasing
  /- RFC text (verbatim):
RFC 5280 5.2.3:
   If a CRL issuer generates delta CRLs in addition to complete CRLs for
   a given scope, the complete CRLs and delta CRLs MUST share one
   numbering sequence.  If a delta CRL and a complete CRL that cover the
   same scope are issued at the same time, they MUST have the same CRL
   number and provide the same revocation information.  That is, the
   combination of the delta CRL and an acceptable complete CRL MUST
   provide the same revocation information as the simultaneously issued
   complete CRL.
  -/
  | simultaneousNumberDiffers
  /- RFC text (verbatim):
RFC 5280 5.2.3:
   If a CRL issuer generates delta CRLs in addition to complete CRLs for
   a given scope, the complete CRLs and delta CRLs MUST share one
   numbering sequence.  If a delta CRL and a complete CRL that cover the
   same scope are issued at the same time, they MUST have the same CRL
   number and provide the same revocation information.  That is, the
   combination of the delta CRL and an acceptable complete CRL MUST
   provide the same revocation information as the simultaneously issued
   complete CRL.
  -/
  | simultaneousInformationDiffers
  /- RFC text (verbatim):
RFC 5280 5.2.3:
   If a CRL issuer generates two CRLs (two complete CRLs, two delta
   CRLs, or a complete CRL and a delta CRL) for the same scope at
   different times, the two CRLs MUST NOT have the same CRL number.
   That is, if the this update field (Section 5.1.2.4) in the two CRLs
   are not identical, the CRL numbers MUST be different.
  -/
  | crlNumberReused
  /- RFC text (verbatim):
RFC 5280 5.2.5:
   If a CRL includes an issuingDistributionPoint extension with
   onlySomeReasons present, then every certificate in the scope of the
   CRL that is revoked MUST be assigned a revocation reason other than
   unspecified.  The assigned revocation reason is used to determine on
   which CRL(s) to list the revoked certificate, however, there is no
   requirement to include the reasonCode CRL entry extension in the
   corresponding CRL entry.
  -/
  | unspecifiedReasonInPartition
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
  | idpNameNotInCertificate
  /- RFC text (verbatim):
RFC 5280 5.2.5:
   If the distributionPoint field is absent, the CRL MUST contain
   entries for all revoked unexpired certificates issued by the CRL
   issuer, if any, within the scope of the CRL.
  -/
  | idpWithoutNameMissingEntry
  /- RFC text (verbatim):
RFC 5280 5.2.5:
   If the scope of the CRL only includes certificates issued by the CRL
   issuer, then the indirectCRL boolean MUST be set to FALSE.
   Otherwise, if the scope of the CRL includes certificates issued by
   one or more authorities other than the CRL issuer, the indirectCRL
   boolean MUST be set to TRUE.  The authority responsible for each
   entry is indicated by the certificate issuer CRL entry extension
   (Section 5.3.3).
  -/
  | indirectFlagWrong
  /- RFC text (verbatim):
RFC 5280 5.2.5:
   If the scope of the CRL only includes end entity public key
   certificates, then onlyContainsUserCerts MUST be set to TRUE.  If the
   scope of the CRL only includes CA certificates, then
   onlyContainsCACerts MUST be set to TRUE.  If either
   onlyContainsUserCerts or onlyContainsCACerts is set to TRUE, then the
   scope of the CRL MUST NOT include any version 1 or version 2
   certificates.  Conforming CRLs issuers MUST set the
   onlyContainsAttributeCerts boolean to FALSE.
  -/
  | onlyUserCertsFlagMissing
  /- RFC text (verbatim):
RFC 5280 5.2.5:
   If the scope of the CRL only includes end entity public key
   certificates, then onlyContainsUserCerts MUST be set to TRUE.  If the
   scope of the CRL only includes CA certificates, then
   onlyContainsCACerts MUST be set to TRUE.  If either
   onlyContainsUserCerts or onlyContainsCACerts is set to TRUE, then the
   scope of the CRL MUST NOT include any version 1 or version 2
   certificates.  Conforming CRLs issuers MUST set the
   onlyContainsAttributeCerts boolean to FALSE.
  -/
  | onlyCACertsFlagMissing
  /- RFC text (verbatim):
RFC 5280 5.2.5:
   If the scope of the CRL only includes end entity public key
   certificates, then onlyContainsUserCerts MUST be set to TRUE.  If the
   scope of the CRL only includes CA certificates, then
   onlyContainsCACerts MUST be set to TRUE.  If either
   onlyContainsUserCerts or onlyContainsCACerts is set to TRUE, then the
   scope of the CRL MUST NOT include any version 1 or version 2
   certificates.  Conforming CRLs issuers MUST set the
   onlyContainsAttributeCerts boolean to FALSE.
  -/
  | restrictedScopeOldVersion
  /- RFC text (verbatim):
RFC 5280 5.2.6:
   Each distribution point name provides the location at which a delta
   CRL for this complete CRL can be found.  The scope of these delta
   CRLs MUST be the same as the scope of this complete CRL.  The
   contents of this CRL extension are only used to locate delta CRLs;
   the contents are not used to validate the CRL or the referenced delta
   CRLs.  The encoding conventions defined for distribution points in
   Section 4.2.1.13 apply to this extension.
  -/
  | freshestScopeDiffers
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   Where the information is available via HTTP or FTP, accessLocation
   MUST be a uniformResourceIdentifier and the URI MUST point to either
   a single DER encoded certificate as specified in [RFC2585] or a
   collection of certificates in a BER or DER encoded "certs-only" CMS
   message as specified in [RFC2797].
  -/
  | accessLocationForm
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   Where the information is available via HTTP or FTP, accessLocation
   MUST be a uniformResourceIdentifier and the URI MUST point to either
   a single DER encoded certificate as specified in [RFC2585] or a
   collection of certificates in a BER or DER encoded "certs-only" CMS
   message as specified in [RFC2797].
  -/
  | accessCertificateResource
  /- RFC text (verbatim):
RFC 5280 5.2.7:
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
  -/
  | ldapCertTarget
  /- RFC text (verbatim):
RFC 5280 5.3.3:
   Conforming CRL issuers MUST include in this extension the
   distinguished name (DN) from the issuer field of the certificate that
   corresponds to this CRL entry.  The encoding of the DN MUST be
   identical to the encoding used in the certificate.
  -/
  | certificateIssuerDnMissing
  /- RFC text (verbatim):
RFC 5280 5.2.5:
   If the scope of the CRL only includes certificates issued by the CRL
   issuer, then the indirectCRL boolean MUST be set to FALSE.
   Otherwise, if the scope of the CRL includes certificates issued by
   one or more authorities other than the CRL issuer, the indirectCRL
   boolean MUST be set to TRUE.  The authority responsible for each
   entry is indicated by the certificate issuer CRL entry extension
   (Section 5.3.3).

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
  | entryIssuerMismatch
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 5:
   Conforming CAs are not required to issue CRLs if other revocation or
   certificate status mechanisms are provided.  When CRLs are issued,
   the CRLs MUST be version 2 CRLs, include the date by which the next
   CRL will be issued in the nextUpdate field (Section 5.1.2.5), include
   the CRL number extension (Section 5.2.3), and include the authority
   key identifier extension (Section 5.2.1).  Conforming applications
   that support CRLs are REQUIRED to process both version 1 and version
   2 complete CRLs that provide revocation information for all
   certificates issued by one CA.  Conforming applications are not
   required to support processing of delta CRLs, indirect CRLs, or CRLs
   with a scope other than all certificates issued by one CA.
-/
def CrlIssuanceContext.Violates (ctx : CrlIssuanceContext) : CrlIssuanceRule → Prop
  | .contextFactsInconsistent =>
    ¬ ctx.crls ctx.current ∨
    ∃ i r cert, ctx.current.parsed.entries[i]? = some r ∧ ctx.entryFor ctx.current i = some cert ∧
      r.userCertificate ≠ cert.parsed.tbs.serialNumber
  | .issuerDirectoryStringEncoding =>
    ∃ (a : ATV) (s : Str), (directoryStringBound a.type).isSome = true ∧ a.value = s.der ∧
      s.kind ≠ .printable ∧ s.kind ≠ .utf8 ∧ (∃ r ∈ ctx.current.parsed.tbs.issuer, a ∈ r) ∧
      ¬ ((∃ c, ctx.certificates c ∧ c.issuer = ctx.current.issuer ∧
            Earlier c.issuedAt ctx.current.thisUpdate ∧
            ∃ r ∈ c.parsed.tbs.issuer, ∃ b ∈ r, a.type = b.type ∧
              ∃ old cur : Str, a.value = cur.der ∧ b.value = old.der ∧ cur.kind = old.kind) ∨
         (∃ c, ctx.certificates c ∧
            ctx.namingDomain c.issuer = ctx.namingDomain ctx.current.issuer ∧
            ∃ r ∈ c.parsed.tbs.issuer, ∃ b ∈ r, a.der.encode = b.der.encode))
  | .issuerIdentityNotInAltName =>
    ∃ g, ctx.issuerIdentities g ∧
      (g.form = .rfc822Name ∨ g.form = .dNSName ∨ g.form = .iPAddress ∨
        g.form = .uniformResourceIdentifier) ∧
      ¬ (∃ gs h, ctx.current.parsed.HasV (.issuerAltName gs) ∧ h ∈ gs ∧ h.der.encode = g.der.encode) ∧
      ¬ (∃ s, g = .dNSName s ∧
          List.intercalate [46] (dcLabels ctx.current.parsed.tbs.issuer) = s.codes)
  | .completeCrlMissingEntry =>
    ¬ ctx.current.parsed.IsDelta ∧
    ∃ cert r, ctx.certificates cert ∧ ctx.scope ctx.current cert ∧
      UnexpiredAt cert ctx.current.thisUpdate ∧
      ctx.revocation cert ctx.current.thisUpdate = some r ∧ ctx.current.Covers r ∧
      ¬ ctx.ListsRevoked ctx.current cert
  | .deltaBaseNotPublished =>
    ctx.current.parsed.IsDelta ∧ ¬ ∃ b, ctx.BaseOf ctx.current b
  | .deltaIndicatorMissing =>
    ctx.generatedAsDelta ctx.current ∧ ¬ ctx.current.parsed.IsDelta
  | .deltaScopeDiffers =>
    ctx.current.parsed.IsDelta ∧ ∃ b, ctx.BaseOf ctx.current b ∧ ¬ ctx.SameScope ctx.current b
  | .deltaIdpDiffers =>
    ctx.current.parsed.IsDelta ∧ ∃ b, ctx.BaseOf ctx.current b ∧
      b.parsed.extensionOctets? oidIssuingDistributionPoint ≠
        ctx.current.parsed.extensionOctets? oidIssuingDistributionPoint
  | .deltaKeyDiffers =>
    ctx.current.parsed.IsDelta ∧
    ∃ b, ctx.crls b ∧ ¬ b.parsed.IsDelta ∧ b.issuer = ctx.current.issuer ∧
      Combinable ctx.matching b.parsed ctx.current.parsed ∧
      b.signingKey.der.encode ≠ ctx.current.signingKey.der.encode
  | .deltaInaccurate =>
    ctx.current.parsed.IsDelta ∧
    ∃ b cert, ctx.crls b ∧ ¬ b.parsed.IsDelta ∧ b.issuer = ctx.current.issuer ∧
      Combinable ctx.matching b.parsed ctx.current.parsed ∧
      ctx.certificates cert ∧ ctx.scope ctx.current cert ∧
      ((UnexpiredAt cert ctx.current.thisUpdate ∧
          (∃ r, ctx.revocation cert ctx.current.thisUpdate = some r ∧ ctx.current.Covers r) ∧
          ¬ ctx.CombinedRevoked b ctx.current cert) ∨
       (ctx.revocation cert ctx.current.thisUpdate = none ∧ ctx.CombinedRevoked b ctx.current cert))
  | .deltaChangeNotListed =>
    ctx.current.parsed.IsDelta ∧
    ∃ b cert, ctx.BaseOf ctx.current b ∧ ctx.certificates cert ∧ ctx.scope ctx.current cert ∧
      ctx.revocation cert b.thisUpdate ≠ ctx.revocation cert ctx.current.thisUpdate ∧
      (-- (a) revoked for a reason in the scope
       (∃ r, ctx.revocation cert ctx.current.thisUpdate = some r ∧ ctx.current.Covers r ∧
          ¬ ctx.ListsRevoked ctx.current cert) ∨
       -- (b) valid again after certificateHold
       (ctx.revocation cert ctx.current.thisUpdate = none ∧ ctx.current.Covers .certificateHold ∧
          ctx.ListedSince b ctx.current cert (fun x => x = some CRLReason.certificateHold) ∧
          ¬ ctx.Lists ctx.current cert (some .removeFromCRL)) ∨
       -- (c) revoked for a reason outside the scope, listed before with a reason inside it
       (∃ r, ctx.revocation cert ctx.current.thisUpdate = some r ∧ ¬ ctx.current.Covers r ∧
          ctx.ListedSince b ctx.current cert
            (fun x => x ≠ some .removeFromCRL ∧ ctx.current.Covers (x.getD .unspecified)) ∧
          ¬ ctx.Lists ctx.current cert none) ∨
       -- (d) revoked for a reason outside the scope, never listed with a reason inside it
       (∃ r, ctx.revocation cert ctx.current.thisUpdate = some r ∧ ¬ ctx.current.Covers r ∧
          ¬ ctx.ListedSince b ctx.current cert
            (fun x => x ≠ some .removeFromCRL ∧ ctx.current.Covers (x.getD .unspecified)) ∧
          ∃ x, ctx.Lists ctx.current cert x))
  | .deltaReleasedHoldNotListed =>
    ctx.current.parsed.IsDelta ∧
    ∃ b c cert, ctx.BaseOf ctx.current b ∧ ctx.crls c ∧ c.issuer = ctx.current.issuer ∧
      Earlier b.thisUpdate c.thisUpdate ∧ Earlier c.thisUpdate ctx.current.thisUpdate ∧
      ctx.Lists c cert (some .certificateHold) ∧
      ctx.revocation cert ctx.current.thisUpdate = none ∧
      ¬ ctx.Lists ctx.current cert (some .removeFromCRL)
  | .deltaNoticeDropped =>
    ctx.current.parsed.IsDelta ∧
    ∃ d cert, ctx.crls d ∧ d.parsed.IsDelta ∧ d.issuer = ctx.current.issuer ∧
      ctx.SameScope d ctx.current ∧ Earlier d.thisUpdate ctx.current.thisUpdate ∧
      ctx.ListsRevoked d cert ∧
      (¬ ∃ c, ctx.crls c ∧ ¬ c.parsed.IsDelta ∧ c.issuer = ctx.current.issuer ∧
          ctx.SameScope c ctx.current ∧ DateTime.Le c.thisUpdate d.thisUpdate ∧
          ctx.ListsRevoked c cert) ∧
      ¬ UnexpiredAt cert ctx.current.thisUpdate ∧
      (¬ ∃ c, ctx.crls c ∧ ¬ c.parsed.IsDelta ∧ c.issuer = ctx.current.issuer ∧
          ctx.SameScope c ctx.current ∧ DateTime.Le d.thisUpdate c.thisUpdate ∧
          DateTime.Le c.thisUpdate ctx.current.thisUpdate ∧ ctx.ListsRevoked c cert) ∧
      ¬ ctx.ListsRevoked ctx.current cert
  | .crlNumberNotIncreasing =>
    ∃ c nc n, ctx.crls c ∧ c.issuer = ctx.current.issuer ∧ ctx.SameScope c ctx.current ∧
      Earlier c.thisUpdate ctx.current.thisUpdate ∧
      c.parsed.crlNumber? = some nc ∧ ctx.current.parsed.crlNumber? = some n ∧ n ≤ nc
  | .simultaneousNumberDiffers =>
    ∃ c, ctx.crls c ∧ c.issuer = ctx.current.issuer ∧ ctx.SameScope c ctx.current ∧
      (c.parsed.IsDelta ↔ ¬ ctx.current.parsed.IsDelta) ∧
      c.parsed.tbs.thisUpdate.der.encode = ctx.current.parsed.tbs.thisUpdate.der.encode ∧
      c.parsed.crlNumber? ≠ ctx.current.parsed.crlNumber?
  | .simultaneousInformationDiffers =>
    ctx.current.parsed.IsDelta ∧
    ∃ c b cert, ctx.crls c ∧ ¬ c.parsed.IsDelta ∧ c.issuer = ctx.current.issuer ∧
      ctx.SameScope c ctx.current ∧
      c.parsed.tbs.thisUpdate.der.encode = ctx.current.parsed.tbs.thisUpdate.der.encode ∧
      ctx.crls b ∧ ¬ b.parsed.IsDelta ∧ b.issuer = ctx.current.issuer ∧
      Combinable ctx.matching b.parsed ctx.current.parsed ∧
      ctx.certificates cert ∧ ctx.scope ctx.current cert ∧
      ¬ (ctx.CombinedRevoked b ctx.current cert ↔ ctx.ListsRevoked c cert)
  | .crlNumberReused =>
    ∃ c n, ctx.crls c ∧ c.issuer = ctx.current.issuer ∧ ctx.SameScope c ctx.current ∧
      c.parsed.tbs.thisUpdate.der.encode ≠ ctx.current.parsed.tbs.thisUpdate.der.encode ∧
      c.parsed.crlNumber? = some n ∧ ctx.current.parsed.crlNumber? = some n
  | .unspecifiedReasonInPartition =>
    ∃ i flags cert, ctx.current.parsed.idp? = some i ∧ i.onlySomeReasons = some flags ∧
      ctx.certificates cert ∧ ctx.scope ctx.current cert ∧
      ctx.revocation cert ctx.current.thisUpdate = some .unspecified
  | .idpNameNotInCertificate =>
    ∃ i n cert, ctx.current.parsed.idp? = some i ∧ i.distributionPoint = some n ∧
      ctx.certificates cert ∧ ctx.scope ctx.current cert ∧
      ¬ ∃ ds d names g h, cert.parsed.HasV (.cRLDistributionPoints ds) ∧ d ∈ ds ∧
          cert.parsed.DistributionPointNames d names ∧ g ∈ names ∧
          h ∈ ctx.current.parsed.pointNames n ∧ g.der.encode = h.der.encode
  | .idpWithoutNameMissingEntry =>
    ∃ i cert r, ctx.current.parsed.idp? = some i ∧ i.distributionPoint = none ∧
      ctx.certificates cert ∧ ctx.scope ctx.current cert ∧ cert.issuer = ctx.current.issuer ∧
      UnexpiredAt cert ctx.current.thisUpdate ∧
      ctx.revocation cert ctx.current.thisUpdate = some r ∧
      ¬ ctx.ListsRevoked ctx.current cert
  | .indirectFlagWrong =>
    let indirect := ∃ cert, ctx.certificates cert ∧ ctx.scope ctx.current cert ∧
      cert.issuer ≠ ctx.current.issuer
    let flagged := ∃ i, ctx.current.parsed.idp? = some i ∧ i.indirectCRL = true
    (indirect ∧ ¬ flagged) ∨ (¬ indirect ∧ flagged)
  | .onlyUserCertsFlagMissing =>
    (∃ cert, ctx.certificates cert ∧ ctx.scope ctx.current cert) ∧
    (∀ cert, ctx.certificates cert → ctx.scope ctx.current cert → ¬ cert.parsed.isCA) ∧
    ¬ ∃ i, ctx.current.parsed.idp? = some i ∧ i.onlyContainsUserCerts = true
  | .onlyCACertsFlagMissing =>
    (∃ cert, ctx.certificates cert ∧ ctx.scope ctx.current cert) ∧
    (∀ cert, ctx.certificates cert → ctx.scope ctx.current cert → cert.parsed.isCA) ∧
    ¬ ∃ i, ctx.current.parsed.idp? = some i ∧ i.onlyContainsCACerts = true
  | .restrictedScopeOldVersion =>
    (∃ i, ctx.current.parsed.idp? = some i ∧
      (i.onlyContainsUserCerts = true ∨ i.onlyContainsCACerts = true)) ∧
    ∃ cert, ctx.certificates cert ∧ ctx.scope ctx.current cert ∧
      (cert.parsed.tbs.version = 0 ∨ cert.parsed.tbs.version = 1)
  | .freshestScopeDiffers =>
    ∃ ds d n g dl, ctx.current.parsed.HasV (.freshestCRL ds) ∧ d ∈ ds ∧ d.distributionPoint = some n ∧
      g ∈ ctx.current.parsed.pointNames n ∧ ctx.deltaAt g dl ∧ ¬ ctx.SameScope dl ctx.current
  | .accessLocationForm =>
    ∃ ads a, ctx.current.parsed.HasV (.authorityInfoAccess ads) ∧ a ∈ ads ∧
      (ctx.accessVia a = .http ∨ ctx.accessVia a = .ftp) ∧ ¬ a.accessLocation.isUri
  | .accessCertificateResource =>
    ∃ ads a, ctx.current.parsed.HasV (.authorityInfoAccess ads) ∧ a ∈ ads ∧
      (ctx.accessVia a = .http ∨ ctx.accessVia a = .ftp ∨
        ∃ s, a.accessLocation = .uniformResourceIdentifier s ∧ HttpOrFtpUri s) ∧
      ¬ ∃ resource, ctx.retrieves a.accessLocation = some resource ∧ resource.CertificateFormat
  | .ldapCertTarget =>
    ∃ ads a s dn sels, ctx.current.parsed.HasV (.authorityInfoAccess ads) ∧ a ∈ ads ∧
      a.accessLocation = .uniformResourceIdentifier s ∧ LdapUrl s.codes (some dn) (some sels) ∧
      ¬ ctx.ldapCertLocation a dn sels
  | .certificateIssuerDnMissing =>
    ∃ i e ps gs cert, ctx.current.parsed.entryPairs[i]? = some (e, ps) ∧
      EntryExtValue.certificateIssuer gs ∈ entryValues ps ∧ ctx.entryFor ctx.current i = some cert ∧
      ¬ ∃ n, GeneralName.directoryName n ∈ gs ∧ n.der.encode = cert.parsed.tbs.issuer.der.encode
  | .entryIssuerMismatch =>
    ∃ i gs cert, ctx.current.parsed.entryIssuers[i]? = some gs ∧
      ctx.entryFor ctx.current i = some cert ∧
      ¬ ∃ n, GeneralName.directoryName n ∈ gs ∧ DnMatch ctx.matching n cert.parsed.tbs.issuer

/- RFC text (verbatim):
RFC 5280 5.1.2.5:
   This field indicates the date by which the next CRL will be issued.
   The next CRL could be issued before the indicated date, but it will
   not be issued any later than the indicated date.  CRL issuers SHOULD
   issue CRLs with a nextUpdate time equal to or later than all previous
   CRLs.  nextUpdate may be encoded as UTCTime or GeneralizedTime.

RFC 5280 5.2.2:
   Conforming CRL issuers SHOULD mark the issuerAltName extension as
   non-critical.

RFC 5280 5.2.7:
   When present in a CRL, this extension MUST include at least one
   AccessDescription specifying id-ad-caIssuers as the accessMethod.
   The id-ad-caIssuers OID is used when the information available lists
   certificates that can be used to verify the signature on the CRL
   (i.e., certificates that have a subject name that matches the issuer
   name on the CRL and that have a subject public key that corresponds
   to the private key used to sign the CRL).  Access method types other
   than id-ad-caIssuers MUST NOT be included.  At least one instance of
   AccessDescription SHOULD specify an accessLocation that is an HTTP
   [RFC2616] or LDAP [RFC4516] URI.

RFC 5280 5.2.7:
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

RFC 5280 5.3:
   Support for the CRL entry extensions defined in this specification is
   optional for conforming CRL issuers and applications.  However, CRL
   issuers SHOULD include reason codes (Section 5.3.1) and invalidity
   dates (Section 5.3.2) whenever this information is available.

RFC 5280 5.3.1:
   The reasonCode is a non-critical CRL entry extension that identifies
   the reason for the certificate revocation.  CRL issuers are strongly
   encouraged to include meaningful reason codes in CRL entries;
   however, the reason code CRL entry extension SHOULD be absent instead
   of using the unspecified (0) reasonCode value.

RFC 5280 5.3.2:
   The invalidity date is a non-critical CRL entry extension that
   provides the date on which it is known or suspected that the private
   key was compromised or that the certificate otherwise became invalid.
   This date may be earlier than the revocation date in the CRL entry,
   which is the date at which the CA processed the revocation.  When a
   revocation is first posted by a CRL issuer in a CRL, the invalidity
   date may precede the date of issue of earlier CRLs, but the
   revocation date SHOULD NOT precede the date of issue of earlier CRLs.
   Whenever this information is available, CRL issuers are strongly
   encouraged to share it with CRL users.
-/
/-- The CRL issuer's SHOULDs of section 5. A CRL that departs from one still
conforms. -/
inductive CrlShould where
  /- RFC text (verbatim):
RFC 5280 5.1.2.5:
   This field indicates the date by which the next CRL will be issued.
   The next CRL could be issued before the indicated date, but it will
   not be issued any later than the indicated date.  CRL issuers SHOULD
   issue CRLs with a nextUpdate time equal to or later than all previous
   CRLs.  nextUpdate may be encoded as UTCTime or GeneralizedTime.
  -/
  | nextUpdateEarlier
  /- RFC text (verbatim):
RFC 5280 5.2.2:
   Conforming CRL issuers SHOULD mark the issuerAltName extension as
   non-critical.
  -/
  | issuerAltNameCritical
  /- RFC text (verbatim):
RFC 5280 5.3.1:
   The reasonCode is a non-critical CRL entry extension that identifies
   the reason for the certificate revocation.  CRL issuers are strongly
   encouraged to include meaningful reason codes in CRL entries;
   however, the reason code CRL entry extension SHOULD be absent instead
   of using the unspecified (0) reasonCode value.
  -/
  | reasonCodeUnspecified
  /- RFC text (verbatim):
RFC 5280 5.3:
   Support for the CRL entry extensions defined in this specification is
   optional for conforming CRL issuers and applications.  However, CRL
   issuers SHOULD include reason codes (Section 5.3.1) and invalidity
   dates (Section 5.3.2) whenever this information is available.
  -/
  | reasonCodeOmitted
  /- RFC text (verbatim):
RFC 5280 5.3:
   Support for the CRL entry extensions defined in this specification is
   optional for conforming CRL issuers and applications.  However, CRL
   issuers SHOULD include reason codes (Section 5.3.1) and invalidity
   dates (Section 5.3.2) whenever this information is available.
  -/
  | invalidityDateOmitted
  /- RFC text (verbatim):
RFC 5280 5.3.2:
   The invalidity date is a non-critical CRL entry extension that
   provides the date on which it is known or suspected that the private
   key was compromised or that the certificate otherwise became invalid.
   This date may be earlier than the revocation date in the CRL entry,
   which is the date at which the CA processed the revocation.  When a
   revocation is first posted by a CRL issuer in a CRL, the invalidity
   date may precede the date of issue of earlier CRLs, but the
   revocation date SHOULD NOT precede the date of issue of earlier CRLs.
   Whenever this information is available, CRL issuers are strongly
   encouraged to share it with CRL users.
  -/
  | revocationDateBeforeEarlierCrl
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   When present in a CRL, this extension MUST include at least one
   AccessDescription specifying id-ad-caIssuers as the accessMethod.
   The id-ad-caIssuers OID is used when the information available lists
   certificates that can be used to verify the signature on the CRL
   (i.e., certificates that have a subject name that matches the issuer
   name on the CRL and that have a subject public key that corresponds
   to the private key used to sign the CRL).  Access method types other
   than id-ad-caIssuers MUST NOT be included.  At least one instance of
   AccessDescription SHOULD specify an accessLocation that is an HTTP
   [RFC2616] or LDAP [RFC4516] URI.
  -/
  | accessNoHttpOrLdap
  /- RFC text (verbatim):
RFC 5280 5.2.7:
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
  -/
  | accessLdapNotUri
  /- RFC text (verbatim):
RFC 5280 5.2.7:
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
  -/
  | accessLdapNoHost
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 5.2.7:
   When present in a CRL, this extension MUST include at least one
   AccessDescription specifying id-ad-caIssuers as the accessMethod.
   The id-ad-caIssuers OID is used when the information available lists
   certificates that can be used to verify the signature on the CRL
   (i.e., certificates that have a subject name that matches the issuer
   name on the CRL and that have a subject public key that corresponds
   to the private key used to sign the CRL).  Access method types other
   than id-ad-caIssuers MUST NOT be included.  At least one instance of
   AccessDescription SHOULD specify an accessLocation that is an HTTP
   [RFC2616] or LDAP [RFC4516] URI.
-/
/-- An HTTP URI. -/
def HttpUri (s : Bytes) : Prop :=
  ∃ sch rest, s.codes = sch ++ 58 :: rest ∧ CiEq sch [104, 116, 116, 112]

/- RFC text (verbatim):
RFC 5280 5.1.2.5:
   This field indicates the date by which the next CRL will be issued.
   The next CRL could be issued before the indicated date, but it will
   not be issued any later than the indicated date.  CRL issuers SHOULD
   issue CRLs with a nextUpdate time equal to or later than all previous
   CRLs.  nextUpdate may be encoded as UTCTime or GeneralizedTime.

RFC 5280 5.2.2:
   Conforming CRL issuers SHOULD mark the issuerAltName extension as
   non-critical.

RFC 5280 5.2.7:
   When present in a CRL, this extension MUST include at least one
   AccessDescription specifying id-ad-caIssuers as the accessMethod.
   The id-ad-caIssuers OID is used when the information available lists
   certificates that can be used to verify the signature on the CRL
   (i.e., certificates that have a subject name that matches the issuer
   name on the CRL and that have a subject public key that corresponds
   to the private key used to sign the CRL).  Access method types other
   than id-ad-caIssuers MUST NOT be included.  At least one instance of
   AccessDescription SHOULD specify an accessLocation that is an HTTP
   [RFC2616] or LDAP [RFC4516] URI.

RFC 5280 5.2.7:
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

RFC 5280 5.3:
   Support for the CRL entry extensions defined in this specification is
   optional for conforming CRL issuers and applications.  However, CRL
   issuers SHOULD include reason codes (Section 5.3.1) and invalidity
   dates (Section 5.3.2) whenever this information is available.

RFC 5280 5.3.1:
   The reasonCode is a non-critical CRL entry extension that identifies
   the reason for the certificate revocation.  CRL issuers are strongly
   encouraged to include meaningful reason codes in CRL entries;
   however, the reason code CRL entry extension SHOULD be absent instead
   of using the unspecified (0) reasonCode value.

RFC 5280 5.3.2:
   The invalidity date is a non-critical CRL entry extension that
   provides the date on which it is known or suspected that the private
   key was compromised or that the certificate otherwise became invalid.
   This date may be earlier than the revocation date in the CRL entry,
   which is the date at which the CA processed the revocation.  When a
   revocation is first posted by a CRL issuer in a CRL, the invalidity
   date may precede the date of issue of earlier CRLs, but the
   revocation date SHOULD NOT precede the date of issue of earlier CRLs.
   Whenever this information is available, CRL issuers are strongly
   encouraged to share it with CRL users.
-/
def CrlIssuanceContext.Departs (ctx : CrlIssuanceContext) : CrlShould → Prop
  | .nextUpdateEarlier =>
    ∃ c n m, ctx.crls c ∧ c.issuer = ctx.current.issuer ∧
      Earlier c.thisUpdate ctx.current.thisUpdate ∧
      c.parsed.tbs.nextUpdate = some m ∧ ctx.current.parsed.tbs.nextUpdate = some n ∧
      Earlier n.dateTime m.dateTime
  | .issuerAltNameCritical => ctx.current.parsed.CriticalOid oidIssuerAltName
  | .reasonCodeUnspecified =>
    ∃ r ps, (r, ps) ∈ ctx.current.parsed.entryPairs ∧
      EntryExtValue.reasonCode .unspecified ∈ entryValues ps
  | .reasonCodeOmitted =>
    ∃ i e ps cert, ctx.current.parsed.entryPairs[i]? = some (e, ps) ∧
      ctx.entryFor ctx.current i = some cert ∧ ctx.reasonAvailable cert ∧ entryReason? ps = none
  | .invalidityDateOmitted =>
    ∃ i e ps cert d, ctx.current.parsed.entryPairs[i]? = some (e, ps) ∧
      ctx.entryFor ctx.current i = some cert ∧ ctx.invalidityDate cert = some d ∧
      entryInvalidityDate? ps = none
  | .revocationDateBeforeEarlierCrl =>
    ∃ i e ps cert c, ctx.current.parsed.entryPairs[i]? = some (e, ps) ∧
      ctx.entryFor ctx.current i = some cert ∧
      (¬ ∃ c' r, ctx.crls c' ∧ c'.issuer = ctx.current.issuer ∧
          Earlier c'.thisUpdate ctx.current.thisUpdate ∧ ctx.Lists c' cert r) ∧
      ctx.crls c ∧ c.issuer = ctx.current.issuer ∧ Earlier c.thisUpdate ctx.current.thisUpdate ∧
      Earlier e.revocationDate.dateTime c.thisUpdate
  | .accessNoHttpOrLdap =>
    ∃ ads, ctx.current.parsed.HasV (.authorityInfoAccess ads) ∧
      ¬ ∃ a ∈ ads, ∃ s, a.accessLocation = .uniformResourceIdentifier s ∧
        (HttpUri s ∨ UsesLdapScheme s.codes)
  | .accessLdapNotUri =>
    ∃ ads a, ctx.current.parsed.HasV (.authorityInfoAccess ads) ∧ a ∈ ads ∧
      ctx.accessVia a = .ldap ∧ ¬ a.accessLocation.isUri
  | .accessLdapNoHost =>
    ∃ ads a s sch rest, ctx.current.parsed.HasV (.authorityInfoAccess ads) ∧ a ∈ ads ∧
      a.accessLocation = .uniformResourceIdentifier s ∧ UsesLdapScheme s.codes ∧
      s.codes = sch ++ [58, 47, 47, 47] ++ rest ∧ CiEq sch [108, 100, 97, 112]

/-! ## Part 10. The issuer contract -/

/- RFC text (verbatim):
RFC 5280 5:
   Conforming CAs are not required to issue CRLs if other revocation or
   certificate status mechanisms are provided.  When CRLs are issued,
   the CRLs MUST be version 2 CRLs, include the date by which the next
   CRL will be issued in the nextUpdate field (Section 5.1.2.5), include
   the CRL number extension (Section 5.2.3), and include the authority
   key identifier extension (Section 5.2.1).  Conforming applications
   that support CRLs are REQUIRED to process both version 1 and version
   2 complete CRLs that provide revocation information for all
   certificates issued by one CA.  Conforming applications are not
   required to support processing of delta CRLs, indirect CRLs, or CRLs
   with a scope other than all certificates issued by one CA.

RFC 5280 5.1.2:
   has issued.  This profile requires conforming CRL issuers to include
   the nextUpdate field and the CRL number and authority key identifier
   CRL extensions in all CRLs issued.
-/
/-- A CRL a conforming CRL issuer may issue: every CRL and entry extension of
section 5 decodes to its type (`CrlRecognition.full`), and the CRL breaks no
MUST of section 5 checkable from the CRL (`CrlRule`, `CrlIssuerOnlyRule`)
and none that needs the issuer's facts (`CrlIssuanceRule`). -/
def CrlConforming (ctx : CrlIssuanceContext) : Prop :=
  ctx.current.parsed.Valid CrlRecognition.full ∧ (∀ r, ¬ ctx.current.parsed.Violates r) ∧
    (∀ r, ¬ ctx.current.parsed.ViolatesIssuerOnly r) ∧ (∀ r, ¬ ctx.Violates r)

/- RFC text (verbatim):
RFC 5280 5:
   Conforming CAs are not required to issue CRLs if other revocation or
   certificate status mechanisms are provided.  When CRLs are issued,
   the CRLs MUST be version 2 CRLs, include the date by which the next
   CRL will be issued in the nextUpdate field (Section 5.1.2.5), include
   the CRL number extension (Section 5.2.3), and include the authority
   key identifier extension (Section 5.2.1).  Conforming applications
   that support CRLs are REQUIRED to process both version 1 and version
   2 complete CRLs that provide revocation information for all
   certificates issued by one CA.  Conforming applications are not
   required to support processing of delta CRLs, indirect CRLs, or CRLs
   with a scope other than all certificates issued by one CA.

RFC 5280 5.1:
   The X.509 v2 CRL syntax is as follows.  For signature calculation,
   the data that is to be signed is ASN.1 DER encoded.  ASN.1 DER
   encoding is a tag, length, value encoding system for each element.
-/
/-- A CRL issuer's encoder, given the facts only the issuer knows: it
produces exactly the DER encoding of every conforming CRL and nothing for
any other. -/
def CrlEncoderSpec (encode : CrlIssuanceContext → Option Bytes) : Prop :=
  ∀ ctx, (encode ctx = some ctx.current.parsed.encode ↔ CrlConforming ctx) ∧
    ∀ b, encode ctx = some b → b = ctx.current.parsed.encode

/-! ## Part 11. Certificates a CRL's authority information access names (5.2.7) -/

/- RFC text (verbatim):
RFC 5280 5.2.7:
   When the accessLocation is a directoryName, the information is to be
   obtained by the application from whatever directory server is locally
   configured.  When one CA public key is used to validate signatures on
   certificates and CRLs, the desired CA certificate is stored in the
   crossCertificatePair and/or cACertificate attributes as specified in
   [RFC4523].  When different public keys are used to validate
   signatures on certificates and CRLs, the desired certificate is
   stored in the userCertificate attribute as specified in [RFC4523].
   Thus, implementations that support the directoryName form of
   accessLocation MUST be prepared to find the needed certificate in any
   of these three attributes.  The protocol that an application uses to
   access the directory (e.g., DAP or LDAP) is a local matter.
-/
/-- The directory attributes that may hold the certificate needed to verify
a CRL's signature. -/
inductive CertificateAttribute where
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   When the accessLocation is a directoryName, the information is to be
   obtained by the application from whatever directory server is locally
   configured.  When one CA public key is used to validate signatures on
   certificates and CRLs, the desired CA certificate is stored in the
   crossCertificatePair and/or cACertificate attributes as specified in
   [RFC4523].  When different public keys are used to validate
   signatures on certificates and CRLs, the desired certificate is
   stored in the userCertificate attribute as specified in [RFC4523].
   Thus, implementations that support the directoryName form of
   accessLocation MUST be prepared to find the needed certificate in any
   of these three attributes.  The protocol that an application uses to
   access the directory (e.g., DAP or LDAP) is a local matter.
  -/
  | crossCertificatePair
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   When the accessLocation is a directoryName, the information is to be
   obtained by the application from whatever directory server is locally
   configured.  When one CA public key is used to validate signatures on
   certificates and CRLs, the desired CA certificate is stored in the
   crossCertificatePair and/or cACertificate attributes as specified in
   [RFC4523].  When different public keys are used to validate
   signatures on certificates and CRLs, the desired certificate is
   stored in the userCertificate attribute as specified in [RFC4523].
   Thus, implementations that support the directoryName form of
   accessLocation MUST be prepared to find the needed certificate in any
   of these three attributes.  The protocol that an application uses to
   access the directory (e.g., DAP or LDAP) is a local matter.
  -/
  | cACertificate
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   When the accessLocation is a directoryName, the information is to be
   obtained by the application from whatever directory server is locally
   configured.  When one CA public key is used to validate signatures on
   certificates and CRLs, the desired CA certificate is stored in the
   crossCertificatePair and/or cACertificate attributes as specified in
   [RFC4523].  When different public keys are used to validate
   signatures on certificates and CRLs, the desired certificate is
   stored in the userCertificate attribute as specified in [RFC4523].
   Thus, implementations that support the directoryName form of
   accessLocation MUST be prepared to find the needed certificate in any
   of these three attributes.  The protocol that an application uses to
   access the directory (e.g., DAP or LDAP) is a local matter.
  -/
  | userCertificate
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 5.2.7:
   When the accessLocation is a directoryName, the information is to be
   obtained by the application from whatever directory server is locally
   configured.  When one CA public key is used to validate signatures on
   certificates and CRLs, the desired CA certificate is stored in the
   crossCertificatePair and/or cACertificate attributes as specified in
   [RFC4523].  When different public keys are used to validate
   signatures on certificates and CRLs, the desired certificate is
   stored in the userCertificate attribute as specified in [RFC4523].
   Thus, implementations that support the directoryName form of
   accessLocation MUST be prepared to find the needed certificate in any
   of these three attributes.  The protocol that an application uses to
   access the directory (e.g., DAP or LDAP) is a local matter.
-/
/-- An application that supports the directoryName form of accessLocation
looks in all three attributes: every certificate stored in any of them at
the entry is among those it finds. -/
def DirectoryLookupSpec (stored : DName → CertificateAttribute → Certificate → Prop)
    (find : DName → List Certificate) : Prop :=
  ∀ entry attr c, stored entry attr c → c ∈ find entry

end
end X509Spec.Crl

end

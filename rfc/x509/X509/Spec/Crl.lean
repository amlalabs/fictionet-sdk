import X509.Spec.ProtoSpec
import X509.Spec.ProtoSpec.Tail10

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

end
end X509Spec.Crl

end

import X509.Spec.Crl.Rules2

section

set_option autoImplicit false

namespace X509Spec.Crl

open Classical

noncomputable section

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

end
end X509Spec.Crl

end

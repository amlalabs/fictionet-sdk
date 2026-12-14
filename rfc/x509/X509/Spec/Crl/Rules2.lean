import X509.Spec.Crl.Rules1

section

set_option autoImplicit false

namespace X509Spec.Crl

open Classical

noncomputable section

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

end
end X509Spec.Crl

end

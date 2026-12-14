import X509.Spec.CrlValidation.Part1

section

set_option autoImplicit false

namespace X509Spec.Crl

open X509Spec.Path
open Classical

noncomputable section

/- RFC text (verbatim):
RFC 5280 5.1.1.2:
   This field MUST contain the same algorithm identifier as the
   signature field in the sequence tbsCertList (Section 5.1.2.2).

RFC 5280 5.1.1.3:
   The signatureValue field contains a digital signature computed upon
   the ASN.1 DER encoded tbsCertList.  The ASN.1 DER encoded tbsCertList
   is used as the input to the signature function.  This signature value
   is encoded as a BIT STRING and included in the CRL signatureValue
   field.  The details of this process are specified for each of the
   supported algorithms in [RFC3279], [RFC4055], and [RFC4491].
-/
/-- The CRL's signature verifies with `key` over the DER tbsCertList. -/
def CrlSignatureValid (sig : SignatureVerification) (key : SubjectPublicKeyInfo) (c : ParsedCrl) : Prop :=
  c.crl.signatureAlgorithm.der.encode = c.tbs.signature.der.encode ∧
    sig c.crl.signatureAlgorithm key c.tbs.der.encode c.crl.signatureValue

/- RFC text (verbatim):
RFC 5280 6.3.3:
      (f)  Obtain and validate the certification path for the issuer of
           the complete CRL.  The trust anchor for the certification
           path MUST be the same as the trust anchor used to validate
           the target certificate.  If a key usage extension is present
           in the CRL issuer's certificate, verify that the cRLSign bit
           is set.

      (g)  Validate the signature on the complete CRL using the public
           key validated in step (f).

      (h)  If use-deltas is set, then validate the signature on the
           delta CRL using the public key validated in step (f).
-/
/-- Steps (f), (g) and (h). -/
def SignaturesOk (env : CrlEnvironment) (c : ParsedCrl) (delta : Option ParsedCrl) : Prop :=
  ∃ key, env.issuerKey c.tbs.issuer key ∧ CrlSignatureValid env.signature key c ∧
    ∀ d, delta = some d → CrlSignatureValid env.signature key d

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
/-- A name of an entry's certificate issuer that is a name of the
certificate's issuer: its issuer field, or a name in its issuer alternative
name extension. -/
def IdentifiesIssuer (M : NameMatching) (cert : Parsed) (g : GeneralName) : Prop :=
  (∃ n, g = .directoryName n ∧ DnMatch M n cert.tbs.issuer) ∨
  ∃ gs h, cert.HasV (.issuerAltName gs) ∧ h ∈ gs ∧ h.der.encode = g.der.encode

/- RFC text (verbatim):
RFC 5280 6.3.3:
      (i)  If use-deltas is set, then search for the certificate on the
           delta CRL.  If an entry is found that matches the certificate
           issuer and serial number as described in Section 5.3.3, then
           set the cert_status variable to the indicated reason as
           follows:

         (1)  If the reason code CRL entry extension is present, set the
              cert_status variable to the value of the reason code CRL
              entry extension.

         (2)  If the reason code CRL entry extension is not present, set
              the cert_status variable to the value unspecified.
-/
/-- The reason of the first entry for the certificate (its serial number and
issuer, 5.3.3): the reason code when present, otherwise unspecified. -/
def ParsedCrl.lookup (M : NameMatching) (cert : Parsed) (c : ParsedCrl) : Option CRLReason :=
  c.entryRecords.findSome? fun (r, ps, gs) =>
    if r.userCertificate = cert.tbs.serialNumber ∧ ∃ g ∈ gs, IdentifiesIssuer M cert g then
      some ((entryReason? ps).getD .unspecified)
    else none

/- RFC text (verbatim):
RFC 5280 6.3.3:
   For each distribution point (DP) in the certificate's CRL
   distribution points extension, for each corresponding CRL in the
   local CRL cache, while ((reasons_mask is not all-reasons) and
   (cert_status is UNREVOKED)) perform the following:
-/
def Continues (s : CrlState) : Prop := ¬ ReasonSet.IsAll s.reasonsMask ∧ s.certStatus = .unrevoked

/- RFC text (verbatim):
RFC 5280 6.3.3:
      (a)  Update the local CRL cache by obtaining a complete CRL, a
           delta CRL, or both, as required:

         (1)  If the current time is after the value of the CRL next
              update field, then do one of the following:

            (i)   If use-deltas is set and either the certificate or the
                  CRL contains the freshest CRL extension, obtain a
                  delta CRL with a next update value that is after the
                  current time and can be used to update the locally
                  cached CRL as specified in Section 5.2.4.

            (ii)  Update the local CRL cache with a current complete
                  CRL, verify that the current time is before the next
                  update value in the new CRL, and continue processing
                  with the new CRL.  If use-deltas is set and either the
                  certificate or the CRL contains the freshest CRL
                  extension, then obtain the current delta CRL that can
                  be used to update the new locally cached complete CRL
                  as specified in Section 5.2.4.

         (2)  If the current time is before the value of the next update
              field, use-deltas is set, and either the certificate or
              the CRL contains the freshest CRL extension, then obtain
              the current delta CRL that can be used to update the
              locally cached complete CRL as specified in Section 5.2.4.

      (b)  Verify the issuer and scope of the complete CRL as follows:

         (1)  If the DP includes cRLIssuer, then verify that the issuer
              field in the complete CRL matches cRLIssuer in the DP and
              that the complete CRL contains an issuing distribution
              point extension with the indirectCRL boolean asserted.
              Otherwise, verify that the CRL issuer matches the
              certificate issuer.

         (2)  If the complete CRL includes an issuing distribution point
              (IDP) CRL extension, check the following:

            (i)   If the distribution point name is present in the IDP
                  CRL extension and the distribution field is present in
                  the DP, then verify that one of the names in the IDP
                  matches one of the names in the DP.  If the
                  distribution point name is present in the IDP CRL
                  extension and the distribution field is omitted from
                  the DP, then verify that one of the names in the IDP
                  matches one of the names in the cRLIssuer field of the
                  DP.

            (ii)  If the onlyContainsUserCerts boolean is asserted in
                  the IDP CRL extension, verify that the certificate
                  does not include the basic constraints extension with
                  the cA boolean asserted.

            (iii) If the onlyContainsCACerts boolean is asserted in the
                  IDP CRL extension, verify that the certificate
                  includes the basic constraints extension with the cA
                  boolean asserted.

            (iv)  Verify that the onlyContainsAttributeCerts boolean is
                  not asserted.

      (c)  If use-deltas is set, verify the issuer and scope of the
           delta CRL as follows:

         (1)  Verify that the delta CRL issuer matches the complete CRL
              issuer.

         (2)  If the complete CRL includes an issuing distribution point
              (IDP) CRL extension, verify that the delta CRL contains a
              matching IDP CRL extension.  If the complete CRL omits an
              IDP CRL extension, verify that the delta CRL also omits an
              IDP CRL extension.

         (3)  Verify that the delta CRL authority key identifier
              extension matches the complete CRL authority key
              identifier extension.

      (d)  Compute the interim_reasons_mask for this CRL as follows:

         (1)  If the issuing distribution point (IDP) CRL extension is
              present and includes onlySomeReasons and the DP includes
              reasons, then set interim_reasons_mask to the intersection
              of reasons in the DP and onlySomeReasons in the IDP CRL
              extension.

         (2)  If the IDP CRL extension includes onlySomeReasons but the
              DP omits reasons, then set interim_reasons_mask to the
              value of onlySomeReasons in the IDP CRL extension.

         (3)  If the IDP CRL extension is not present or omits
              onlySomeReasons but the DP includes reasons, then set
              interim_reasons_mask to the value of DP reasons.

         (4)  If the IDP CRL extension is not present or omits
              onlySomeReasons and the DP omits reasons, then set
              interim_reasons_mask to the special value all-reasons.

      (e)  Verify that interim_reasons_mask includes one or more reasons
           that are not included in the reasons_mask.

      (f)  Obtain and validate the certification path for the issuer of
           the complete CRL.  The trust anchor for the certification
           path MUST be the same as the trust anchor used to validate
           the target certificate.  If a key usage extension is present
           in the CRL issuer's certificate, verify that the cRLSign bit
           is set.

      (g)  Validate the signature on the complete CRL using the public
           key validated in step (f).

      (h)  If use-deltas is set, then validate the signature on the
           delta CRL using the public key validated in step (f).

      (i)  If use-deltas is set, then search for the certificate on the
           delta CRL.  If an entry is found that matches the certificate
           issuer and serial number as described in Section 5.3.3, then
           set the cert_status variable to the indicated reason as
           follows:

         (1)  If the reason code CRL entry extension is present, set the
              cert_status variable to the value of the reason code CRL
              entry extension.

         (2)  If the reason code CRL entry extension is not present, set
              the cert_status variable to the value unspecified.

      (j)  If (cert_status is UNREVOKED), then search for the
           certificate on the complete CRL.  If an entry is found that
           matches the certificate issuer and serial number as described
           in Section 5.3.3, then set the cert_status variable to the
           indicated reason as described in step (i).

      (k)  If (cert_status is removeFromCRL), then set cert_status to
           UNREVOKED.

      (l)  Set the reasons_mask state variable to the union of its
           previous value and the value of the interim_reasons_mask
           state variable.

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
/-- Steps (a) to (l) for distribution point `dp` and cached CRL `c`. Only a
usable complete CRL is processed; a failed verification leaves the state as
it was. -/
def processCrl (env : CrlEnvironment) (inp : CrlInputs) (dp : DistributionPoint) (s : CrlState)
    (c : ParsedCrl) : CrlState :=
  if ¬ (c.Usable env.recognition ∧ ¬ c.IsDelta) then s
  else match stepA env inp c with
  | none => s
  | some delta =>
    let cert := inp.certificate
    let interim := interimMask dp c
    if IssuerScopeOk env.matching cert dp c ∧ IdpScopeOk env.matching cert dp c ∧
        (∀ d, delta = some d → DeltaScopeOk env.matching c d) ∧
        (∃ i, interim i = true ∧ s.reasonsMask i = false) ∧ SignaturesOk env c delta then
      let afterDelta : CertStatus :=
        match delta.bind (ParsedCrl.lookup env.matching cert) with
        | some r => .reason r
        | none => s.certStatus
      let afterComplete : CertStatus :=
        if afterDelta = .unrevoked then
          match c.lookup env.matching cert with
          | some r => .reason r
          | none => afterDelta
        else afterDelta
      let final : CertStatus :=
        if afterComplete = .reason .removeFromCRL then .unrevoked else afterComplete
      ⟨ReasonSet.union s.reasonsMask interim, final⟩
    else s

/- RFC text (verbatim):
RFC 5280 6.3.3:
   For each distribution point (DP) in the certificate's CRL
   distribution points extension, for each corresponding CRL in the
   local CRL cache, while ((reasons_mask is not all-reasons) and
   (cert_status is UNREVOKED)) perform the following:
-/
/-- Each cached CRL in turn for one distribution point, while the loop
condition holds. -/
def processCache (env : CrlEnvironment) (inp : CrlInputs) (dp : DistributionPoint) :
    CrlState → List ParsedCrl → CrlState
  | s, [] => s
  | s, c :: cs => processCache env inp dp (if Continues s then processCrl env inp dp s c else s) cs

/- RFC text (verbatim):
RFC 5280 6.3.3:
   For each distribution point (DP) in the certificate's CRL
   distribution points extension, for each corresponding CRL in the
   local CRL cache, while ((reasons_mask is not all-reasons) and
   (cert_status is UNREVOKED)) perform the following:
-/
/-- Each distribution point in turn. -/
def processPoints (env : CrlEnvironment) (inp : CrlInputs) : CrlState → List DistributionPoint → CrlState
  | s, [] => s
  | s, dp :: dps => processPoints env inp (processCache env inp dp s env.cache) dps

/- RFC text (verbatim):
RFC 5280 6.3.1:
      (a)  certificate:  The algorithm requires the certificate serial
           number and issuer name to determine whether a certificate is
           on a particular CRL.  The basicConstraints extension is used
           to determine whether the supplied certificate is associated
           with a CA or an end entity.  If present, the algorithm uses
           the cRLDistributionPoints and freshestCRL extensions to
           determine revocation status.

RFC 5280 6.3.3:
   For each distribution point (DP) in the certificate's CRL
   distribution points extension, for each corresponding CRL in the
   local CRL cache, while ((reasons_mask is not all-reasons) and
   (cert_status is UNREVOKED)) perform the following:
-/
/-- The distribution points of the certificate's CRL distribution points
extension. -/
def certDistributionPoints (cert : Parsed) : List DistributionPoint :=
  (extensionValues cert).flatMap fun v => match v with
    | .cRLDistributionPoints ds => ds
    | _ => []

/- RFC text (verbatim):
RFC 5280 6.3.3:
   If the revocation status has not been determined, repeat the process
   above with any available CRLs not specified in a distribution point
   but issued by the certificate issuer.  For the processing of such a
   CRL, assume a DP with both the reasons and the cRLIssuer fields
   omitted and a distribution point name of the certificate issuer.
   That is, the sequence of names in fullName is generated from the
   certificate issuer field as well as the certificate issuerAltName
   extension.  After processing such CRLs, if the revocation status has
   still not been determined, then return the cert_status UNDETERMINED.
-/
/-- The names of the certificate issuer: the issuer field, then the issuer
alternative name extension. -/
def certIssuerNames (cert : Parsed) : List GeneralName :=
  .directoryName cert.tbs.issuer :: (extensionValues cert).flatMap fun v => match v with
    | .issuerAltName gs => gs
    | _ => []

/- RFC text (verbatim):
RFC 5280 6.3.3:
   If the revocation status has not been determined, repeat the process
   above with any available CRLs not specified in a distribution point
   but issued by the certificate issuer.  For the processing of such a
   CRL, assume a DP with both the reasons and the cRLIssuer fields
   omitted and a distribution point name of the certificate issuer.
   That is, the sequence of names in fullName is generated from the
   certificate issuer field as well as the certificate issuerAltName
   extension.  After processing such CRLs, if the revocation status has
   still not been determined, then return the cert_status UNDETERMINED.
-/
def assumedPoint (cert : Parsed) : DistributionPoint :=
  ⟨some (.fullName (certIssuerNames cert)), none, none⟩

/- RFC text (verbatim):
RFC 5280 6.3.3:
   If ((reasons_mask is all-reasons) OR (cert_status is not UNREVOKED)),
   then the revocation status has been determined, so return
   cert_status.
-/
def Determined (s : CrlState) : Prop := ReasonSet.IsAll s.reasonsMask ∨ s.certStatus ≠ .unrevoked

/- RFC text (verbatim):
RFC 5280 6.3.3:
   This algorithm begins by assuming that the certificate is not
   revoked.  The algorithm checks one or more CRLs until either the
   certificate status is determined to be revoked or sufficient CRLs
   have been checked to cover all reason codes.

   For each distribution point (DP) in the certificate's CRL
   distribution points extension, for each corresponding CRL in the
   local CRL cache, while ((reasons_mask is not all-reasons) and
   (cert_status is UNREVOKED)) perform the following:

RFC 5280 6.3.3:
   If ((reasons_mask is all-reasons) OR (cert_status is not UNREVOKED)),
   then the revocation status has been determined, so return
   cert_status.

   If the revocation status has not been determined, repeat the process
   above with any available CRLs not specified in a distribution point
   but issued by the certificate issuer.  For the processing of such a
   CRL, assume a DP with both the reasons and the cRLIssuer fields
   omitted and a distribution point name of the certificate issuer.
   That is, the sequence of names in fullName is generated from the
   certificate issuer field as well as the certificate issuerAltName
   extension.  After processing such CRLs, if the revocation status has
   still not been determined, then return the cert_status UNDETERMINED.
-/
/-- The output of the procedure: the revocation status of the certificate. -/
def crlStatus (env : CrlEnvironment) (inp : CrlInputs) : CertStatus :=
  let s := processPoints env inp initialCrlState (certDistributionPoints inp.certificate)
  if Determined s then s.certStatus
  else
    let s' := processCache env inp (assumedPoint inp.certificate) s env.cache
    if Determined s' then s'.certStatus else .undetermined

/- RFC text (verbatim):
RFC 5280 6.3:
   This section describes the steps necessary to determine if a
   certificate is revoked when CRLs are the revocation mechanism used by
   the certificate issuer.  Conforming implementations that support CRLs
   are not required to implement this algorithm, but they MUST be
   functionally equivalent to the external behavior resulting from this
   procedure when processing CRLs that are issued in conformance with
   this profile.  Any algorithm may be used by a particular
   implementation so long as it derives the correct result.
-/
/-- A CRL that is checkable as conforming: it decodes fully and breaks no
rule of section 5 that the CRL alone shows. -/
def CrlCheckable (c : ParsedCrl) : Prop :=
  c.Valid CrlRecognition.full ∧ (∀ r, ¬ c.Violates r) ∧ (∀ r, ¬ c.ViolatesIssuerOnly r)

/- RFC text (verbatim):
RFC 5280 6.3:
   This section describes the steps necessary to determine if a
   certificate is revoked when CRLs are the revocation mechanism used by
   the certificate issuer.  Conforming implementations that support CRLs
   are not required to implement this algorithm, but they MUST be
   functionally equivalent to the external behavior resulting from this
   procedure when processing CRLs that are issued in conformance with
   this profile.  Any algorithm may be used by a particular
   implementation so long as it derives the correct result.
-/
/-- An implementation that supports CRLs gives the procedure's result
whenever every cached CRL is checkable as conforming. -/
def CrlProcessingSpec (impl : CrlEnvironment → CrlInputs → CertStatus) : Prop :=
  ∀ env inp, (∀ c ∈ env.cache, CrlCheckable c) → impl env inp = crlStatus env inp

/-! ## Part 3. The revocation status of path validation (6.1.3(a)(3)) -/

/- RFC text (verbatim):
RFC 5280 6.1.3:
         (3)  At the current time, the certificate is not revoked.  This
              may be determined by obtaining the appropriate CRL
              (Section 6.3), by status information, or by out-of-band
              mechanisms.

RFC 5280 6.3:
   This algorithm defines a set of inputs, a set of state variables, and
   processing steps that are performed for each certificate in the path.
   The algorithm output is the revocation status of the certificate.
-/
/-- UNREVOKED is good, a revocation reason is revoked, UNDETERMINED is
unknown. -/
def CertStatus.toStatus : CertStatus → RevocationStatus
  | .unrevoked => .good
  | .reason _ => .revoked
  | .undetermined => .unknown

/- RFC text (verbatim):
RFC 5280 6.1.3:
         (3)  At the current time, the certificate is not revoked.  This
              may be determined by obtaining the appropriate CRL
              (Section 6.3), by status information, or by out-of-band
              mechanisms.

RFC 5280 6.3:
6.3.  CRL Validation

   This section describes the steps necessary to determine if a
   certificate is revoked when CRLs are the revocation mechanism used by
   the certificate issuer.  Conforming implementations that support CRLs
   are not required to implement this algorithm, but they MUST be
   functionally equivalent to the external behavior resulting from this
   procedure when processing CRLs that are issued in conformance with
   this profile.  Any algorithm may be used by a particular
   implementation so long as it derives the correct result.
-/
/-- A CRL source of revocation status: the application's CRL processing
choices, its local cache (decoded CRLs), use-deltas, and the path validation
inputs other than the trust anchor for the CRL issuer's certification path
(step (f) fixes only the anchor). -/
structure CrlRevocation where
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
  recognition : CrlRecognition
  /- RFC text (verbatim):
RFC 5280 6.3.3:
         (1)  If the DP includes cRLIssuer, then verify that the issuer
              field in the complete CRL matches cRLIssuer in the DP and
              that the complete CRL contains an issuing distribution
              point extension with the indirectCRL boolean asserted.
              Otherwise, verify that the CRL issuer matches the
              certificate issuer.
  -/
  matching : NameMatching
  /- RFC text (verbatim):
RFC 5280 6.3.3:
      (g)  Validate the signature on the complete CRL using the public
           key validated in step (f).

      (h)  If use-deltas is set, then validate the signature on the
           delta CRL using the public key validated in step (f).
  -/
  signature : SignatureVerification
  /- RFC text (verbatim):
RFC 5280 6.3:
   This algorithm assumes that all of the needed CRLs are available in a
   local cache.  Further, if the next update time of a CRL has passed,
   the algorithm assumes a mechanism to fetch a current CRL and place it
   in the local CRL cache.
  -/
  cache : List ParsedCrl
  /- RFC text (verbatim):
RFC 5280 6.3.1:
      (b)  use-deltas:  This boolean input determines whether delta CRLs
           are applied to CRLs.
  -/
  useDeltas : Bool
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
  deltaChoice : DeltaChoice
  /- RFC text (verbatim):
RFC 5280 6.3.3:
      (f)  Obtain and validate the certification path for the issuer of
           the complete CRL.  The trust anchor for the certification
           path MUST be the same as the trust anchor used to validate
           the target certificate.  If a key usage extension is present
           in the CRL issuer's certificate, verify that the cRLSign bit
           is set.
  -/
  issuerConfig : Config

/- RFC text (verbatim):
RFC 5280 6.3.3:
      (f)  Obtain and validate the certification path for the issuer of
           the complete CRL.  The trust anchor for the certification
           path MUST be the same as the trust anchor used to validate
           the target certificate.  If a key usage extension is present
           in the CRL issuer's certificate, verify that the cRLSign bit
           is set.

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
/-- Step (f) for the CRL issuer `crlIssuer` with key `key`, while checking a
certificate whose issuer is `workingIssuer` with key `workingKey` on a path
from `anchor`: the issuer is the trust anchor itself, or a certification
path from the same trust anchor validates to a certificate for the issuer
with that key, under the same status source, with cRLSign set when key
usage is present. An application without `separateCrlKeys` supports only
the CRL signed with the certificate-signing key (the MUST of 5.1.1.3). -/
def CrlIssuerKey (src : CrlRevocation) (status : StatusSource) (anchor : TrustAnchor)
    (time : DateTime) (workingIssuer : DName) (workingKey : SubjectPublicKeyInfo)
    (crlIssuer : DName) (key : SubjectPublicKeyInfo) : Prop :=
  (src.recognition.separateCrlKeys = false →
    DnMatch src.matching crlIssuer workingIssuer ∧ key.der.encode = workingKey.der.encode) ∧
  ((DnMatch src.matching crlIssuer anchor.name ∧ key.der.encode = anchor.publicKey.der.encode) ∨
   ∃ path result,
     Validates { src.issuerConfig with revocation := .requireGood status } anchor time path result ∧
     DnMatch src.matching path.target.tbs.subject crlIssuer ∧
     result.publicKey.der.encode = key.der.encode ∧
     (path.target.keyUsagePresent → path.target.keyUsageBit bitCrlSign))

/- RFC text (verbatim):
RFC 5280 6.3:
   This section describes the steps necessary to determine if a
   certificate is revoked when CRLs are the revocation mechanism used by
   the certificate issuer.  Conforming implementations that support CRLs
   are not required to implement this algorithm, but they MUST be
   functionally equivalent to the external behavior resulting from this
   procedure when processing CRLs that are issued in conformance with
   this profile.  Any algorithm may be used by a particular
   implementation so long as it derives the correct result.

   This algorithm assumes that all of the needed CRLs are available in a
   local cache.  Further, if the next update time of a CRL has passed,
   the algorithm assumes a mechanism to fetch a current CRL and place it
   in the local CRL cache.
-/
/-- The section 6.3 environment for one status query. -/
def CrlRevocation.environment (src : CrlRevocation) (status : StatusSource) (anchor : TrustAnchor)
    (time : DateTime) (issuer : DName) (key : SubjectPublicKeyInfo) : CrlEnvironment where
  recognition := src.recognition
  matching := src.matching
  signature := src.signature
  time := time
  cache := src.cache
  deltaChoice := src.deltaChoice
  issuerKey := CrlIssuerKey src status anchor time issuer key

/- RFC text (verbatim):
RFC 5280 6.1.3:
         (3)  At the current time, the certificate is not revoked.  This
              may be determined by obtaining the appropriate CRL
              (Section 6.3), by status information, or by out-of-band
              mechanisms.

RFC 5280 6.3:
6.3.  CRL Validation

   This section describes the steps necessary to determine if a
   certificate is revoked when CRLs are the revocation mechanism used by
   the certificate issuer.  Conforming implementations that support CRLs
   are not required to implement this algorithm, but they MUST be
   functionally equivalent to the external behavior resulting from this
   procedure when processing CRLs that are issued in conformance with
   this profile.  Any algorithm may be used by a particular
   implementation so long as it derives the correct result.
-/
/-- The status source is CRL processing: every status it reports is the
section 6.3 result for that certificate, time, trust anchor and working
issuer, over the cached CRLs as the parser decoded them. -/
def CrlStatusSource (src : CrlRevocation) (status : StatusSource) : Prop :=
  (∀ c ∈ src.cache, c.Valid src.recognition) ∧
  ∀ anchor time issuer key cert,
    status anchor time issuer key cert =
      (crlStatus (src.environment status anchor time issuer key) ⟨cert, src.useDeltas⟩).toStatus

/- RFC text (verbatim):
RFC 5280 6.1:
   This text describes an algorithm for X.509 path processing.  A
   conforming implementation MUST include an X.509 path processing
   procedure that is functionally equivalent to the external behavior of
   this algorithm.  However, support for some of the certificate
   extensions processed in this algorithm are OPTIONAL for compliant
   implementations.  Clients that do not support these extensions MAY
   omit the corresponding steps in the path validation algorithm.

RFC 5280 6.1.3:
         (3)  At the current time, the certificate is not revoked.  This
              may be determined by obtaining the appropriate CRL
              (Section 6.3), by status information, or by out-of-band
              mechanisms.
-/
/-- Path validation whose revocation status comes from CRLs. -/
def ValidatesWithCrls (cfg : Config) (src : CrlRevocation) (anchor : TrustAnchor) (time : DateTime)
    (path : Candidate) (result : Result) : Prop :=
  ∃ status, cfg.revocation = .requireGood status ∧ CrlStatusSource src status ∧
    Validates cfg anchor time path result

end
end X509Spec.Crl

end

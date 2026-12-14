import X509.Spec.Crl
import X509.Spec.Crl.Rules6
import X509.Spec.PathSpec

section

/-!
# CRL validation (RFC 5280 section 6.3) and the revocation status of path validation

Section 6.3 states the procedure that decides, from CRLs, whether a
certificate is revoked. `crlStatus` is that procedure on the decoded CRLs of
`X509CrlSpec`; `CrlProcessingSpec` is the obligation of an implementation
that supports CRLs ("MUST be functionally equivalent to the external
behavior resulting from this procedure when processing CRLs that are issued
in conformance with this profile").

Section 6.1.3(a)(3) of path validation (`X509PathSpec`) requires that "At
the current time, the certificate is not revoked. This may be determined by
obtaining the appropriate CRL (Section 6.3), by status information, or by
out-of-band mechanisms." Path validation consumes a `StatusSource`. When CRLs
are the source, `CrlStatusSource` binds it to section 6.3: the status of
every certificate is the result of `crlStatus` (UNREVOKED is `good`, a
revocation reason is `revoked`, UNDETERMINED is `unknown`), with the CRL
issuer's certification path of step (f) validated by `X509PathSpec` from the
same trust anchor, under the same status source. `ValidatesWithCrls` is path
validation with that binding. The other two sources of 6.1.3(a)(3) stay
inputs: status information is an OCSP response (RFC 6960), accepted under
RFC 6960 section 3.2 and reporting good, revoked or unknown (RFC 6960
section 2.2), which maps onto `RevocationStatus` by name; OCSP is not stated
in rfc/x509. Out-of-band status is whatever the relying party is given.

## MUST and SHOULD table

| RFC section | Rule | Definition |
| --- | --- | --- |
| 5280 6.3 | An implementation that supports CRLs is functionally equivalent to this procedure on CRLs issued in conformance with the profile. | `CrlProcessingSpec`, `crlStatus`, `CrlCheckable` |
| 5280 6.3, 6.3.1 | The inputs: the certificate (serial number, issuer, basic constraints, CRL distribution points, freshest CRL) and use-deltas; the needed CRLs are in a local cache. | `CrlInputs`, `CrlEnvironment` |
| 5280 6.3.2 | reasons_mask starts empty, cert_status starts UNREVOKED; interim_reasons_mask holds one CRL's reasons; all-reasons is reasons 1 to 8. | `ReasonSet`, `allReasons`, `CertStatus`, `CrlState`, `initialCrlState` |
| 5280 6.3.3 | For each distribution point and each cached CRL, while reasons_mask is not all-reasons and cert_status is UNREVOKED, perform (a) to (l). | `Continues`, `processCache`, `processPoints`, `certDistributionPoints` |
| 5280 6.3.3 (a), 5.2.4 | Use a complete CRL whose next update has not passed, or combine it with a current delta CRL when use-deltas is set and either holds a freshest CRL extension. | `stepA`, `NeedsDelta`, `deltaFor`, `ParsedCrl.NextUpdatePassed`, `ParsedCrl.CurrentDelta`, `Combinable` |
| 5280 5.2.4 | An application that supports delta CRLs combines a complete CRL with the most current delta CRL; with several, the latest thisUpdate (SHOULD). | `DeltaChoice`, `DeltaChoice.Latest` |
| 5280 6.3.3 (b) | The complete CRL's issuer and scope match the distribution point and the certificate. | `IssuerScopeOk`, `IdpScopeOk`, `NameMatch` |
| 5280 6.3.3 (c) | The delta CRL has the complete CRL's issuer, issuing distribution point and authority key identifier. | `DeltaScopeOk` |
| 5280 6.3.3 (d), (e) | interim_reasons_mask from onlySomeReasons and the DP reasons; it adds a reason. | `interimMask`, `processCrl` |
| 5280 6.3.3 (f), 5.1.1.3 | The CRL issuer's path is validated from the same trust anchor, with cRLSign when key usage is present; the certificate-signing key is always supported, a separate key when `separateCrlKeys` (SHOULD). | `CrlEnvironment.issuerKey`, `CrlIssuerKey` |
| 5280 6.3.3 (g), (h) | The complete and delta CRL signatures verify with that key. | `SignaturesOk`, `CrlSignatureValid` |
| 5280 6.3.3 (i), (j), 5.3.3 | An entry with the certificate's serial number and issuer sets cert_status to its reason code, or unspecified. | `ParsedCrl.lookup`, `IdentifiesIssuer`, `ParsedCrl.entryIssuers` |
| 5280 6.3.3 (k), (l) | removeFromCRL becomes UNREVOKED; reasons_mask gains interim_reasons_mask. | `processCrl` |
| 5280 6.3.3 | Return cert_status once determined; otherwise use CRLs of the certificate issuer with an assumed DP; otherwise UNDETERMINED. | `Determined`, `assumedPoint`, `certIssuerNames`, `crlStatus` |
| 5280 5.2, 5.3 | A CRL with a critical extension or entry extension the application cannot process is not used. | `ParsedCrl.Usable` in `processCrl` and `deltaCandidates` |
| 5280 6.1.3(a)(3), 6.3 | The status consumed by path validation is the section 6.3 result when CRLs are the source. | `CrlStatusSource`, `ValidatesWithCrls`, `revocationOk_iff_unrevoked`, `revocationFailure_revoked_iff` |

Where section 6.3 leaves a point open, the choice is stated here:

* A step that "verifies" something and fails ends the processing of that
  CRL; the state is left as it was and the next CRL is processed. The RFC
  says what to verify but not what follows a failed check.
* "each corresponding CRL in the local CRL cache": the cache records no
  retrieval, so every cached complete CRL is tried for every distribution
  point, and step (b) decides whether it is the DP's CRL. The final round
  ("any available CRLs not specified in a distribution point but issued by
  the certificate issuer") likewise tries every cached CRL with the assumed
  DP; step (b)(1) keeps those issued by the certificate issuer, and step (e)
  skips any whose reasons were already covered.
* Step (a) "obtain[s]" CRLs. The algorithm "assumes that all of the needed
  CRLs are available in a local cache", so obtaining is choosing from the
  cache: a complete CRL whose next update has passed is used only with a
  current delta CRL (a)(1)(i); otherwise (a)(1)(ii) is another cached
  complete CRL. A CRL without nextUpdate never has its next update passed
  ("The behavior of clients processing CRLs that omit nextUpdate is not
  specified by this profile", 5.1.2.5; a parser may reject such a CRL,
  `CrlRule.nextUpdateMissing`).
* Section 6.3 binds only on conforming CRLs. `CrlStatusSource` applies the
  procedure to every CRL the parser accepted and that is usable; a parser
  may reject a CRL that breaks a checkable rule (`CrlParserSpec`).
* Step (f) validates a path, and that path's own revocation checks use the
  same status source. `CrlStatusSource` is therefore a condition on the
  status source (it must agree with section 6.3 everywhere), not a
  definition by recursion; section 6.3 itself does not order these checks.
-/

set_option autoImplicit false

namespace X509Spec.Crl

open X509Spec.Path
open Classical

noncomputable section

/-! ## Part 1. State (6.3.1, 6.3.2) -/

/- RFC text (verbatim):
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

RFC 5280 6.3.2:
      (c)  interim_reasons_mask:  This contains the set of revocation
           reasons supported by the CRL or delta CRL currently being
           processed.
-/
/-- A set of revocation reasons, by ReasonFlags bit. -/
abbrev ReasonSet := Nat → Bool

/- RFC text (verbatim):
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
/-- The legal members: keyCompromise (1) through aACompromise (8), the
reasons minus unspecified. -/
def legalReason (i : Nat) : Bool := decide (1 ≤ i ∧ i ≤ 8)

/- RFC text (verbatim):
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
def allReasons : ReasonSet := legalReason

/- RFC text (verbatim):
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
def noReasons : ReasonSet := fun _ => false

/- RFC text (verbatim):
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
/-- The set is all-reasons. -/
def ReasonSet.IsAll (m : ReasonSet) : Prop := ∀ i, legalReason i = true → m i = true

/- RFC text (verbatim):
RFC 5280 6.3.3:
      (l)  Set the reasons_mask state variable to the union of its
           previous value and the value of the interim_reasons_mask
           state variable.
-/
def ReasonSet.union (a b : ReasonSet) : ReasonSet := fun i => a i || b i

/- RFC text (verbatim):
RFC 5280 6.3.3:
         (1)  If the issuing distribution point (IDP) CRL extension is
              present and includes onlySomeReasons and the DP includes
              reasons, then set interim_reasons_mask to the intersection
              of reasons in the DP and onlySomeReasons in the IDP CRL
              extension.
-/
def ReasonSet.inter (a b : ReasonSet) : ReasonSet := fun i => a i && b i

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
-/
/-- The legal reasons a ReasonFlags value asserts. -/
def reasonFlags (r : List Bool) : ReasonSet := fun i => legalReason i && r.getD i false

/- RFC text (verbatim):
RFC 5280 6.3.2:
      (b)  cert_status:  This variable contains the status of the
           certificate.  This variable may be assigned one of the
           following values: unspecified, keyCompromise, cACompromise,
           affiliationChanged, superseded, cessationOfOperation,
           certificateHold, removeFromCRL, privilegeWithdrawn,
           aACompromise, the special value UNREVOKED, or the special
           value UNDETERMINED.  This variable is initialized to the
           special value UNREVOKED.
-/
inductive CertStatus where
  /- RFC text (verbatim):
RFC 5280 6.3.2:
      (b)  cert_status:  This variable contains the status of the
           certificate.  This variable may be assigned one of the
           following values: unspecified, keyCompromise, cACompromise,
           affiliationChanged, superseded, cessationOfOperation,
           certificateHold, removeFromCRL, privilegeWithdrawn,
           aACompromise, the special value UNREVOKED, or the special
           value UNDETERMINED.  This variable is initialized to the
           special value UNREVOKED.
  -/
  | reason (r : CRLReason)
  /- RFC text (verbatim):
RFC 5280 6.3.2:
      (b)  cert_status:  This variable contains the status of the
           certificate.  This variable may be assigned one of the
           following values: unspecified, keyCompromise, cACompromise,
           affiliationChanged, superseded, cessationOfOperation,
           certificateHold, removeFromCRL, privilegeWithdrawn,
           aACompromise, the special value UNREVOKED, or the special
           value UNDETERMINED.  This variable is initialized to the
           special value UNREVOKED.
  -/
  | unrevoked
  /- RFC text (verbatim):
RFC 5280 6.3.2:
      (b)  cert_status:  This variable contains the status of the
           certificate.  This variable may be assigned one of the
           following values: unspecified, keyCompromise, cACompromise,
           affiliationChanged, superseded, cessationOfOperation,
           certificateHold, removeFromCRL, privilegeWithdrawn,
           aACompromise, the special value UNREVOKED, or the special
           value UNDETERMINED.  This variable is initialized to the
           special value UNREVOKED.
  -/
  | undetermined
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 6.3.2:
   To support CRL processing, the algorithm requires the following state
   variables:

      (a)  reasons_mask:  This variable contains the set of revocation
           reasons supported by the CRLs and delta CRLs processed so
           far.  The legal members of the set are the possible
           revocation reason values minus unspecified: keyCompromise,
           cACompromise, affiliationChanged, superseded,
           cessationOfOperation, certificateHold, privilegeWithdrawn,
           and aACompromise.  The special value all-reasons is used to
           denote the set of all legal members.  This variable is
           initialized to the empty set.

      (b)  cert_status:  This variable contains the status of the
           certificate.  This variable may be assigned one of the
           following values: unspecified, keyCompromise, cACompromise,
           affiliationChanged, superseded, cessationOfOperation,
           certificateHold, removeFromCRL, privilegeWithdrawn,
           aACompromise, the special value UNREVOKED, or the special
           value UNDETERMINED.  This variable is initialized to the
           special value UNREVOKED.

      (c)  interim_reasons_mask:  This contains the set of revocation
           reasons supported by the CRL or delta CRL currently being
           processed.
-/
structure CrlState where
  /- RFC text (verbatim):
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
  reasonsMask : ReasonSet
  /- RFC text (verbatim):
RFC 5280 6.3.2:
      (b)  cert_status:  This variable contains the status of the
           certificate.  This variable may be assigned one of the
           following values: unspecified, keyCompromise, cACompromise,
           affiliationChanged, superseded, cessationOfOperation,
           certificateHold, removeFromCRL, privilegeWithdrawn,
           aACompromise, the special value UNREVOKED, or the special
           value UNDETERMINED.  This variable is initialized to the
           special value UNREVOKED.
  -/
  certStatus : CertStatus

/- RFC text (verbatim):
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

      (b)  cert_status:  This variable contains the status of the
           certificate.  This variable may be assigned one of the
           following values: unspecified, keyCompromise, cACompromise,
           affiliationChanged, superseded, cessationOfOperation,
           certificateHold, removeFromCRL, privilegeWithdrawn,
           aACompromise, the special value UNREVOKED, or the special
           value UNDETERMINED.  This variable is initialized to the
           special value UNREVOKED.
-/
def initialCrlState : CrlState := ⟨noReasons, .unrevoked⟩

/- RFC text (verbatim):
RFC 5280 6.3.1:
   To support revocation processing, the algorithm requires two inputs:

      (a)  certificate:  The algorithm requires the certificate serial
           number and issuer name to determine whether a certificate is
           on a particular CRL.  The basicConstraints extension is used
           to determine whether the supplied certificate is associated
           with a CA or an end entity.  If present, the algorithm uses
           the cRLDistributionPoints and freshestCRL extensions to
           determine revocation status.

      (b)  use-deltas:  This boolean input determines whether delta CRLs
           are applied to CRLs.
-/
structure CrlInputs where
  /- RFC text (verbatim):
RFC 5280 6.3.1:
      (a)  certificate:  The algorithm requires the certificate serial
           number and issuer name to determine whether a certificate is
           on a particular CRL.  The basicConstraints extension is used
           to determine whether the supplied certificate is associated
           with a CA or an end entity.  If present, the algorithm uses
           the cRLDistributionPoints and freshestCRL extensions to
           determine revocation status.
  -/
  certificate : Parsed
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
/-- How the application picks the delta CRL among the current ones that can
update a complete CRL. It always picks one when there is one ("An
application that supports delta CRLs MUST be able to construct a current
complete CRL by combining a previously issued complete CRL and the most
current delta CRL"). -/
structure DeltaChoice where
  /- No RFC rule: the choice itself -/
  pick : List ParsedCrl → Option ParsedCrl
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
  available : ∀ ds, ds ≠ [] → pick ds ≠ none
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
  member : ∀ ds d, pick ds = some d → d ∈ ds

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
/-- The SHOULD: the delta CRL picked has the latest thisUpdate. -/
def DeltaChoice.Latest (C : DeltaChoice) : Prop :=
  ∀ ds d, C.pick ds = some d → ∀ e ∈ ds, DateTime.Le e.tbs.thisUpdate.dateTime d.tbs.thisUpdate.dateTime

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

RFC 5280 6.3:
   This algorithm defines a set of inputs, a set of state variables, and
   processing steps that are performed for each certificate in the path.
   The algorithm output is the revocation status of the certificate.
-/
/-- What the algorithm assumes besides its two inputs: the application's
recognition and name matching, the signature primitive, the current time,
the local CRL cache (decoded CRLs), its delta choice, and step (f)'s result:
`issuerKey n k` holds when a certification path for CRL issuer `n` with
public key `k` has been obtained and validated. -/
structure CrlEnvironment where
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
RFC 5280 6.3.3:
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
  -/
  time : DateTime
  /- RFC text (verbatim):
RFC 5280 6.3:
   This algorithm assumes that all of the needed CRLs are available in a
   local cache.  Further, if the next update time of a CRL has passed,
   the algorithm assumes a mechanism to fetch a current CRL and place it
   in the local CRL cache.
  -/
  cache : List ParsedCrl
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
  issuerKey : DName → SubjectPublicKeyInfo → Prop

/-! ## Part 2. The steps of 6.3.3 -/

/- RFC text (verbatim):
RFC 5280 6.3.3:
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
-/
/-- The current time is after the CRL's next update. -/
def ParsedCrl.NextUpdatePassed (c : ParsedCrl) (t : DateTime) : Prop :=
  ∃ n, c.tbs.nextUpdate = some n ∧ ¬ DateTime.Le t n.dateTime

/- RFC text (verbatim):
RFC 5280 6.3.1:
      (a)  certificate:  The algorithm requires the certificate serial
           number and issuer name to determine whether a certificate is
           on a particular CRL.  The basicConstraints extension is used
           to determine whether the supplied certificate is associated
           with a CA or an end entity.  If present, the algorithm uses
           the cRLDistributionPoints and freshestCRL extensions to
           determine revocation status.
-/
def certHasFreshest (cert : Parsed) : Prop := ∃ ds, cert.HasV (.freshestCRL ds)

/- RFC text (verbatim):
RFC 5280 6.3.3:
            (i)   If use-deltas is set and either the certificate or the
                  CRL contains the freshest CRL extension, obtain a
                  delta CRL with a next update value that is after the
                  current time and can be used to update the locally
                  cached CRL as specified in Section 5.2.4.

RFC 5280 6.3.3:
         (2)  If the current time is before the value of the next update
              field, use-deltas is set, and either the certificate or
              the CRL contains the freshest CRL extension, then obtain
              the current delta CRL that can be used to update the
              locally cached complete CRL as specified in Section 5.2.4.
-/
/-- A delta CRL is needed with complete CRL `c`. -/
def NeedsDelta (inp : CrlInputs) (c : ParsedCrl) : Prop :=
  inp.useDeltas = true ∧ (certHasFreshest inp.certificate ∨ c.HasFreshest)

/- RFC text (verbatim):
RFC 5280 6.3.3:
            (i)   If use-deltas is set and either the certificate or the
                  CRL contains the freshest CRL extension, obtain a
                  delta CRL with a next update value that is after the
                  current time and can be used to update the locally
                  cached CRL as specified in Section 5.2.4.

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
/-- The cached delta CRLs that are current, usable, and can update `c`
(5.2.4). -/
def deltaCandidates (env : CrlEnvironment) (c : ParsedCrl) : List ParsedCrl :=
  env.cache.filter fun d =>
    decide (d.IsDelta ∧ d.Usable env.recognition ∧ d.CurrentDelta env.time ∧ Combinable env.matching c d)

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
def deltaFor (env : CrlEnvironment) (c : ParsedCrl) : Option ParsedCrl :=
  env.deltaChoice.pick (deltaCandidates env c)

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
-/
/-- Step (a) for complete CRL `c`: `some (some d)` uses delta CRL `d`,
`some none` uses `c` alone, `none` means `c` cannot be used now. -/
def stepA (env : CrlEnvironment) (inp : CrlInputs) (c : ParsedCrl) : Option (Option ParsedCrl) :=
  if NeedsDelta inp c then (deltaFor env c).map some
  else if c.NextUpdatePassed env.time then none
  else some none

/- RFC text (verbatim):
RFC 5280 6.3.3:
            (i)   If the distribution point name is present in the IDP
                  CRL extension and the distribution field is present in
                  the DP, then verify that one of the names in the IDP
                  matches one of the names in the DP.  If the
                  distribution point name is present in the IDP CRL
                  extension and the distribution field is omitted from
                  the DP, then verify that one of the names in the IDP
                  matches one of the names in the cRLIssuer field of the
                  DP.
-/
/-- Two names match: distinguished names under the matching rules of 7.1,
other names when their encodings are identical. -/
def NameMatch (M : NameMatching) (g h : GeneralName) : Prop :=
  (∃ n m, g = .directoryName n ∧ h = .directoryName m ∧ DnMatch M n m) ∨ g.der.encode = h.der.encode

/- RFC text (verbatim):
RFC 5280 6.3.3:
      (b)  Verify the issuer and scope of the complete CRL as follows:

         (1)  If the DP includes cRLIssuer, then verify that the issuer
              field in the complete CRL matches cRLIssuer in the DP and
              that the complete CRL contains an issuing distribution
              point extension with the indirectCRL boolean asserted.
              Otherwise, verify that the CRL issuer matches the
              certificate issuer.
-/
def IssuerScopeOk (M : NameMatching) (cert : Parsed) (dp : DistributionPoint) (c : ParsedCrl) : Prop :=
  match dp.cRLIssuer with
  | some gs =>
    (∃ n, GeneralName.directoryName n ∈ gs ∧ DnMatch M c.tbs.issuer n) ∧
      ∃ i, c.idp? = some i ∧ i.indirectCRL = true
  | none => DnMatch M c.tbs.issuer cert.tbs.issuer

/- RFC text (verbatim):
RFC 5280 6.3.3:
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
-/
def IdpScopeOk (M : NameMatching) (cert : Parsed) (dp : DistributionPoint) (c : ParsedCrl) : Prop :=
  ∀ i, c.idp? = some i →
    (∀ n, i.distributionPoint = some n →
      (dp.distributionPoint.isSome = true →
        ∃ names, cert.DistributionPointNames dp names ∧
          ∃ g ∈ c.pointNames n, ∃ h ∈ names, NameMatch M g h) ∧
      (dp.distributionPoint = none →
        ∃ gs, dp.cRLIssuer = some gs ∧ ∃ g ∈ c.pointNames n, ∃ h ∈ gs, NameMatch M g h)) ∧
    (i.onlyContainsUserCerts = true → ¬ cert.isCA) ∧
    (i.onlyContainsCACerts = true → cert.isCA) ∧
    i.onlyContainsAttributeCerts = false

/- RFC text (verbatim):
RFC 5280 6.3.3:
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
-/
def DeltaScopeOk (M : NameMatching) (c d : ParsedCrl) : Prop :=
  DnMatch M d.tbs.issuer c.tbs.issuer ∧
  (∀ i, c.idp? = some i → d.idp? = some i) ∧ (c.idp? = none → d.idp? = none) ∧
  c.extensionOctets? oidAuthorityKeyIdentifier = d.extensionOctets? oidAuthorityKeyIdentifier

/- RFC text (verbatim):
RFC 5280 6.3.3:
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
-/
def interimMask (dp : DistributionPoint) (c : ParsedCrl) : ReasonSet :=
  match c.idp?.bind IssuingDistributionPoint.onlySomeReasons, dp.reasons with
  | some o, some r => ReasonSet.inter (reasonFlags r) (reasonFlags o)
  | some o, none => reasonFlags o
  | none, some r => reasonFlags r
  | none, none => allReasons

end
end X509Spec.Crl

end

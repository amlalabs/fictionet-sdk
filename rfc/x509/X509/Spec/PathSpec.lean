import X509.Spec.Algorithms
import X509.Spec.Policy

section

/-!
# Certification path validation

RFC 5280 section 6.1 with RFC 9618 policy processing. The input is a
prospective path in issuer-to-target order, with the trust anchor supplied
separately. Discovery and fetching are outside section 6.1. The validator
takes decoded X.509 values and uses the section 4 decoding and name semantics.

| RFC section | Mandatory rule on a successful path | Definition |
| --- | --- | --- |
| 6.1, 6.1.1 | Configured anchor, nonempty path, designated target, no repeated certificate or anchor certificate | `TrustAnchor`, `Candidate`, `InputsOk`, `initialState` |
| 6.1.2 | Start with the anchor's name and key, user subtrees, initialized counters and root policy | `initialState` |
| 6.1.3(a) | Verify the issuer name and signature, inclusive validity, and current revocation status | `issuedBy`, `signatureValid`, `validAt`, `revocationOk` |
| 6.1.3(a)(1), 4.1.1.2, 4.1.1.3, 4.1.2.7 | The signature algorithm's identifier, parameters and working key follow RFC 3279, 4055, 5480, 5758 and 8410, and the signature verifies under the algorithm's reference (RFC 8017, FIPS 186-4, RFC 8032) | `signatureValid`, `Config.verifier`, `Algorithms.SignatureVerifies` |
| 6.1.3(b,c), 6.1.4(g) | Conjoin permitted subtrees and accumulate exclusions, skipping the name check only on self-issued non-target certificates | `namesAllowed`, `nextState` |
| 6.1.3(d–f) | Process asserted policies and anyPolicy, then require a live policy when explicit policy is required | `processPolicies`, `certificatePolicies`, `BasicOk` |
| 6.1.4(a,b,h–j) | Check mappings and update policy counters, counting non-self-issued intermediates | `mappingsOk`, `applyMappings`, `PolicyCounters.afterIntermediate` |
| 6.1.4(c–f) | Advance the working name, algorithm, key, and inherited parameters | `nextState`, `inheritParameters` |
| 6.1.4(k–n) | Require intermediate CA authorization, respect path length and keyCertSign | `caAuthorized`, `pathLengthOk`, `remainingPath`, `IntermediateOk` |
| 6.1.4(o), 6.1.5(f) | Refuse unsupported or unprocessable critical extensions | `certificateOk` |
| 6.1.5–6.1.6 | Wrap up explicit-policy counting and return the user policy set and target working key | `targetExplicit`, `targetResult`, `TargetOk`, `Result` |
| 6.1.3(a)(3), 6.3 | Require good status; with CRLs as the source, the status is the section 6.3 result from the same trust anchor (OCSP and out-of-band status are inputs) | `RevocationProfile`, `StatusSource`, `revocationOk`, `X509CrlValidation.CrlStatusSource`, `X509CrlValidation.ValidatesWithCrls` |
-/

namespace X509Spec.Path

open Classical
noncomputable section

/- RFC text (verbatim):
RFC 5280 6.1.1:
      (d)  trust anchor information, describing a CA that serves as a
           trust anchor for the certification path.  The trust anchor
           information includes:

         (1)  the trusted issuer name,

         (2)  the trusted public key algorithm,

         (3)  the trusted public key, and

         (4)  optionally, the trusted public key parameters associated
              with the public key.

      The trust anchor information may be provided to the path
      processing procedure in the form of a self-signed certificate.
      When the trust anchor information is provided in the form of a
      certificate, the name in the subject field is used as the trusted
      issuer name and the contents of the subjectPublicKeyInfo field is
      used as the source of the trusted public key algorithm and the
      trusted public key.  The trust anchor information is trusted
      because it was delivered to the path processing procedure by some
      trustworthy out-of-band procedure.  If the trusted public key
      algorithm requires parameters, then the parameters are provided
      along with the trusted public key.

RFC 5280 6.1:
   To meet this goal, the path validation process verifies, among other
   things, that a prospective certification path (a sequence of n
   certificates) satisfies the following conditions:

      (a)  for all x in {1, ..., n-1}, the subject of certificate x is
           the issuer of certificate x+1;

      (b)  certificate 1 is issued by the trust anchor;

      (c)  certificate n is the certificate to be validated (i.e., the
           target certificate); and

      (d)  for all x in {1, ..., n}, the certificate was valid at the
           time in question.

   A certificate MUST NOT appear more than once in a prospective
   certification path.

   When the trust anchor is provided in the form of a self-signed
   certificate, this self-signed certificate is not included as part of
   the prospective certification path.  Information about trust anchors
   is provided as inputs to the certification path validation algorithm
   (Section 6.1.1).
-/
inductive TrustAnchor where
  | key («name» : DName) (key : SubjectPublicKeyInfo)
  | certificate (certificate : Certificate)
  deriving Repr

/- RFC text (verbatim):
RFC 5280 6.1.1:
      (d)  trust anchor information, describing a CA that serves as a
           trust anchor for the certification path.  The trust anchor
           information includes:

         (1)  the trusted issuer name,

RFC 5280 6.1.1:
      The trust anchor information may be provided to the path
      processing procedure in the form of a self-signed certificate.
      When the trust anchor information is provided in the form of a
      certificate, the name in the subject field is used as the trusted
      issuer name and the contents of the subjectPublicKeyInfo field is
      used as the source of the trusted public key algorithm and the
      trusted public key.  The trust anchor information is trusted
      because it was delivered to the path processing procedure by some
      trustworthy out-of-band procedure.  If the trusted public key
      algorithm requires parameters, then the parameters are provided
      along with the trusted public key.
-/
def TrustAnchor.name : TrustAnchor → DName
  | .key issuer _ => issuer
  | .certificate cert => cert.tbsCertificate.subject

/- RFC text (verbatim):
RFC 5280 6.1.1:
      (d)  trust anchor information, describing a CA that serves as a
           trust anchor for the certification path.  The trust anchor
           information includes:

         (1)  the trusted issuer name,

         (2)  the trusted public key algorithm,

         (3)  the trusted public key, and

         (4)  optionally, the trusted public key parameters associated
              with the public key.

RFC 5280 6.1.1:
      The trust anchor information may be provided to the path
      processing procedure in the form of a self-signed certificate.
      When the trust anchor information is provided in the form of a
      certificate, the name in the subject field is used as the trusted
      issuer name and the contents of the subjectPublicKeyInfo field is
      used as the source of the trusted public key algorithm and the
      trusted public key.  The trust anchor information is trusted
      because it was delivered to the path processing procedure by some
      trustworthy out-of-band procedure.  If the trusted public key
      algorithm requires parameters, then the parameters are provided
      along with the trusted public key.
-/
def TrustAnchor.publicKey : TrustAnchor → SubjectPublicKeyInfo
  | .key _ publicKey => publicKey
  | .certificate cert => cert.tbsCertificate.subjectPublicKeyInfo

/- RFC text (verbatim):
RFC 5280 6.1:
   A certificate MUST NOT appear more than once in a prospective
   certification path.

   When the trust anchor is provided in the form of a self-signed
   certificate, this self-signed certificate is not included as part of
   the prospective certification path.  Information about trust anchors
   is provided as inputs to the certification path validation algorithm
   (Section 6.1.1).
-/
def TrustAnchor.encoding : TrustAnchor → Option Bytes
  | .key .. => none
  | .certificate cert => some cert.der.encode

/- RFC text (verbatim):
RFC 5280 6.1.3:
         (3)  At the current time, the certificate is not revoked.  This
              may be determined by obtaining the appropriate CRL
              (Section 6.3), by status information, or by out-of-band
              mechanisms.
-/
inductive RevocationStatus where
  | good
  | revoked
  | unknown
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 6.1.3:
         (3)  At the current time, the certificate is not revoked.  This
              may be determined by obtaining the appropriate CRL
              (Section 6.3), by status information, or by out-of-band
              mechanisms.
-/
/-- The status of a decoded certificate on a path from a trust anchor, at
the same time and under the same working issuer name and working public
key used for its signature. The three sources of 6.1.3(a)(3): CRLs, bound
to section 6.3 by `X509CrlValidation.CrlStatusSource` (the trust anchor is
an argument because step (f) of 6.3.3 validates the CRL issuer's path
from it); status information, an OCSP response (RFC 6960) accepted under
RFC 6960 section 3.2, whose good, revoked and unknown states (RFC 6960
section 2.2) are these three, and which rfc/x509 does not state; and
out-of-band mechanisms, an input. -/
abbrev StatusSource :=
  TrustAnchor → DateTime → DName → SubjectPublicKeyInfo → Parsed → RevocationStatus

/- RFC text (verbatim):
RFC 5280 6.1.3:
         (3)  At the current time, the certificate is not revoked.  This
              may be determined by obtaining the appropriate CRL
              (Section 6.3), by status information, or by out-of-band
              mechanisms.
-/
inductive RevocationProfile where
  | requireGood (status : StatusSource)

/- RFC text (verbatim):
RFC 5280 6.1.3:
         (1)  The signature on the certificate can be verified using
              working_public_key_algorithm, the working_public_key, and
              the working_public_key_parameters.
-/
/-- The implementation's signature verifier, parameterized by the algorithm
identifier, the effective issuer key, the exact TBS octets and the signature
bits: which algorithms it supports (RFC 5280 4.1.1.2: "other signature
algorithms MAY also be supported"), and its verdict for an algorithm with no
reference. `signatureValid` also requires the reference verdict
(`Algorithms.SignatureVerifies`) wherever one exists. -/
abbrev SignatureVerification :=
  AlgorithmIdentifier → SubjectPublicKeyInfo → Bytes → List Bool → Prop

/- RFC text (verbatim):
RFC 5280 6.1.1:
6.1.1.  Inputs

   This algorithm assumes that the following nine inputs are provided to
   the path processing logic:

      (a)  a prospective certification path of length n.

      (b)  the current date/time.

RFC 5280 6.1.1:
      (c)  user-initial-policy-set:  A set of certificate policy
           identifiers naming the policies that are acceptable to the
           certificate user.  The user-initial-policy-set contains the
           special value any-policy if the user is not concerned about
           certificate policy.

RFC 5280 6.1.1:
      (e)  initial-policy-mapping-inhibit, which indicates if policy
           mapping is allowed in the certification path.

      (f)  initial-explicit-policy, which indicates if the path must be
           valid for at least one of the certificate policies in the
           user-initial-policy-set.

      (g)  initial-any-policy-inhibit, which indicates whether the
           anyPolicy OID should be processed if it is included in a
           certificate.

      (h)  initial-permitted-subtrees, which indicates for each name
           type (e.g., X.500 distinguished names, email addresses, or IP
           addresses) a set of subtrees within which all subject names
           in every certificate in the certification path MUST fall.
           The initial-permitted-subtrees input includes a set for each
           name type.  For each name type, the set may consist of a

           single subtree that includes all names of that name type or
           one or more subtrees that each specifies a subset of the
           names of that name type, or the set may be empty.  If the set
           for a name type is empty, then the certification path will be
           considered invalid if any certificate in the certification
           path includes a name of that name type.

      (i)  initial-excluded-subtrees, which indicates for each name type
           (e.g., X.500 distinguished names, email addresses, or IP
           addresses) a set of subtrees within which no subject name in
           any certificate in the certification path may fall.  The
           initial-excluded-subtrees input includes a set for each name
           type.  For each name type, the set may be empty or may
           consist of one or more subtrees that each specifies a subset
           of the names of that name type.  If the set for a name type
           is empty, then no names of that name type are excluded.

   Conforming implementations are not required to support the setting of
   all of these inputs.  For example, a conforming implementation may be
   designed to validate all certification paths using a value of FALSE
   for initial-any-policy-inhibit.

RFC 5280 6.1:
   This text describes an algorithm for X.509 path processing.  A
   conforming implementation MUST include an X.509 path processing
   procedure that is functionally equivalent to the external behavior of
   this algorithm.  However, support for some of the certificate
   extensions processed in this algorithm are OPTIONAL for compliant
   implementations.  Clients that do not support these extensions MAY
   omit the corresponding steps in the path validation algorithm.

   For example, clients are not required to support the policy mappings
   extension.  Clients that do not support this extension MAY omit the
   path validation steps where policy mappings are processed.  Note that
   clients MUST reject the certificate if it contains an unsupported
   critical extension.
-/
structure Config where
  recognition : Recognition
  nameMatching : NameMatching
  signature : SignatureVerification
  /- RFC text (verbatim):
  RFC 8032 5.1.7:
     3.  Check the group equation [8][S]B = [8]R + [8][k]A'.  It's
         sufficient, but not required, to instead check [S]B = R + [k]A'.

  RFC 8032 5.2.7:
     3.  Check the group equation [4][S]B = [4]R + [4][k]A'.  It's
         sufficient, but not required, to instead check [S]B = R + [k]A'.

  RFC 5480 2.2:
     Implementations of Elliptic Curve Cryptography according to this
     document MUST support the uncompressed form and MAY support the
     compressed form of the ECC public key.
  -/
  /-- The choices the algorithm RFCs leave to the verifier. -/
  verifier : Algorithms.VerifierChoices
  revocation : RevocationProfile
  /-- A trusted out-of-band CA authorization for a legacy intermediate. -/
  legacyCA : Certificate → Prop
  initialPolicies : List Oid := [oidAnyPolicy]
  requireExplicitPolicy : Bool := false
  inhibitMapping : Bool := false
  inhibitAnyPolicy : Bool := false
  /-- `none` is unrestricted, and `some []` excludes every name of the form. -/
  permitted : NameForm → Option (List GeneralSubtree) := fun _ => none
  excluded : List GeneralSubtree := []

/- RFC text (verbatim):
RFC 5280 6.1:
   To meet this goal, the path validation process verifies, among other
   things, that a prospective certification path (a sequence of n
   certificates) satisfies the following conditions:

      (a)  for all x in {1, ..., n-1}, the subject of certificate x is
           the issuer of certificate x+1;

      (b)  certificate 1 is issued by the trust anchor;

      (c)  certificate n is the certificate to be validated (i.e., the
           target certificate); and

      (d)  for all x in {1, ..., n}, the certificate was valid at the
           time in question.

   A certificate MUST NOT appear more than once in a prospective
   certification path.

RFC 5280 6.1.1:
      (a)  a prospective certification path of length n.
-/
structure Candidate where
  intermediates : List Parsed
  target : Parsed
  deriving Repr

/- No RFC rule: the path as one list, issuer to target -/
def Candidate.certificates (path : Candidate) : List Parsed :=
  path.intermediates ++ [path.target]

/- RFC text (verbatim):
RFC 5280 6.1:
   A certificate MUST NOT appear more than once in a prospective
   certification path.

RFC 5280 6.1.1:
      (a)  a prospective certification path of length n.

      (b)  the current date/time.
-/
def InputsOk (anchor : TrustAnchor) (time : DateTime) (path : Candidate) : Prop :=
  time.Valid ∧ (path.certificates.map Parsed.encode).Nodup ∧
    ∀ cert ∈ path.certificates, anchor.encoding ≠ some cert.encode

/- No RFC rule: the decoded extension values of a certificate -/
def extensionValues (cert : Parsed) : List ExtValue :=
  cert.contents.filterMap fun content => match content with
    | .known value => some value
    | .opaque => none

/- RFC text (verbatim):
RFC 5280 6.1.3:
      (d)  If the certificate policies extension is present in the
           certificate and the valid_policy_tree is not NULL, process
           the policy information by performing the following steps in
           order:
-/
def assertedPolicies (cert : Parsed) : List Oid :=
  (extensionValues cert).flatMap fun value => match value with
    | .certificatePolicies policies => policies.map PolicyInformation.policyIdentifier
    | _ => []

/- RFC text (verbatim):
RFC 5280 6.1.4:
      (a)  If a policy mappings extension is present, verify that the
           special value anyPolicy does not appear as an
           issuerDomainPolicy or a subjectDomainPolicy.

      (b)  If a policy mappings extension is present, then for each
           issuerDomainPolicy ID-P in the policy mappings extension:
-/
def policyMappings (cert : Parsed) : List (Oid × Oid) :=
  (extensionValues cert).flatMap fun value => match value with
    | .policyMappings pairs => pairs
    | _ => []

/- No RFC rule: the finite set of policy OIDs a path can name, used to enumerate graph nodes -/
/-- Every possible node key is an asserted policy, a mapping endpoint,
or anyPolicy. The alphabet is immutable for this validation call. -/
def Candidate.policyAlphabet (path : Candidate) : List Oid :=
  (oidAnyPolicy :: path.certificates.flatMap fun cert =>
    assertedPolicies cert ++ (policyMappings cert).flatMap fun (issuer, subject) =>
      [issuer, subject]).eraseDups

/- RFC text (verbatim):
RFC 5280 6.1.2:
      (d)  explicit_policy:  an integer that indicates if a non-NULL
           valid_policy_tree is required.  The integer indicates the
           number of non-self-issued certificates to be processed before
           this requirement is imposed.  Once set, this variable may be
           decreased, but may not be increased.  That is, if a
           certificate in the path requires a non-NULL
           valid_policy_tree, a later certificate cannot remove this
           requirement.  If initial-explicit-policy is set, then the
           initial value is 0, otherwise the initial value is n+1.

      (e)  inhibit_anyPolicy:  an integer that indicates whether the
           anyPolicy policy identifier is considered a match.  The
           integer indicates the number of non-self-issued certificates
           to be processed before the anyPolicy OID, if asserted in a
           certificate other than an intermediate self-issued
           certificate, is ignored.  Once set, this variable may be
           decreased, but may not be increased.  That is, if a
           certificate in the path inhibits processing of anyPolicy, a
           later certificate cannot permit it.  If initial-any-policy-
           inhibit is set, then the initial value is 0, otherwise the
           initial value is n+1.

      (f)  policy_mapping:  an integer that indicates if policy mapping
           is permitted.  The integer indicates the number of non-self-
           issued certificates to be processed before policy mapping is
           inhibited.  Once set, this variable may be decreased, but may
           not be increased.  That is, if a certificate in the path
           specifies that policy mapping is not permitted, it cannot be
           overridden by a later certificate.  If initial-policy-
           mapping-inhibit is set, then the initial value is 0,
           otherwise the initial value is n+1.
-/
structure PolicyCounters where
  explicit : Nat
  mapping : Nat
  any : Nat
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 6.1.2:
6.1.2.  Initialization

   This initialization phase establishes eleven state variables based
   upon the nine inputs:

RFC 5280 6.1.2:
      (b)  permitted_subtrees:  a set of root names for each name type
           (e.g., X.500 distinguished names, email addresses, or IP
           addresses) defining a set of subtrees within which all
           subject names in subsequent certificates in the certification
           path MUST fall.  This variable includes a set for each name
           type, and the initial value is initial-permitted-subtrees.

      (c)  excluded_subtrees:  a set of root names for each name type
           (e.g., X.500 distinguished names, email addresses, or IP
           addresses) defining a set of subtrees within which no subject
           name in subsequent certificates in the certification path may
           fall.  This variable includes a set for each name type, and
           the initial value is initial-excluded-subtrees.

      (d)  explicit_policy:  an integer that indicates if a non-NULL
           valid_policy_tree is required.  The integer indicates the
           number of non-self-issued certificates to be processed before
           this requirement is imposed.  Once set, this variable may be
           decreased, but may not be increased.  That is, if a
           certificate in the path requires a non-NULL
           valid_policy_tree, a later certificate cannot remove this
           requirement.  If initial-explicit-policy is set, then the
           initial value is 0, otherwise the initial value is n+1.

      (e)  inhibit_anyPolicy:  an integer that indicates whether the
           anyPolicy policy identifier is considered a match.  The
           integer indicates the number of non-self-issued certificates
           to be processed before the anyPolicy OID, if asserted in a
           certificate other than an intermediate self-issued
           certificate, is ignored.  Once set, this variable may be
           decreased, but may not be increased.  That is, if a
           certificate in the path inhibits processing of anyPolicy, a
           later certificate cannot permit it.  If initial-any-policy-
           inhibit is set, then the initial value is 0, otherwise the
           initial value is n+1.

      (f)  policy_mapping:  an integer that indicates if policy mapping
           is permitted.  The integer indicates the number of non-self-
           issued certificates to be processed before policy mapping is
           inhibited.  Once set, this variable may be decreased, but may
           not be increased.  That is, if a certificate in the path
           specifies that policy mapping is not permitted, it cannot be
           overridden by a later certificate.  If initial-policy-
           mapping-inhibit is set, then the initial value is 0,
           otherwise the initial value is n+1.

      (g)  working_public_key_algorithm:  the digital signature
           algorithm used to verify the signature of a certificate.  The
           working_public_key_algorithm is initialized from the trusted
           public key algorithm provided in the trust anchor
           information.

      (h)  working_public_key:  the public key used to verify the
           signature of a certificate.  The working_public_key is
           initialized from the trusted public key provided in the trust
           anchor information.

      (i)  working_public_key_parameters:  parameters associated with
           the current public key that may be required to verify a
           signature (depending upon the algorithm).  The
           working_public_key_parameters variable is initialized from
           the trusted public key parameters provided in the trust
           anchor information.

      (j)  working_issuer_name:  the issuer distinguished name expected
           in the next certificate in the chain.  The
           working_issuer_name is initialized to the trusted issuer name
           provided in the trust anchor information.

      (k)  max_path_length:  this integer is initialized to n, is
           decremented for each non-self-issued certificate in the path,
           and may be reduced to the value in the path length constraint
           field within the basic constraints extension of a CA
           certificate.

   Upon completion of the initialization steps, perform the basic
   certificate processing steps specified in 6.1.3.
-/
structure State where
  issuer : DName
  publicKey : SubjectPublicKeyInfo
  /-- Borrowed prefix of the presented path, most recent CA first. Each
  CA contributes a separate permitted clause and its excluded subtrees. -/
  previous : List Parsed
  remaining : Nat
  counters : PolicyCounters
  alphabet : List Oid
  policies : PolicyGraph
  /- RFC text (verbatim):
RFC 5280 6.3.3:
      (f)  Obtain and validate the certification path for the issuer of
           the complete CRL.  The trust anchor for the certification
           path MUST be the same as the trust anchor used to validate
           the target certificate.  If a key usage extension is present
           in the CRL issuer's certificate, verify that the cRLSign bit
           is set.

RFC 5280 6.1.3:
         (3)  At the current time, the certificate is not revoked.  This
              may be determined by obtaining the appropriate CRL
              (Section 6.3), by status information, or by out-of-band
              mechanisms.
  -/
  /-- The trust anchor of the path. Not a state variable of 6.1.2: the
  revocation status of 6.1.3(a)(3) depends on it when CRLs are the
  source, since step (f) of 6.3.3 validates the CRL issuer's path from the
  same trust anchor. -/
  anchor : TrustAnchor
  deriving Repr

/- RFC text (verbatim):
RFC 5280 6.1.2:
6.1.2.  Initialization

   This initialization phase establishes eleven state variables based
   upon the nine inputs:

RFC 5280 6.1.2:
      (b)  permitted_subtrees:  a set of root names for each name type
           (e.g., X.500 distinguished names, email addresses, or IP
           addresses) defining a set of subtrees within which all
           subject names in subsequent certificates in the certification
           path MUST fall.  This variable includes a set for each name
           type, and the initial value is initial-permitted-subtrees.

      (c)  excluded_subtrees:  a set of root names for each name type
           (e.g., X.500 distinguished names, email addresses, or IP
           addresses) defining a set of subtrees within which no subject
           name in subsequent certificates in the certification path may
           fall.  This variable includes a set for each name type, and
           the initial value is initial-excluded-subtrees.

      (d)  explicit_policy:  an integer that indicates if a non-NULL
           valid_policy_tree is required.  The integer indicates the
           number of non-self-issued certificates to be processed before
           this requirement is imposed.  Once set, this variable may be
           decreased, but may not be increased.  That is, if a
           certificate in the path requires a non-NULL
           valid_policy_tree, a later certificate cannot remove this
           requirement.  If initial-explicit-policy is set, then the
           initial value is 0, otherwise the initial value is n+1.

      (e)  inhibit_anyPolicy:  an integer that indicates whether the
           anyPolicy policy identifier is considered a match.  The
           integer indicates the number of non-self-issued certificates
           to be processed before the anyPolicy OID, if asserted in a
           certificate other than an intermediate self-issued
           certificate, is ignored.  Once set, this variable may be
           decreased, but may not be increased.  That is, if a
           certificate in the path inhibits processing of anyPolicy, a
           later certificate cannot permit it.  If initial-any-policy-
           inhibit is set, then the initial value is 0, otherwise the
           initial value is n+1.

      (f)  policy_mapping:  an integer that indicates if policy mapping
           is permitted.  The integer indicates the number of non-self-
           issued certificates to be processed before policy mapping is
           inhibited.  Once set, this variable may be decreased, but may
           not be increased.  That is, if a certificate in the path
           specifies that policy mapping is not permitted, it cannot be
           overridden by a later certificate.  If initial-policy-
           mapping-inhibit is set, then the initial value is 0,
           otherwise the initial value is n+1.

      (g)  working_public_key_algorithm:  the digital signature
           algorithm used to verify the signature of a certificate.  The
           working_public_key_algorithm is initialized from the trusted
           public key algorithm provided in the trust anchor
           information.

      (h)  working_public_key:  the public key used to verify the
           signature of a certificate.  The working_public_key is
           initialized from the trusted public key provided in the trust
           anchor information.

      (i)  working_public_key_parameters:  parameters associated with
           the current public key that may be required to verify a
           signature (depending upon the algorithm).  The
           working_public_key_parameters variable is initialized from
           the trusted public key parameters provided in the trust
           anchor information.

      (j)  working_issuer_name:  the issuer distinguished name expected
           in the next certificate in the chain.  The
           working_issuer_name is initialized to the trusted issuer name
           provided in the trust anchor information.

      (k)  max_path_length:  this integer is initialized to n, is
           decremented for each non-self-issued certificate in the path,
           and may be reduced to the value in the path length constraint
           field within the basic constraints extension of a CA
           certificate.

   Upon completion of the initialization steps, perform the basic
   certificate processing steps specified in 6.1.3.
-/
def initialState (cfg : Config) (anchor : TrustAnchor) (path : Candidate) : State :=
  let length := path.certificates.length
  let initial := fun inhibit : Bool => if inhibit then 0 else length + 1
  ⟨anchor.name, anchor.publicKey, [], length,
    ⟨initial cfg.requireExplicitPolicy, initial cfg.inhibitMapping,
      initial cfg.inhibitAnyPolicy⟩, path.policyAlphabet, [rootPolicy], anchor⟩

/- RFC text (verbatim):
RFC 5280 6.1.3:
         (2)  The certificate validity period includes the current time.
-/
def validAt (time : DateTime) (cert : Parsed) : Prop :=
  cert.InValidityPeriod time

/- RFC text (verbatim):
RFC 5280 6.1.3:
         (4)  The certificate issuer name is the working_issuer_name.
-/
def issuedBy (cfg : Config) (state : State) (cert : Parsed) : Prop :=
  DnMatch cfg.nameMatching cert.tbs.issuer state.issuer

/- RFC text (verbatim):
RFC 5280 6.1.3:
      (a)  Verify the basic certificate information.  The certificate
           MUST satisfy each of the following:

         (1)  The signature on the certificate can be verified using
              working_public_key_algorithm, the working_public_key, and
              the working_public_key_parameters.

RFC 5280 4.1.1.3:
   The signatureValue field contains a digital signature computed upon
   the ASN.1 DER encoded tbsCertificate.  The ASN.1 DER encoded
   tbsCertificate is used as the input to the signature function.  This
   signature value is encoded as a BIT STRING and included in the
   signature field.  The details of this process are specified for each
   of the algorithms listed in [RFC3279], [RFC4055], and [RFC4491].
-/
def signatureValid (cfg : Config) (state : State) (cert : Parsed) : Prop :=
  cert.cert.signatureAlgorithm.der.encode = cert.tbs.signature.der.encode ∧
    cfg.signature cert.cert.signatureAlgorithm state.publicKey cert.tbs.der.encode
      cert.cert.signatureValue ∧
    Algorithms.SignatureVerifies cfg.verifier cert.cert.signatureAlgorithm state.publicKey
      cert.tbs.der.encode cert.cert.signatureValue

/- RFC text (verbatim):
RFC 5280 6.1.3:
         (3)  At the current time, the certificate is not revoked.  This
              may be determined by obtaining the appropriate CRL
              (Section 6.3), by status information, or by out-of-band
              mechanisms.
-/
def revocationOk (profile : RevocationProfile) (time : DateTime)
    (state : State) (cert : Parsed) : Prop :=
  match profile with
  | .requireGood status => status state.anchor time state.issuer state.publicKey cert = .good

/- RFC text (verbatim):
RFC 5280 6.1.1:
      (h)  initial-permitted-subtrees, which indicates for each name
           type (e.g., X.500 distinguished names, email addresses, or IP
           addresses) a set of subtrees within which all subject names
           in every certificate in the certification path MUST fall.
           The initial-permitted-subtrees input includes a set for each
           name type.  For each name type, the set may consist of a

           single subtree that includes all names of that name type or
           one or more subtrees that each specifies a subset of the
           names of that name type, or the set may be empty.  If the set
           for a name type is empty, then the certification path will be
           considered invalid if any certificate in the certification
           path includes a name of that name type.

      (i)  initial-excluded-subtrees, which indicates for each name type
           (e.g., X.500 distinguished names, email addresses, or IP
           addresses) a set of subtrees within which no subject name in
           any certificate in the certification path may fall.  The
           initial-excluded-subtrees input includes a set for each name
           type.  For each name type, the set may be empty or may
           consist of one or more subtrees that each specifies a subset
           of the names of that name type.  If the set for a name type
           is empty, then no names of that name type are excluded.

   Conforming implementations are not required to support the setting of
   all of these inputs.  For example, a conforming implementation may be
   designed to validate all certification paths using a value of FALSE
   for initial-any-policy-inhibit.

RFC 5280 6.1.3:
      (b)  If certificate i is self-issued and it is not the final
           certificate in the path, skip this step for certificate i.
           Otherwise, verify that the subject name is within one of the
           permitted_subtrees for X.500 distinguished names, and verify
           that each of the alternative names in the subjectAltName
           extension (critical or non-critical) is within one of the
           permitted_subtrees for that name type.

      (c)  If certificate i is self-issued and it is not the final
           certificate in the path, skip this step for certificate i.
           Otherwise, verify that the subject name is not within any of
           the excluded_subtrees for X.500 distinguished names, and
           verify that each of the alternative names in the
           subjectAltName extension (critical or non-critical) is not
           within any of the excluded_subtrees for that name type.
-/
def initialNamesAllow (cfg : Config) (cert : Parsed) : Prop :=
  let r := cfg.recognition
  let m := cfg.nameMatching
  (∀ g, cert.ConstrainedName g → ∀ subtrees,
    cfg.permitted (r.ConstraintForm g) = some subtrees →
      (∃ subtree ∈ subtrees, subtree.base.form = r.ConstraintForm g ∧ r.InSubtree m g subtree)) ∧
  (∀ form subtrees, cfg.permitted form = some subtrees →
    ¬ SubtreesMustReject r m true (some subtrees) none cert) ∧
  ¬ SubtreesMustReject r m true none (some cfg.excluded) cert

/- RFC text (verbatim):
RFC 5280 6.1.3:
      (b)  If certificate i is self-issued and it is not the final
           certificate in the path, skip this step for certificate i.
           Otherwise, verify that the subject name is within one of the
           permitted_subtrees for X.500 distinguished names, and verify
           that each of the alternative names in the subjectAltName
           extension (critical or non-critical) is within one of the
           permitted_subtrees for that name type.

      (c)  If certificate i is self-issued and it is not the final
           certificate in the path, skip this step for certificate i.
           Otherwise, verify that the subject name is not within any of
           the excluded_subtrees for X.500 distinguished names, and
           verify that each of the alternative names in the
           subjectAltName extension (critical or non-critical) is not
           within any of the excluded_subtrees for that name type.

RFC 5280 6.1.4:
      (g)  If a name constraints extension is included in the
           certificate, modify the permitted_subtrees and
           excluded_subtrees state variables as follows:

         (1)  If permittedSubtrees is present in the certificate, set
              the permitted_subtrees state variable to the intersection
              of its previous value and the value indicated in the
              extension field.  If permittedSubtrees does not include a
              particular name type, the permitted_subtrees state
              variable is unchanged for that name type.  For example,
              the intersection of example.com and foo.example.com is
              foo.example.com.  And the intersection of example.com and
              example.net is the empty set.

         (2)  If excludedSubtrees is present in the certificate, set the
              excluded_subtrees state variable to the union of its
              previous value and the value indicated in the extension
              field.  If excludedSubtrees does not include a particular
              name type, the excluded_subtrees state variable is
              unchanged for that name type.  For example, the union of
              the name spaces example.com and foo.example.com is
              example.com.  And the union of example.com and example.net
              is both name spaces.
-/
/-- Intersect permitted sets by checking each CA's contribution
independently. This retains empty intersections and avoids materializing
new subtrees. The same conjunction implements the union of exclusions. -/
def namesAllowed (cfg : Config) (state : State) (cert : Parsed) (final : Bool) : Prop :=
  (cert.SelfIssued cfg.nameMatching ∧ final = false) ∨
    (initialNamesAllow cfg cert ∧
      ∀ ca ∈ state.previous, NameConstraintsAllow cfg.recognition cfg.nameMatching ca cert final)

/- RFC text (verbatim):
RFC 5280 6.1.4:
      (o)  Recognize and process any other critical extension present in
           the certificate.  Process any other recognized non-critical
           extension present in the certificate that is relevant to path
           processing.

   If check (a), (k), (l), (n), or (o) fails, the procedure terminates,
   returning a failure indication and an appropriate reason.

RFC 5280 6.1.5:
      (f)  Recognize and process any other critical extension present in
           the certificate n.  Process any other recognized non-critical
           extension present in certificate n that is relevant to path
           processing.

RFC 5280 6.1:
   extension.  Clients that do not support this extension MAY omit the
   path validation steps where policy mappings are processed.  Note that
   clients MUST reject the certificate if it contains an unsupported
   critical extension.
-/
def certificateOk (cfg : Config) (cert : Parsed) : Prop :=
  cert.Valid cfg.recognition ∧
    (cert.extensions.map Extension.extnID).Nodup ∧
    (∀ rule, ¬ cert.Must cfg.recognition rule)

/- RFC text (verbatim):
RFC 9618 5.3 (replacing RFC 5280 6.1.3 (d)):
   |  (d)  If the certificate policies extension is present in the
   |       certificate and the valid_policy_graph is not NULL, process
   |       the policy information by performing the following steps in
   |       order:
   |
   |       (1)  For each policy P not equal to anyPolicy in the
   |            certificate policies extension, let P-OID denote the OID
   |            for policy P and P-Q denote the qualifier set for policy
   |            P.  Perform the following steps in order:
   |
   |          (i)   Let parent_nodes be the nodes at depth i-1 in the
   |                valid_policy_graph where P-OID is in the
   |                expected_policy_set.  If parent_nodes is not
   |                empty, create a child node as follows: set the
   |                valid_policy to P-OID, set the qualifier_set to
   |                P-Q, set the expected_policy_set to {P-OID}, and
   |                set the parent nodes to parent_nodes.

RFC 9618 5.3 (replacing RFC 5280 6.1.3 (d)):
   |       (2)  If the certificate policies extension includes the
   |            policy anyPolicy with the qualifier set AP-Q and either
   |            (a) inhibit_anyPolicy is greater than 0 or (b) i<n and
   |            the certificate is self-issued, then:
   |
   |            For each policy OID P-OID (including anyPolicy) that
   |            appears in the expected_policy_set of some node in the
   |            valid_policy_graph for depth i-1, if P-OID does not
   |            appear as the valid_policy of some node at depth i,
   |            create a single child node with the following values:
   |            set the valid_policy to P-OID, set the qualifier_set to
   |            AP-Q, set the expected_policy_set to {P-OID}, and set
   |            the parents to the nodes at depth i-1 where P-OID
   |            appears in expected_policy_set.
   |
   |            This is equivalent to running step (1) above as if the
   |            certificate policies extension contained a policy with
   |            OID P-OID and qualifier set AP-Q.

RFC 9618 5.3 (replacing RFC 5280 6.1.3 (e), (f)):
   |  (e)  If the certificate policies extension is not present, set the
   |       valid_policy_graph to NULL.
   |
   |  (f)  Verify that either explicit_policy is greater than 0 or the
   |       valid_policy_graph is not equal to NULL.
-/
def certificatePolicies (cfg : Config) (state : State) (cert : Parsed) (final : Bool) :
    PolicyLevel :=
  let allowed := state.counters.any > 0 ∨ (final = false ∧ cert.SelfIssued cfg.nameMatching)
  processPolicies state.alphabet (PolicyGraph.frontier state.policies) (assertedPolicies cert)
    (if allowed then true else false)

/- RFC text (verbatim):
RFC 5280 6.1.3:
6.1.3.  Basic Certificate Processing

   The basic path processing actions to be performed for certificate i
   (for all i in [1..n]) are listed below.

      (a)  Verify the basic certificate information.  The certificate
           MUST satisfy each of the following:

         (1)  The signature on the certificate can be verified using
              working_public_key_algorithm, the working_public_key, and
              the working_public_key_parameters.

         (2)  The certificate validity period includes the current time.

         (3)  At the current time, the certificate is not revoked.  This
              may be determined by obtaining the appropriate CRL
              (Section 6.3), by status information, or by out-of-band
              mechanisms.

         (4)  The certificate issuer name is the working_issuer_name.

RFC 5280 6.1.3:
      (b)  If certificate i is self-issued and it is not the final
           certificate in the path, skip this step for certificate i.
           Otherwise, verify that the subject name is within one of the
           permitted_subtrees for X.500 distinguished names, and verify
           that each of the alternative names in the subjectAltName
           extension (critical or non-critical) is within one of the
           permitted_subtrees for that name type.

      (c)  If certificate i is self-issued and it is not the final
           certificate in the path, skip this step for certificate i.
           Otherwise, verify that the subject name is not within any of
           the excluded_subtrees for X.500 distinguished names, and
           verify that each of the alternative names in the
           subjectAltName extension (critical or non-critical) is not
           within any of the excluded_subtrees for that name type.

RFC 9618 5.3 (replacing RFC 5280 6.1.3 (f)):
   |  (f)  Verify that either explicit_policy is greater than 0 or the
   |       valid_policy_graph is not equal to NULL.

RFC 5280 6.1.3:
   If any of steps (a), (b), (c), or (f) fails, the procedure
   terminates, returning a failure indication and an appropriate reason.
-/
def BasicOk (cfg : Config) (time : DateTime) (state : State) (cert : Parsed)
    (final : Bool) (policies : PolicyLevel) : Prop :=
  certificateOk cfg cert ∧ issuedBy cfg state cert ∧ signatureValid cfg state cert ∧
    validAt time cert ∧ revocationOk cfg.revocation time state cert ∧
    namesAllowed cfg state cert final ∧ (state.counters.explicit > 0 ∨ policies ≠ [])

/- RFC text (verbatim):
RFC 5280 6.1.4:
      (d)  Assign the certificate subjectPublicKey to
           working_public_key.

      (e)  If the subjectPublicKeyInfo field of the certificate contains
           an algorithm field with non-null parameters, assign the
           parameters to the working_public_key_parameters variable.

           If the subjectPublicKeyInfo field of the certificate contains
           an algorithm field with null parameters or parameters are
           omitted, compare the certificate subjectPublicKey algorithm
           to the working_public_key_algorithm.  If the certificate
           subjectPublicKey algorithm and the
           working_public_key_algorithm are different, set the
           working_public_key_parameters to null.

      (f)  Assign the certificate subjectPublicKey algorithm to the
           working_public_key_algorithm variable.

RFC 5280 6.1.5:
      (c)  Assign the certificate subjectPublicKey to
           working_public_key.

      (d)  If the subjectPublicKeyInfo field of the certificate contains
           an algorithm field with non-null parameters, assign the
           parameters to the working_public_key_parameters variable.

           If the subjectPublicKeyInfo field of the certificate contains
           an algorithm field with null parameters or parameters are
           omitted, compare the certificate subjectPublicKey algorithm
           to the working_public_key_algorithm.  If the certificate
           subjectPublicKey algorithm and the
           working_public_key_algorithm are different, set the
           working_public_key_parameters to null.

      (e)  Assign the certificate subjectPublicKey algorithm to the
           working_public_key_algorithm variable.
-/
def inheritParameters (working next : SubjectPublicKeyInfo) : SubjectPublicKeyInfo :=
  let params := next.algorithm.parameters
  let params :=
    if params.isNone ∨ ∃ p, params = some p ∧ p.encode = (Node.prim (Tag.univ 5) []).encode then
      if next.algorithm.algorithm = working.algorithm.algorithm then working.algorithm.parameters
      else none
    else params
  { next with algorithm := { next.algorithm with parameters := params } }

/- RFC text (verbatim):
RFC 5280 6.1.4:
      (a)  If a policy mappings extension is present, verify that the
           special value anyPolicy does not appear as an
           issuerDomainPolicy or a subjectDomainPolicy.
-/
def mappingsOk (cert : Parsed) : Prop :=
  ∀ pair ∈ policyMappings cert, pair.1 ≠ oidAnyPolicy ∧ pair.2 ≠ oidAnyPolicy

/- RFC text (verbatim):
RFC 5280 6.1.4:
      (k)  If certificate i is a version 3 certificate, verify that the
           basicConstraints extension is present and that cA is set to
           TRUE.  (If certificate i is a version 1 or version 2
           certificate, then the application MUST either verify that
           certificate i is a CA certificate through out-of-band means
           or reject the certificate.  Conforming implementations may
           choose to reject all version 1 and version 2 intermediate
           certificates.)
-/
def caAuthorized (cfg : Config) (cert : Parsed) : Prop :=
  (cert.tbs.version = 2 ∧ cert.isCA) ∨
    ((cert.tbs.version = 0 ∨ cert.tbs.version = 1) ∧ cfg.legacyCA cert.cert)

/- RFC text (verbatim):
RFC 5280 6.1.4:
      (l)  If the certificate was not self-issued, verify that
           max_path_length is greater than zero and decrement
           max_path_length by 1.
-/
def pathLengthOk (cfg : Config) (state : State) (cert : Parsed) : Prop :=
  cert.SelfIssued cfg.nameMatching ∨ state.remaining > 0

/- RFC text (verbatim):
RFC 5280 6.1.4:
      (a)  If a policy mappings extension is present, verify that the
           special value anyPolicy does not appear as an
           issuerDomainPolicy or a subjectDomainPolicy.

RFC 5280 6.1.4:
      (k)  If certificate i is a version 3 certificate, verify that the
           basicConstraints extension is present and that cA is set to
           TRUE.  (If certificate i is a version 1 or version 2
           certificate, then the application MUST either verify that
           certificate i is a CA certificate through out-of-band means
           or reject the certificate.  Conforming implementations may
           choose to reject all version 1 and version 2 intermediate
           certificates.)

      (l)  If the certificate was not self-issued, verify that
           max_path_length is greater than zero and decrement
           max_path_length by 1.

      (m)  If pathLenConstraint is present in the certificate and is
           less than max_path_length, set max_path_length to the value
           of pathLenConstraint.

      (n)  If a key usage extension is present, verify that the
           keyCertSign bit is set.

RFC 5280 6.1.4:
   If (a), (k), (l), (n), and (o) have completed successfully, increment
   i and perform the basic certificate processing specified in Section
   6.1.3.
-/
def IntermediateOk (cfg : Config) (state : State) (cert : Parsed) : Prop :=
  mappingsOk cert ∧ caAuthorized cfg cert ∧ pathLengthOk cfg state cert ∧
    KeyUsageAllows cert .certificateSignature

/- RFC text (verbatim):
RFC 5280 6.1.2:
      (k)  max_path_length:  this integer is initialized to n, is
           decremented for each non-self-issued certificate in the path,
           and may be reduced to the value in the path length constraint
           field within the basic constraints extension of a CA
           certificate.

   Upon completion of the initialization steps, perform the basic
   certificate processing steps specified in 6.1.3.

RFC 5280 6.1.4:
      (l)  If the certificate was not self-issued, verify that
           max_path_length is greater than zero and decrement
           max_path_length by 1.

      (m)  If pathLenConstraint is present in the certificate and is
           less than max_path_length, set max_path_length to the value
           of pathLenConstraint.
-/
def remainingPath (cfg : Config) (state : State) (cert : Parsed) : Nat :=
  let remaining := if cert.SelfIssued cfg.nameMatching then state.remaining else state.remaining - 1
  (extensionValues cert).foldl (fun limit value => match value with
    | .basicConstraints _ (some length) => min limit length
    | _ => limit) remaining

/- RFC text (verbatim):
RFC 5280 6.1.4:
      (h)  If certificate i is not self-issued:

         (1)  If explicit_policy is not 0, decrement explicit_policy by
              1.

         (2)  If policy_mapping is not 0, decrement policy_mapping by 1.

         (3)  If inhibit_anyPolicy is not 0, decrement inhibit_anyPolicy
              by 1.

      (i)  If a policy constraints extension is included in the
           certificate, modify the explicit_policy and policy_mapping
           state variables as follows:

         (1)  If requireExplicitPolicy is present and is less than
              explicit_policy, set explicit_policy to the value of
              requireExplicitPolicy.

         (2)  If inhibitPolicyMapping is present and is less than
              policy_mapping, set policy_mapping to the value of
              inhibitPolicyMapping.

      (j)  If the inhibitAnyPolicy extension is included in the
           certificate and is less than inhibit_anyPolicy, set
           inhibit_anyPolicy to the value of inhibitAnyPolicy.
-/
def PolicyCounters.afterIntermediate (cfg : Config) (counters : PolicyCounters)
    (cert : Parsed) : PolicyCounters :=
  let tick := fun value : Nat => if cert.SelfIssued cfg.nameMatching then value else value - 1
  (extensionValues cert).foldl (fun limits value => match value with
    | .policyConstraints explicit mapping =>
      { limits with
        explicit := min limits.explicit (explicit.getD limits.explicit)
        mapping := if cfg.recognition.supportsInhibitPolicyMapping then
            min limits.mapping (mapping.getD limits.mapping) else limits.mapping }
    | .inhibitAnyPolicy n => { limits with any := min limits.any n }
    | _ => limits) ⟨tick counters.explicit, tick counters.mapping, tick counters.any⟩

/- RFC text (verbatim):
RFC 5280 6.1.4:
6.1.4.  Preparation for Certificate i+1

      To prepare for processing of certificate i+1, perform the
      following steps for certificate i:

RFC 5280 6.1.4:
      (c)  Assign the certificate subject name to working_issuer_name.

      (d)  Assign the certificate subjectPublicKey to
           working_public_key.

      (e)  If the subjectPublicKeyInfo field of the certificate contains
           an algorithm field with non-null parameters, assign the
           parameters to the working_public_key_parameters variable.

           If the subjectPublicKeyInfo field of the certificate contains
           an algorithm field with null parameters or parameters are
           omitted, compare the certificate subjectPublicKey algorithm
           to the working_public_key_algorithm.  If the certificate
           subjectPublicKey algorithm and the
           working_public_key_algorithm are different, set the
           working_public_key_parameters to null.

      (f)  Assign the certificate subjectPublicKey algorithm to the
           working_public_key_algorithm variable.

      (g)  If a name constraints extension is included in the
           certificate, modify the permitted_subtrees and
           excluded_subtrees state variables as follows:

         (1)  If permittedSubtrees is present in the certificate, set
              the permitted_subtrees state variable to the intersection
              of its previous value and the value indicated in the
              extension field.  If permittedSubtrees does not include a
              particular name type, the permitted_subtrees state
              variable is unchanged for that name type.  For example,
              the intersection of example.com and foo.example.com is
              foo.example.com.  And the intersection of example.com and
              example.net is the empty set.

         (2)  If excludedSubtrees is present in the certificate, set the
              excluded_subtrees state variable to the union of its
              previous value and the value indicated in the extension
              field.  If excludedSubtrees does not include a particular
              name type, the excluded_subtrees state variable is
              unchanged for that name type.  For example, the union of
              the name spaces example.com and foo.example.com is
              example.com.  And the union of example.com and example.net
              is both name spaces.

RFC 9618 5.4 (replacing RFC 5280 6.1.4 (b)):
   |  (b)  If a policy mappings extension is present, then for each
   |       issuerDomainPolicy ID-P in the policy mappings extension:
   |
   |       (1)  If the policy_mapping variable is greater than 0 and
   |            there is a node in the valid_policy_graph of depth i
   |            where ID-P is the valid_policy, set expected_policy_set
   |            to the set of subjectDomainPolicy values that are
   |            specified as equivalent to ID-P by the policy mappings
   |            extension.
   |
   |       (2)  If the policy_mapping variable is greater than 0 and no
   |            node of depth i in the valid_policy_graph has a
   |            valid_policy of ID-P but there is a node of depth i with
   |            a valid_policy of anyPolicy, then generate a child node
   |            of the node of depth i-1 that has a valid_policy of
   |            anyPolicy as follows:
   |
   |            (i)    set the valid_policy to ID-P;
   |
   |            (ii)   set the qualifier_set to the qualifier set of the
   |                   policy anyPolicy in the certificate policies
   |                   extension of certificate i; and
   |
   |            (iii)  set the expected_policy_set to the set of
   |                   subjectDomainPolicy values that are specified as
   |                   equivalent to ID-P by the policy mappings
   |                   extension.
   |
   |       (3)  If the policy_mapping variable is equal to 0:
   |
   |            (i)   delete the node, if any, of depth i in the
   |                  valid_policy_graph where ID-P is the valid_policy.
   |
   |            (ii)  If there is a node in the valid_policy_graph of
   |                  depth i-1 or less without any child nodes, delete
   |                  that node.  Repeat this step until there are no
   |                  nodes of depth i-1 or less without children.
-/
def nextState (cfg : Config) (state : State) (cert : Parsed) (policies : PolicyLevel) : State :=
  ⟨cert.tbs.subject, inheritParameters state.publicKey cert.tbs.subjectPublicKeyInfo,
    cert :: state.previous, remainingPath cfg state cert,
    state.counters.afterIntermediate cfg cert, state.alphabet,
    PolicyGraph.advance state.policies (applyMappings state.alphabet policies (policyMappings cert)
      (state.counters.mapping > 0)), state.anchor⟩

/- RFC text (verbatim):
RFC 9618 5.6 (replacing RFC 5280 6.1.6):
   |  If path processing succeeds, the procedure terminates, returning a
   |  success indication together with the final value of the
   |  user_constrained_policy_set, the working_public_key, the
   |  working_public_key_algorithm, and the
   |  working_public_key_parameters.
-/
structure Result where
  publicKey : SubjectPublicKeyInfo
  policies : List Oid
  deriving Repr

/- RFC text (verbatim):
RFC 5280 6.1.5:
6.1.5.  Wrap-Up Procedure

   To complete the processing of the target certificate, perform the
   following steps for certificate n:

      (a)  If explicit_policy is not 0, decrement explicit_policy by 1.

      (b)  If a policy constraints extension is included in the
           certificate and requireExplicitPolicy is present and has a
           value of 0, set the explicit_policy state variable to 0.
-/
def targetExplicit (state : State) (cert : Parsed) : Nat :=
  if ∃ mapping, cert.HasV (.policyConstraints (some 0) mapping) then 0
  else state.counters.explicit - 1

/- RFC text (verbatim):
RFC 5280 6.1.5:
      (c)  Assign the certificate subjectPublicKey to
           working_public_key.

      (d)  If the subjectPublicKeyInfo field of the certificate contains
           an algorithm field with non-null parameters, assign the
           parameters to the working_public_key_parameters variable.

           If the subjectPublicKeyInfo field of the certificate contains
           an algorithm field with null parameters or parameters are
           omitted, compare the certificate subjectPublicKey algorithm
           to the working_public_key_algorithm.  If the certificate
           subjectPublicKey algorithm and the
           working_public_key_algorithm are different, set the
           working_public_key_parameters to null.

      (e)  Assign the certificate subjectPublicKey algorithm to the
           working_public_key_algorithm variable.

RFC 9618 5.5 (replacing RFC 5280 6.1.5 (g)):
   |  (g)  Calculate the user_constrained_policy_set as follows.  The
   |       user_constrained_policy_set is a set of policy OIDs, along
   |       with associated policy qualifiers.
   |
   |       (1)  If the valid_policy_graph is NULL, set
   |            valid_policy_node_set to the empty set.
   |
   |       (2)  If the valid_policy_graph is not NULL, set
   |            valid_policy_node_set to the set of policy nodes whose
   |            valid_policy is not anyPolicy and whose parent list is a
   |            single node with valid_policy of anyPolicy.
   |
   |       (3)  If the valid_policy_graph is not NULL and contains a
   |            node of depth n with the valid_policy anyPolicy, add it
   |            to valid_policy_node_set.
   |
   |       (4)  Compute authority_constrained_policy_set, a set of
   |            policy OIDs and associated qualifiers as follows.  For
   |            each node in valid_policy_node_set:
   |
   |            (i)   Add the node's valid_policy to
   |                  authority_constrained_policy_set.
   |
   |            (ii)  Collect all qualifiers in the node, its ancestors,
   |                  and descendants and associate them with
   |                  valid_policy.  Applications that do not use policy
   |                  qualifiers MAY skip this step to simplify
   |                  processing.
   |
   |       (5)  Set user_constrained_policy_set to
   |            authority_constrained_policy_set.
   |
   |       (6)  If the user-initial-policy-set is not anyPolicy:
   |
   |            (i)   Remove any elements of user_constrained_policy_set
   |                  that do not appear in user-initial-policy-set.
   |
   |            (ii)  If anyPolicy appears in
   |                  authority_constrained_policy_set with qualifiers
   |                  AP-Q, for each OID P-OID in user-initial-policy-
   |                  set that does not appear in
   |                  user_constrained_policy_set, add P-OID with
   |                  qualifiers AP-Q to user_constrained_policy_set.

RFC 9618 5.6 (replacing RFC 5280 6.1.6):
   |  If path processing succeeds, the procedure terminates, returning a
   |  success indication together with the final value of the
   |  user_constrained_policy_set, the working_public_key, the
   |  working_public_key_algorithm, and the
   |  working_public_key_parameters.
-/
def targetResult (cfg : Config) (state : State) (cert : Parsed) (policies : PolicyLevel) :
    Result :=
  ⟨inheritParameters state.publicKey cert.tbs.subjectPublicKeyInfo,
    userPolicies (PolicyGraph.advance state.policies policies) cfg.initialPolicies⟩

/- RFC text (verbatim):
RFC 9618 5.5 (replacing the final paragraph of RFC 5280 6.1.5):
   |  If either (1) the value of explicit_policy is greater than zero,
   |  or (2) the user_constrained_policy_set is not empty, then path
   |  processing has succeeded.
-/
def TargetOk (state : State) (cert : Parsed) (result : Result) : Prop :=
  targetExplicit state cert > 0 ∨ result.policies ≠ []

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
   If any of steps (a), (b), (c), or (f) fails, the procedure
   terminates, returning a failure indication and an appropriate reason.

   If i is not equal to n, continue by performing the preparatory steps

RFC 5280 6.1.4:
   If (a), (k), (l), (n), and (o) have completed successfully, increment
   i and perform the basic certificate processing specified in Section
   6.1.3.

RFC 9618 5.5 (replacing the final paragraph of RFC 5280 6.1.5):
   |  If either (1) the value of explicit_policy is greater than zero,
   |  or (2) the user_constrained_policy_set is not empty, then path
   |  processing has succeeded.
-/
/-- The RFC relation. It has one constructor for the target and one for
an intermediate. The successful premises name the normative conditions. -/
inductive Processes (cfg : Config) (time : DateTime) : State → Candidate → Result → Prop
  | target {state cert} :
      BasicOk cfg time state cert true (certificatePolicies cfg state cert true) →
      TargetOk state cert (targetResult cfg state cert (certificatePolicies cfg state cert true)) →
      Processes cfg time state ⟨[], cert⟩
        (targetResult cfg state cert (certificatePolicies cfg state cert true))
  | intermediate {state cert rest target result} :
      BasicOk cfg time state cert false (certificatePolicies cfg state cert false) →
      IntermediateOk cfg state cert →
      Processes cfg time (nextState cfg state cert (certificatePolicies cfg state cert false))
        ⟨rest, target⟩ result →
      Processes cfg time state ⟨cert :: rest, target⟩ result

/- RFC text (verbatim):
RFC 5280 6.1:
   This text describes an algorithm for X.509 path processing.  A
   conforming implementation MUST include an X.509 path processing
   procedure that is functionally equivalent to the external behavior of
   this algorithm.  However, support for some of the certificate
   extensions processed in this algorithm are OPTIONAL for compliant
   implementations.  Clients that do not support these extensions MAY
   omit the corresponding steps in the path validation algorithm.

RFC 5280 6.1:
   A certificate MUST NOT appear more than once in a prospective
   certification path.

RFC 9618 5.6 (replacing RFC 5280 6.1.6):
   |  If path processing succeeds, the procedure terminates, returning a
   |  success indication together with the final value of the
   |  user_constrained_policy_set, the working_public_key, the
   |  working_public_key_algorithm, and the
   |  working_public_key_parameters.
-/
def Validates (cfg : Config) (anchor : TrustAnchor) (time : DateTime)
    (path : Candidate) (result : Result) : Prop :=
  InputsOk anchor time path ∧
    Processes cfg time (initialState cfg anchor path) path result

/- RFC text (verbatim):
RFC 5280 6.1.3:
   If any of steps (a), (b), (c), or (f) fails, the procedure
   terminates, returning a failure indication and an appropriate reason.
-/
/-- Why a path failed. Section 6.1.3(a)(3) has two outcomes for a status
that is not good: `revoked` when the status source reports the certificate
revoked, and `revocation` when its status is not established (unknown).
A TLS endpoint reports them with different alerts (RFC 8446 section 6.2:
certificate_revoked and certificate_unknown). -/
inductive Failure where
  | pathInput | certificate | issuer | signature | validity | revoked | revocation
  | nameConstraints | policy | mapping | ca | pathLength | keyUsage
  /-- Not a path failure: a path validates, but its target fails the TLS
  peer's reference identity or key usage (`TlsCertificate.Authenticated`). -/
  | identity
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 6.1.3:
         (3)  At the current time, the certificate is not revoked.  This
              may be determined by obtaining the appropriate CRL
              (Section 6.3), by status information, or by out-of-band
              mechanisms.
-/
/-- Section 6.1.3(a)(3): the failure for a status that is not good. -/
def revocationFailure (profile : RevocationProfile) (time : DateTime)
    (state : State) (cert : Parsed) : Failure :=
  match profile with
  | .requireGood status =>
      if status state.anchor time state.issuer state.publicKey cert = .revoked then .revoked
      else .revocation

/- RFC text (verbatim):
RFC 5280 6.1.3:
6.1.3.  Basic Certificate Processing

   The basic path processing actions to be performed for certificate i
   (for all i in [1..n]) are listed below.

      (a)  Verify the basic certificate information.  The certificate
           MUST satisfy each of the following:

         (1)  The signature on the certificate can be verified using
              working_public_key_algorithm, the working_public_key, and
              the working_public_key_parameters.

         (2)  The certificate validity period includes the current time.

         (3)  At the current time, the certificate is not revoked.  This
              may be determined by obtaining the appropriate CRL
              (Section 6.3), by status information, or by out-of-band
              mechanisms.

         (4)  The certificate issuer name is the working_issuer_name.

RFC 5280 6.1.3:
   If any of steps (a), (b), (c), or (f) fails, the procedure
   terminates, returning a failure indication and an appropriate reason.
-/
noncomputable def checkCertificate (cfg : Config) (time : DateTime) (state : State)
    (cert : Parsed) (final : Bool) (policies : PolicyLevel) : Except Failure Unit :=
  if ¬ certificateOk cfg cert then .error .certificate
  else if ¬ issuedBy cfg state cert then .error .issuer
  else if ¬ signatureValid cfg state cert then .error .signature
  else if ¬ validAt time cert then .error .validity
  else if ¬ revocationOk cfg.revocation time state cert then
    .error (revocationFailure cfg.revocation time state cert)
  else if ¬ namesAllowed cfg state cert final then .error .nameConstraints
  else if ¬ (state.counters.explicit > 0 ∨ policies ≠ []) then .error .policy
  else .ok ()

/- RFC text (verbatim):
RFC 5280 6.1.4:
   If (a), (k), (l), (n), and (o) have completed successfully, increment
   i and perform the basic certificate processing specified in Section
   6.1.3.
-/
noncomputable def checkIntermediate (cfg : Config) (state : State) (cert : Parsed) :
    Except Failure Unit :=
  if ¬ mappingsOk cert then .error .mapping
  else if ¬ caAuthorized cfg cert then .error .ca
  else if ¬ pathLengthOk cfg state cert then .error .pathLength
  else if ¬ KeyUsageAllows cert .certificateSignature then .error .keyUsage
  else .ok ()

/- RFC text (verbatim):
RFC 5280 6.1.3:
   If any of steps (a), (b), (c), or (f) fails, the procedure
   terminates, returning a failure indication and an appropriate reason.

   If i is not equal to n, continue by performing the preparatory steps

RFC 5280 6.1.4:
   If (a), (k), (l), (n), and (o) have completed successfully, increment
   i and perform the basic certificate processing specified in Section
   6.1.3.
-/
/-- Each invocation processes one certificate. Intermediate success takes
the structurally smaller suffix; all other outcomes return immediately. -/
noncomputable def walk (cfg : Config) (time : DateTime) (target : Parsed) :
    State → List Parsed → Except Failure Result
  | state, [] => do
    let policies := certificatePolicies cfg state target true
    checkCertificate cfg time state target true policies
    let result := targetResult cfg state target policies
    if TargetOk state target result then .ok result else .error .policy
  | state, cert :: rest => do
    let policies := certificatePolicies cfg state cert false
    checkCertificate cfg time state cert false policies
    checkIntermediate cfg state cert
    walk cfg time target (nextState cfg state cert policies) rest

/- RFC text (verbatim):
RFC 5280 6.1:
   This text describes an algorithm for X.509 path processing.  A
   conforming implementation MUST include an X.509 path processing
   procedure that is functionally equivalent to the external behavior of
   this algorithm.  However, support for some of the certificate
   extensions processed in this algorithm are OPTIONAL for compliant
   implementations.  Clients that do not support these extensions MAY
   omit the corresponding steps in the path validation algorithm.
-/
noncomputable def validate (cfg : Config) (anchor : TrustAnchor) (time : DateTime)
    (path : Candidate) : Except Failure Result :=
  if InputsOk anchor time path then
    walk cfg time path.target (initialState cfg anchor path) path.intermediates
  else .error .pathInput

end
end X509Spec.Path

end

import X509Policy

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
| 6.1.3(b,c), 6.1.4(g) | Conjoin permitted subtrees and accumulate exclusions, skipping the name check only on self-issued non-target certificates | `namesAllowed`, `nextState` |
| 6.1.3(d–f) | Process asserted policies and anyPolicy, then require a live policy when explicit policy is required | `processPolicies`, `certificatePolicies`, `BasicOk` |
| 6.1.4(a,b,h–j) | Check mappings and update policy counters, counting non-self-issued intermediates | `mappingsOk`, `applyMappings`, `PolicyCounters.afterIntermediate` |
| 6.1.4(c–f) | Advance the working name, algorithm, key, and inherited parameters | `nextState`, `inheritParameters` |
| 6.1.4(k–n) | Require intermediate CA authorization, respect path length and keyCertSign | `caAuthorized`, `pathLengthOk`, `remainingPath`, `IntermediateOk` |
| 6.1.4(o), 6.1.5(f) | Refuse unsupported or unprocessable critical extensions | `certificateOk` |
| 6.1.5–6.1.6 | Wrap up explicit-policy counting and return the user policy set and target working key | `targetExplicit`, `targetResult`, `TargetOk`, `Result` |
| 6.1.3(a)(3), 6.3 | Require positive status from checked evidence, including when the evidence is external to the path algorithm | `RevocationProfile`, `revocationOk` |
-/

namespace X509Spec.Path

open Classical
noncomputable section

inductive TrustAnchor where
  | key (name : DName) (key : SubjectPublicKeyInfo)
  | certificate (certificate : Certificate)
  deriving Repr

def TrustAnchor.name : TrustAnchor → DName
  | .key name _ => name
  | .certificate cert => cert.tbsCertificate.subject

def TrustAnchor.publicKey : TrustAnchor → SubjectPublicKeyInfo
  | .key _ publicKey => publicKey
  | .certificate cert => cert.tbsCertificate.subjectPublicKeyInfo

def TrustAnchor.encoding : TrustAnchor → Option Bytes
  | .key .. => none
  | .certificate cert => some cert.der.encode

inductive RevocationStatus where
  | good
  | revoked
  | unknown
  deriving DecidableEq, Repr

/-- Status is scoped to the same time, issuer name and working public key
used for the signature. Its provider validates the CRL, OCSP response or
out-of-band status information. CRL retrieval and section 6.3 are separate. -/
abbrev StatusSource := DateTime → DName → SubjectPublicKeyInfo → Certificate → RevocationStatus

inductive RevocationProfile where
  | requireGood (status : StatusSource)
  /-- A deployment profile which omits 6.1.3(a)(3). -/
  | unchecked

/-- The signature primitive is parameterized by the algorithm identifier,
exact TBS octets, signature bits, and effective issuer key. The instantiation
chooses supported algorithms from their signature specifications. -/
abbrev SignatureVerification :=
  AlgorithmIdentifier → SubjectPublicKeyInfo → Bytes → List Bool → Prop

structure Config where
  recognition : Recognition
  nameMatching : NameMatching
  signature : SignatureVerification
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

structure Candidate where
  intermediates : List Parsed
  target : Parsed
  deriving Repr

def Candidate.certificates (path : Candidate) : List Parsed :=
  path.intermediates ++ [path.target]

def InputsOk (anchor : TrustAnchor) (time : DateTime) (path : Candidate) : Prop :=
  time.Valid ∧ (path.certificates.map Parsed.encode).Nodup ∧
    ∀ cert ∈ path.certificates, anchor.encoding ≠ some cert.encode

def extensionValues (cert : Parsed) : List ExtValue :=
  cert.contents.filterMap fun content => match content with
    | .known value => some value
    | .opaque => none

def assertedPolicies (cert : Parsed) : List Oid :=
  (extensionValues cert).flatMap fun value => match value with
    | .certificatePolicies policies => policies.map PolicyInformation.policyIdentifier
    | _ => []

def policyMappings (cert : Parsed) : List (Oid × Oid) :=
  (extensionValues cert).flatMap fun value => match value with
    | .policyMappings pairs => pairs
    | _ => []

/-- Every possible node key is an asserted policy, a mapping endpoint,
or anyPolicy. The alphabet is immutable for this validation call. -/
def Candidate.policyAlphabet (path : Candidate) : List Oid :=
  (oidAnyPolicy :: path.certificates.flatMap fun cert =>
    assertedPolicies cert ++ (policyMappings cert).flatMap fun (issuer, subject) =>
      [issuer, subject]).eraseDups

structure PolicyCounters where
  explicit : Nat
  mapping : Nat
  any : Nat
  deriving DecidableEq, Repr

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
  deriving Repr

def initialState (cfg : Config) (anchor : TrustAnchor) (path : Candidate) : State :=
  let length := path.certificates.length
  let initial := fun inhibit : Bool => if inhibit then 0 else length + 1
  ⟨anchor.name, anchor.publicKey, [], length,
    ⟨initial cfg.requireExplicitPolicy, initial cfg.inhibitMapping,
      initial cfg.inhibitAnyPolicy⟩, path.policyAlphabet, [rootPolicy]⟩

def validAt (time : DateTime) (cert : Parsed) : Prop :=
  cert.InValidityPeriod time

def issuedBy (cfg : Config) (state : State) (cert : Parsed) : Prop :=
  DnMatch cfg.nameMatching cert.tbs.issuer state.issuer

def signatureValid (cfg : Config) (state : State) (cert : Parsed) : Prop :=
  cert.cert.signatureAlgorithm.der.encode = cert.tbs.signature.der.encode ∧
    cfg.signature cert.cert.signatureAlgorithm state.publicKey cert.tbs.der.encode
      cert.cert.signatureValue

def revocationOk (profile : RevocationProfile) (time : DateTime)
    (state : State) (cert : Parsed) : Prop :=
  match profile with
  | .requireGood status => status time state.issuer state.publicKey cert.cert = .good
  | .unchecked => True

def initialNamesAllow (cfg : Config) (cert : Parsed) : Prop :=
  let r := cfg.recognition
  let m := cfg.nameMatching
  (∀ g, cert.ConstrainedName g → ∀ subtrees,
    cfg.permitted (r.ConstraintForm g) = some subtrees →
      (∃ subtree ∈ subtrees, subtree.base.form = r.ConstraintForm g ∧ r.InSubtree m g subtree)) ∧
  (∀ form subtrees, cfg.permitted form = some subtrees →
    ¬ SubtreesMustReject r m true (some subtrees) none cert) ∧
  ¬ SubtreesMustReject r m true none (some cfg.excluded) cert

/-- Intersect permitted sets by checking each CA's contribution
independently. This retains empty intersections and avoids materializing
new subtrees. The same conjunction implements the union of exclusions. -/
def namesAllowed (cfg : Config) (state : State) (cert : Parsed) (final : Bool) : Prop :=
  (cert.SelfIssued cfg.nameMatching ∧ final = false) ∨
    (initialNamesAllow cfg cert ∧
      ∀ ca ∈ state.previous, NameConstraintsAllow cfg.recognition cfg.nameMatching ca cert final)

def certificateOk (cfg : Config) (cert : Parsed) : Prop :=
  cert.Valid cfg.recognition ∧
    (cert.extensions.map Extension.extnID).Nodup ∧
    (∀ rule, ¬ cert.Must cfg.recognition rule)

def certificatePolicies (cfg : Config) (state : State) (cert : Parsed) (final : Bool) :
    PolicyLevel :=
  let allowed := state.counters.any > 0 ∨ (final = false ∧ cert.SelfIssued cfg.nameMatching)
  processPolicies state.alphabet (PolicyGraph.frontier state.policies) (assertedPolicies cert)
    (if allowed then true else false)

def BasicOk (cfg : Config) (time : DateTime) (state : State) (cert : Parsed)
    (final : Bool) (policies : PolicyLevel) : Prop :=
  certificateOk cfg cert ∧ issuedBy cfg state cert ∧ signatureValid cfg state cert ∧
    validAt time cert ∧ revocationOk cfg.revocation time state cert ∧
    namesAllowed cfg state cert final ∧ (state.counters.explicit > 0 ∨ policies ≠ [])

def inheritParameters (working next : SubjectPublicKeyInfo) : SubjectPublicKeyInfo :=
  let params := next.algorithm.parameters
  let params :=
    if params.isNone ∨ ∃ p, params = some p ∧ p.encode = (Der.prim (tU 5) []).encode then
      if next.algorithm.algorithm = working.algorithm.algorithm then working.algorithm.parameters
      else none
    else params
  { next with algorithm := { next.algorithm with parameters := params } }

def mappingsOk (cert : Parsed) : Prop :=
  ∀ pair ∈ policyMappings cert, pair.1 ≠ oidAnyPolicy ∧ pair.2 ≠ oidAnyPolicy

def caAuthorized (cfg : Config) (cert : Parsed) : Prop :=
  (cert.tbs.version = 2 ∧ cert.isCA) ∨
    ((cert.tbs.version = 0 ∨ cert.tbs.version = 1) ∧ cfg.legacyCA cert.cert)

def pathLengthOk (cfg : Config) (state : State) (cert : Parsed) : Prop :=
  cert.SelfIssued cfg.nameMatching ∨ state.remaining > 0

def IntermediateOk (cfg : Config) (state : State) (cert : Parsed) : Prop :=
  mappingsOk cert ∧ caAuthorized cfg cert ∧ pathLengthOk cfg state cert ∧
    KeyUsageAllows cert .certificateSignature

def remainingPath (cfg : Config) (state : State) (cert : Parsed) : Nat :=
  let remaining := if cert.SelfIssued cfg.nameMatching then state.remaining else state.remaining - 1
  (extensionValues cert).foldl (fun limit value => match value with
    | .basicConstraints _ (some length) => min limit length
    | _ => limit) remaining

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

def nextState (cfg : Config) (state : State) (cert : Parsed) (policies : PolicyLevel) : State :=
  ⟨cert.tbs.subject, inheritParameters state.publicKey cert.tbs.subjectPublicKeyInfo,
    cert :: state.previous, remainingPath cfg state cert,
    state.counters.afterIntermediate cfg cert, state.alphabet,
    PolicyGraph.advance state.policies (applyMappings state.alphabet policies (policyMappings cert)
      (state.counters.mapping > 0))⟩

structure Result where
  publicKey : SubjectPublicKeyInfo
  policies : List Oid
  deriving Repr

def targetExplicit (state : State) (cert : Parsed) : Nat :=
  if ∃ mapping, cert.HasV (.policyConstraints (some 0) mapping) then 0
  else state.counters.explicit - 1

def targetResult (cfg : Config) (state : State) (cert : Parsed) (policies : PolicyLevel) :
    Result :=
  ⟨inheritParameters state.publicKey cert.tbs.subjectPublicKeyInfo,
    userPolicies (PolicyGraph.advance state.policies policies) cfg.initialPolicies⟩

def TargetOk (state : State) (cert : Parsed) (result : Result) : Prop :=
  targetExplicit state cert > 0 ∨ result.policies ≠ []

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

def Validates (cfg : Config) (anchor : TrustAnchor) (time : DateTime)
    (path : Candidate) (result : Result) : Prop :=
  InputsOk anchor time path ∧
    Processes cfg time (initialState cfg anchor path) path result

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

/-- Section 6.1.3(a)(3): the failure for a status that is not good. -/
def revocationFailure (profile : RevocationProfile) (time : DateTime)
    (state : State) (cert : Parsed) : Failure :=
  match profile with
  | .requireGood status =>
      if status time state.issuer state.publicKey cert.cert = .revoked then .revoked
      else .revocation
  | .unchecked => .revocation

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

noncomputable def checkIntermediate (cfg : Config) (state : State) (cert : Parsed) :
    Except Failure Unit :=
  if ¬ mappingsOk cert then .error .mapping
  else if ¬ caAuthorized cfg cert then .error .ca
  else if ¬ pathLengthOk cfg state cert then .error .pathLength
  else if ¬ KeyUsageAllows cert .certificateSignature then .error .keyUsage
  else .ok ()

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

noncomputable def validate (cfg : Config) (anchor : TrustAnchor) (time : DateTime)
    (path : Candidate) : Except Failure Result :=
  if InputsOk anchor time path then
    walk cfg time path.target (initialState cfg anchor path) path.intermediates
  else .error .pathInput

end
end X509Spec.Path

module

public import Std
public import AAuth.Identifiers

@[expose] public section

namespace AAuth

/-- Interned parsed identifiers. Equality is identity within the indicated field's namespace. -/
abbrev Name := UInt64
abbrev Time := UInt64

/-- The exact characters of a wire value. -/
abbrev Text := Identifiers.Text

structure Formats where
  Json : Type
  /-- An envelope representation that preserves exact signed JWT identity. -/
  Jose : Type
  Signature : Type
  Bytes : Type
  Scope : Type

inductive Algorithm where
  | ed25519 | es256 | other (registered : Name) | prohibited
  deriving DecidableEq, Repr

/-- The identifiers §§11.3.1 and 11.5.1 name as never usable: "none", the
    polymorphic "EdDSA", and the symmetric "HS256", "HS384" and "HS512". -/
def refusedAlgorithmNames : List Text :=
  [['n', 'o', 'n', 'e'], ['E', 'd', 'D', 'S', 'A'], ['H', 'S', '2', '5', '6'],
    ['H', 'S', '3', '8', '4'], ['H', 'S', '5', '1', '2']]

/-- §11.3.1 Algorithm Determination, from the `alg` member as written.
    "The alg member MUST be present and MUST be a fully-specified identifier
    ... A verifier MUST reject a key whose alg is absent." "The polymorphic
    EdDSA identifier MUST NOT be used." "none, any algorithm whose JOSE
    Implementation Requirement is Prohibited, and symmetric algorithms (the
    oct key type and the HS256, HS384, and HS512 identifiers) MUST NOT be
    used." `joseProhibited` reads the JOSE Implementation Requirements column
    of the IANA "JSON Web Signature and Encryption Algorithms" registry and
    `registered` interns any other registered identifier. -/
def Algorithm.ofJose (joseProhibited : Text → Bool) (registered : Text → Name) :
    Option Text → Algorithm
  | none => .prohibited
  | some name =>
    if name = ['E', 'd', '2', '5', '5', '1', '9'] then .ed25519
    else if name = ['E', 'S', '2', '5', '6'] then .es256
    else if name ∈ refusedAlgorithmNames ∨ joseProhibited name = true then .prohibited
    else .other (registered name)

/-- The members of a JWK that decide its algorithm (RFC 7517 §§4.1 and 4.4,
    RFC 7518 §6.2.1.1, RFC 8037 §2). -/
structure Jwk where
  alg : Option Text
  kty : Text
  crv : Option Text
  deriving DecidableEq, Repr

/-- §11.3.1: "A verifier MUST reject a key whose kty or, where present, crv
    disagrees with its alg." Ed25519 is an OKP key on curve Ed25519 (RFC 8037
    §3.1, RFC 9864 §2.2) and ES256 an EC key on P-256 (RFC 7518 §3.4). The
    symmetric key type `oct` agrees with no usable algorithm. For another
    registered algorithm `otherAgrees` gives its registration's key type. -/
def Jwk.agrees (otherAgrees : Jwk → Bool) (key : Jwk) : Bool :=
  if key.alg = some ['E', 'd', '2', '5', '5', '1', '9'] then
    key.kty = ['O', 'K', 'P'] ∧ (key.crv = none ∨ key.crv = some ['E', 'd', '2', '5', '5', '1', '9'])
  else if key.alg = some ['E', 'S', '2', '5', '6'] then
    key.kty = ['E', 'C'] ∧ (key.crv = none ∨ key.crv = some ['P', '-', '2', '5', '6'])
  else key.kty ≠ ['o', 'c', 't'] ∧ otherAgrees key = true

inductive Metadata where
  | agent | person | resource | access
  deriving DecidableEq, Repr

inductive TokenKind where
  | agent | person | resource | auth
  deriving DecidableEq, Repr

structure Key where
  id : Name
  algorithm : Algorithm
  deriving DecidableEq, Repr

structure Common where
  typ : TokenKind
  dwk : Metadata
  alg : Algorithm
  kid : Name
  iss : Name
  jti : Name
  iat : Time
  exp : Time
  deriving DecidableEq, Repr

structure Identity where
  ps : Name
  sub : Name
  mission : Option Name := none
  tenant : Option Name := none
  deriving DecidableEq, Repr

structure Subject where
  issuer : Name
  sub : Name
  deriving DecidableEq, Repr

def Identity.subject (identity : Identity) : Subject := ⟨identity.ps, identity.sub⟩

structure TokenRef where
  issuer : Name
  jti : Name
  deriving DecidableEq, Repr

def Common.ref (c : Common) : TokenRef := ⟨c.iss, c.jti⟩

structure Bound where
  aud : Name
  key : Key
  identity : Identity
  deriving DecidableEq, Repr

structure R3Ref where
  uri : Name
  digest : Name
  deriving DecidableEq, Repr

structure Operation where
  vocabulary : Name
  id : Name
  deriving DecidableEq, Repr

structure OperationSet where
  vocabulary : Name
  operations : List Name
  deriving DecidableEq, Repr

def OperationSet.matches (s : OperationSet) (op : Operation) : Prop :=
  op.vocabulary = s.vocabulary ∧ op.id ∈ s.operations

instance (s : OperationSet) (op : Operation) : Decidable (s.matches op) := by
  unfold OperationSet.matches
  infer_instance

structure Grant where
  reference : R3Ref
  granted : OperationSet
  perCall : Option OperationSet
  deriving DecidableEq, Repr

structure AgentClaims where
  common : Common
  sub : Name
  key : Key
  ps : Option Name := none

structure PersonClaims where
  common : Common
  bound : Bound

structure ResourceClaims (f : Formats) where
  common : Common
  aud : Name
  identity : Identity
  presentedJti : Name
  agentJkt : Name
  scope : Option f.Scope
  account : Option Name
  loginHint : Option Name
  r3 : Option R3Ref

structure AuthClaims (f : Formats) where
  common : Common
  bound : Bound
  scope : Option f.Scope
  account : Option Name
  grant : Option Grant

inductive Claims (f : Formats) where
  | agent (claims : AgentClaims)
  | person (claims : PersonClaims)
  | resource (claims : ResourceClaims f)
  | auth (claims : AuthClaims f)

def Claims.common : Claims f → Common
  | .agent c => c.common
  | .person c => c.common
  | .resource c => c.common
  | .auth c => c.common

structure Jwt (f : Formats) where
  claims : Claims f
  jose : f.Jose

/-- A signed body is parsed once. The HTTP adapter authenticates these same parsed
    components, including the signature-key label and original body where required. -/
inductive Component where
  | method | authority | path | signatureKey | contentDigest | contentType | query
  | extra (name : Name)
  deriving DecidableEq, Repr

inductive Method where
  | get | post | other (name : Name)
  deriving DecidableEq, Repr

structure Target where
  authority : Name
  path : Name
  deriving DecidableEq, Repr

inductive SignatureKey (f : Formats) where
  | jwt (token : Jwt f)
  | server (id : Name) (dwk : Metadata) (kid : Name)
  | unsupported (scheme : Name)

structure SignatureInput (f : Formats) where
  created : Time
  covered : List Component
  key : SignatureKey f
  keyid : Option Name
  signature : f.Signature
  expires : Option Time := none

inductive Delivery where
  | retry401 | hold202
  deriving DecidableEq, Repr

structure Call (f : Formats) where
  operation : Operation
  parameters : f.Json

inductive Description (f : Formats) where
  | class (operations : OperationSet)
  | proposal (call : Call f)
  | release (call : Call f) (summary : f.Json)

structure Document (f : Formats) where
  reference : R3Ref
  bytes : f.Bytes
  description : Description f

structure Proposal (f : Formats) where
  reference : R3Ref
  bytes : f.Bytes
  call : Call f

def Proposal.toDocument (proposal : Proposal f) : Document f :=
  ⟨proposal.reference, proposal.bytes, .proposal proposal.call⟩

structure Issue (f : Formats) where
  challenge : Jwt f
  presented : Jwt f
  justification : Option f.Json := none
  loginHint : Option Name := none

structure Revocation where
  jti : Name
  exp : Time
  deriving DecidableEq, Repr

inductive Body (f : Formats) where
  | authorize (scope : Option f.Scope) (account : Option Name)
  | authorizeOperations (operations : OperationSet) (scope : Option f.Scope) (account : Option Name)
  | invoke (call : Call f)
  | resourcePoll (pending : Name)
  | fetch (uri : Name)
  | issue (request : Issue f)
  | personPoll (pending : Name)
  | revoke (notice : Revocation)

structure Request (f : Formats) where
  method : Method
  target : Target
  query : Option Name := none
  rawBody : Option f.Bytes := none
  signature : Option (SignatureInput f)
  body : Body f

inductive Error where
  | invalidSignature | invalidInput | unsupportedScheme | invalidKey
  | unsupportedAlgorithm | invalidJwt | expiredJwt | clockSkew | revokedJwt
  | wrongAudience | wrongKey | invalidResourceToken | expiredResourceToken | invalidPresentedToken
  | expiredPresentedToken | revokedResourceToken | revokedAgentToken
  | invalidDocument | missingGrant | badParameters
  | personTokenRequired | denied | gone | pendingExpired | capacity | unsupportedIssuer
  deriving DecidableEq, Repr

inductive Decision where
  | approve | deny
  deriving DecidableEq, Repr

structure Limits where
  entries : Nat
  operations : Nat
  components : Nat
  window : Nat := 60
  pendingTTL : Nat := 300
  resultTTL : Nat := 60
  retryAfter : Nat := 0

structure Profile where
  limits : Limits
  personServer : Name
  resource : Name
  agentProvider : Name
  authEndpoint : Target
  authorizationEndpoint : Target
  revokeEndpoint : Target
  personRevokeEndpoint : Option Target := none
  additional : List Component := []
  classReference : Option R3Ref := none
  /-- A permissive draft receiver may omit revocation entirely. This machine models receipt. -/
  revokeSkew : Nat := 0

/-- Adapters supply parsed-value and cryptographic predicates. A yes decision for JWT
    authentication binds all claims to the envelope; a yes decision for HTTP binds the
    signature to the chosen key, covered components and physical HTTP message.
    A document adapter validates the served bytes against the digest and parsed document.
    The parameter comparison covers both direct JSON values and digest-valued fields.
    `AAuth.Wire` states what each of these means on the wire, in the terms of the JOSE
    and HTTP Message Signatures protocol specifications. -/
structure Interface (f : Formats) where
  /-- The exact characters an interned identifier stands for. Identifier grammar
      (§§5.2, 11.1.1) is checked on these characters. -/
  text : Name → Text
  /-- The algorithm-determining members of a key's JWK, as received. -/
  jwk : Key → Jwk
  /-- The JOSE Implementation Requirements column: whether an identifier is "Prohibited". -/
  joseProhibited : Text → Bool
  /-- The interned name of a registered algorithm identifier other than Ed25519 and ES256. -/
  registeredAlgorithm : Text → Name
  /-- Whether the JWK of a registered algorithm other than Ed25519 and ES256 has the key
      type and curve its registration requires. -/
  otherAgrees : Jwk → Bool
  /-- The JWK is structurally valid and decodes to a public key of its algorithm
      (§§7.1.4, 9.4.3: "Reject missing cnf.jwk, kty, or type-specific members"). -/
  decodes : Key → Prop
  decodesOK : ∀ k, Decidable (decodes k)
  supports : Algorithm → Prop
  supportsAlgorithm : ∀ a, Decidable (supports a)
  authenticJwt : Jwt f → Prop
  jwtOK : ∀ j, Decidable (authenticJwt j)
  joseEq : DecidableEq f.Jose
  authenticHttp : Key → Request f → Prop
  httpOK : ∀ k r, Decidable (authenticHttp k r)
  authenticBody : Request f → Prop
  bodyOK : ∀ r, Decidable (authenticBody r)
  actorKey : Name → Metadata → Name → Option Key
  thumbprint : Key → Name
  signedResource : ResourceClaims f → f.Jose
  signedAuth : AuthClaims f → f.Jose
  loadDocument : R3Ref → Option (Document f)
  createProposal : Call f → Option (Document f)
  chooseDelivery : Call f → Delivery := fun _ => .hold202
  validDocument : Document f → Prop
  documentOK : ∀ d, Decidable (validDocument d)
  sameParameters : Call f → Call f → Prop
  parametersOK : ∀ a b, Decidable (sameParameters a b)
  scopeAllows : f.Scope → Operation → Prop
  scopeOK : ∀ s op, Decidable (scopeAllows s op)
  authorizeScope : Issue f → f.Scope → Decision := fun _ _ => .deny
  consent : Issue f → Document f → Decision
  classGrant : OperationSet → Grant
  execute : Call f → Name

structure Stamp where
  now : Time
  jti : Name := 0
  kid : Name := 0
  pending : Name := 0

def permittedAlgorithm : Algorithm → Prop
  | .prohibited => False
  | _ => True

instance (a : Algorithm) : Decidable (permittedAlgorithm a) := by
  cases a <;> unfold permittedAlgorithm <;> infer_instance

/-- §11.5.2 step 4: "Verify iss is a valid server identifier Section 11.1.1." -/
def Interface.validIssuer (api : Interface f) (issuer : Name) : Prop :=
  Identifiers.serverIdentifier (api.text issuer) = true

def Interface.issuerOK (api : Interface f) (issuer : Name) : Decidable (api.validIssuer issuer) := by
  unfold Interface.validIssuer
  infer_instance

/-- §5.2: an agent identifier is `aauth:local@domain` in the domain of the agent
    provider that issued the agent token. -/
def Interface.validAgent (api : Interface f) (provider agent : Name) : Prop :=
  Identifiers.agentOfProvider (api.text provider) (api.text agent) = true

def Interface.agentOK (api : Interface f) (provider agent : Name) :
    Decidable (api.validAgent provider agent) := by
  unfold Interface.validAgent
  infer_instance

/-- §§5.2 and 11.1.1: "Implementations MUST perform exact string comparison" on agent
    and server identifiers. The machines compare interned names, so two names are equal
    exactly when their characters are. -/
def Interface.ExactComparison (api : Interface f) : Prop :=
  ∀ a b : Name, api.text a = api.text b → a = b

theorem Interface.exact_comparison (api : Interface f) (exact : api.ExactComparison)
    (a b : Name) : a = b ↔ api.text a = api.text b :=
  ⟨fun same => same ▸ rfl, exact a b⟩

/-- The algorithm §11.3.1 determines for a key from its JWK `alg` member. -/
def Interface.keyAlgorithm (api : Interface f) (key : Key) : Algorithm :=
  Algorithm.ofJose api.joseProhibited api.registeredAlgorithm (api.jwk key).alg

/-- A key AAuth conveys or references is usable (§§11.3.1, 11.5.1): its algorithm is the
    one its `alg` member determines, that algorithm is present, fully specified and not
    refused, its `kty` and `crv` agree with it, and the JWK decodes to a public key. -/
def Interface.jwkOK (api : Interface f) (key : Key) : Prop :=
  key.algorithm = api.keyAlgorithm key ∧ permittedAlgorithm key.algorithm ∧
    (api.jwk key).agrees api.otherAgrees = true ∧ api.decodes key

def Interface.keyOK (api : Interface f) (key : Key) : Decidable (api.jwkOK key) := by
  unfold Interface.jwkOK
  haveI := api.decodesOK key
  infer_instance

/-- Every identifier §§11.3.1 and 11.5.1 name as unusable is refused, whatever the
    registry and interning the adapter supplies; so is an absent `alg`. -/
theorem refused_algorithm_not_permitted (joseProhibited : Text → Bool) (registered : Text → Name)
    (name : Text) (refused : name ∈ refusedAlgorithmNames) :
    ¬ permittedAlgorithm (Algorithm.ofJose joseProhibited registered (some name)) := by
  simp only [refusedAlgorithmNames, List.mem_cons, List.not_mem_nil, or_false] at refused
  rcases refused with rfl | rfl | rfl | rfl | rfl <;>
    simp [Algorithm.ofJose, refusedAlgorithmNames, permittedAlgorithm]

theorem absent_algorithm_not_permitted (joseProhibited : Text → Bool) (registered : Text → Name) :
    ¬ permittedAlgorithm (Algorithm.ofJose joseProhibited registered none) := by
  simp [Algorithm.ofJose, permittedAlgorithm]

theorem prohibited_algorithm_not_permitted (joseProhibited : Text → Bool)
    (registered : Text → Name) (name : Text) (prohibited : joseProhibited name = true) :
    ¬ permittedAlgorithm (Algorithm.ofJose joseProhibited registered (some name)) ∨
      name = ['E', 'd', '2', '5', '5', '1', '9'] ∨ name = ['E', 'S', '2', '5', '6'] := by
  by_cases ed : name = ['E', 'd', '2', '5', '5', '1', '9']
  · exact .inr (.inl ed)
  · by_cases es : name = ['E', 'S', '2', '5', '6']
    · exact .inr (.inr es)
    · exact .inl (by simp [Algorithm.ofJose, ed, es, prohibited, permittedAlgorithm])

def jwtShape (kind : TokenKind) (metadata : Metadata) (c : Common) : Prop :=
  c.typ = kind ∧ c.dwk = metadata ∧ permittedAlgorithm c.alg

def lifetime (limit : Nat) (c : Common) : Prop :=
  c.exp.toNat ≤ c.iat.toNat + limit

def future (now exp : Time) : Prop := now.toNat < exp.toNat

def validateJwtClaims (api : Interface f) (kind : TokenKind)
    (metadata : Metadata) (token : Jwt f) : Except Error Unit :=
  let c := token.claims.common
  if c.typ ≠ kind ∨ c.dwk ≠ metadata ∨ ¬ permittedAlgorithm c.alg then
    .error .invalidJwt
  else if !(api.issuerOK c.iss).decide || !(api.jwtOK token).decide then .error .invalidJwt
  else if (kind = .person ∨ kind = .auth) ∧ ¬ (c.exp.toNat ≤ c.iat.toNat + 3600) then
    .error .invalidJwt
  else .ok ()

def validateExpiry (now exp : Time) : Except Error Unit :=
  if now.toNat < exp.toNat then .ok () else .error .expiredJwt

def validateJwt (api : Interface f) (now : Time) (kind : TokenKind)
    (metadata : Metadata) (token : Jwt f) : Except Error Unit := do
  validateJwtClaims api kind metadata token
  validateExpiry now token.claims.common.exp

def validateBinding (api : Interface f) (aud : Name) (key : Key) (b : Bound) :
    Except Error Unit := do
  if b.aud ≠ aud then throw .wrongAudience
  if !(api.keyOK b.key).decide then throw .invalidKey
  if b.key ≠ key then throw .wrongKey
  return ()

inductive Presented (f : Formats) where
  | person (value : PersonClaims)
  | auth (value : AuthClaims f)

def Presented.common : Presented f → Common
  | .person c => c.common
  | .auth c => c.common

def Presented.bound : Presented f → Bound
  | .person c => c.bound
  | .auth c => c.bound

/-- Protocol §6.7.2 distinguishes expiry alone from an invalid presented token. -/
def validateBoundJwt (api : Interface f) (now : Time) (aud : Name) (key : Key)
    (kind : TokenKind) (token : Jwt f) (bound : Bound) : Except Error Unit := do
  validateJwtClaims api kind .person token
  validateBinding api aud key bound
  let common := token.claims.common
  if common.iss ≠ bound.identity.ps then throw .invalidJwt
  validateExpiry now common.exp

def validatePresented (api : Interface f) (now : Time) (aud : Name) (key : Key)
    (token : Jwt f) : Except Error (Presented f) := do
  match token.claims with
  | .person c =>
    validateBoundJwt api now aud key .person token c.bound
    return .person c
  | .auth c =>
    validateBoundJwt api now aud key .auth token c.bound
    return .auth c
  | _ => throw .invalidJwt

def requiredComponents : List Component := [.method, .authority, .path, .signatureKey]

inductive BodyCoverage where
  | optional | mandatory
  deriving DecidableEq

def covers (actual required : List Component) : Prop :=
  required.all actual.contains = true

instance (actual required : List Component) : Decidable (covers actual required) := by
  unfold covers
  infer_instance

/-- Stops after the first element beyond the limit, also for rejected input. -/
def listFits : Nat → List α → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, _ :: tail => listFits n tail

theorem list_fits_exact (n : Nat) (xs : List α) :
    listFits n xs = true ↔ xs.length ≤ n := by
  induction xs generalizing n with
  | nil => simp [listFits]
  | cons x xs ih =>
    cases n with
    | zero => simp [listFits]
    | succ n => simp [listFits, ih, Nat.succ_le_succ_iff]

def validateHttpProof (p : Profile) (api : Interface f) (now : Time) (r : Request f)
    (key : Key) (s : SignatureInput f) : Except Error Unit := do
  if s.created.toNat + p.limits.window < now.toNat then throw .invalidSignature
  if now.toNat + p.limits.window < s.created.toNat then throw .clockSkew
  if let some expiry := s.expires then
    if expiry.toNat < now.toNat then throw .invalidSignature
  if let some id := s.keyid then
    if id ≠ key.id then throw .invalidKey
  if !(decide (permittedAlgorithm key.algorithm)) || !(api.supportsAlgorithm key.algorithm).decide then
    throw .unsupportedAlgorithm
  if !(api.keyOK key).decide then throw .invalidKey
  if !(api.httpOK key r).decide then throw .invalidSignature
  return ()

def validateHttpBody (api : Interface f) (r : Request f) : Except Error Unit :=
  if (api.bodyOK r).decide then .ok () else .error .invalidSignature

def httpRequiredComponents (extra : List Component) (bodyCoverage : BodyCoverage) :
    List Component :=
  requiredComponents ++ extra ++
    (if bodyCoverage = .mandatory then [.contentDigest, .contentType] else [])

def validateHttp (p : Profile) (api : Interface f) (now : Time) (r : Request f)
    (key : Key) (extra : List Component) (bodyCoverage : BodyCoverage) : Except Error Unit := do
  let some s := r.signature | throw .invalidSignature
  if !listFits p.limits.components s.covered then throw .invalidInput
  if !listFits p.limits.components extra then throw .invalidInput
  if ¬ covers s.covered (httpRequiredComponents extra bodyCoverage) then throw .invalidInput
  validateHttpProof p api now r key s
  if bodyCoverage == .mandatory || s.covered.contains .contentDigest then
    validateHttpBody api r
  else return ()

def jwtKey (req : Request f) : Except Error (Jwt f) := do
  let some s := req.signature | throw .invalidSignature
  let .jwt token := s.key | throw .unsupportedScheme
  return token

def checkServer (p : Profile) (api : Interface f) (now : Time) (req : Request f)
    (metadata : Metadata) (bodyCoverage : BodyCoverage) : Except Error Name := do
  let some s := req.signature | throw .invalidSignature
  let .server id dwk kid := s.key | throw .unsupportedScheme
  if dwk ≠ metadata then throw .unsupportedIssuer
  let some key := api.actorKey id dwk kid | throw .unsupportedIssuer
  validateHttp p api now req key [] bodyCoverage
  return id

def expiresAt (issued : Time) (seconds : Nat) : Time :=
  UInt64.ofNat (min (issued.toNat + seconds) (2 ^ 64 - 1))

def stamped (stamp : Stamp) (kind : TokenKind) (metadata : Metadata)
    (issuer : Name) (exp : Time) : Common :=
  ⟨kind, metadata, .ed25519, stamp.kid, issuer, stamp.jti, stamp.now, exp⟩

def setBound (p : Profile) (ops : OperationSet) : Prop :=
  ops.operations.length ≤ p.limits.operations

instance (p : Profile) (ops : OperationSet) : Decidable (setBound p ops) :=
  decidable_of_iff (listFits p.limits.operations ops.operations = true) (list_fits_exact _ _)

def grantBound (p : Profile) (g : Grant) : Prop :=
  setBound p g.granted ∧ (g.perCall.map (fun s => decide (setBound p s))).getD true = true

instance (p : Profile) (g : Grant) : Decidable (grantBound p g) := by
  unfold grantBound
  infer_instance

def approvedOperation (g : Grant) (op : Operation) : Prop := g.granted.matches op
def perCallOperation (g : Grant) (op : Operation) : Prop :=
  (g.perCall.map (fun s => decide (s.matches op))).getD false = true

instance (g : Grant) (op : Operation) : Decidable (approvedOperation g op) := by
  unfold approvedOperation
  infer_instance

instance (g : Grant) (op : Operation) : Decidable (perCallOperation g op) := by
  unfold perCallOperation
  infer_instance

def narrows (granted source : OperationSet) : Bool :=
  granted.vocabulary == source.vocabulary && granted.operations.all source.operations.contains

end AAuth

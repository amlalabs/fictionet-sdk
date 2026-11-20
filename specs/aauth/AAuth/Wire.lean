module

public import AAuth.Machines
public import JoseProtoSpec
public import SignatureBase.Verification

@[expose] public section

/-! What the typed verification inputs of `Interface` mean on the wire.

The machines decide on parsed values. This file ties each cryptographic and
parsing predicate they rely on to the protocol specifications: JWS, JWT, JWK
and the JWK thumbprint in `JoseProtoSpec` (RFC 7515, 7517, 7519, 7638, 8037),
and HTTP Message Signatures in `SignatureBase` (RFC 9421). An adapter that
supplies an `Interface` meets draft-hardt-oauth-aauth-protocol-11 §§11.3 and
11.5 when `Realizes` holds for it. -/

namespace AAuth.Wire

open JoseProtoSpec

def octets (text : Text) : Wire.Bytes := utf8 (String.ofList text)

/-- The base as the octets a JOSE signature primitive takes. -/
def wireOctets (bytes : List UInt8) : Wire.Bytes := bytes.map fun b => Wire.byte b.toNat

/-- §11.5.1 `typ`: "The token type, aa-<type>+jwt." -/
def typName : TokenKind → String
  | .agent => "aa-agent+jwt"
  | .person => "aa-person+jwt"
  | .resource => "aa-resource+jwt"
  | .auth => "aa-auth+jwt"

/-- §11.3.2: the well-known metadata document names. -/
def dwkName : Metadata → String
  | .agent => "aauth-agent.json"
  | .person => "aauth-person.json"
  | .resource => "aauth-resource.json"
  | .access => "aauth-access.json"

/-- The JOSE side of the wire. -/
structure Jose (f : Formats) where
  /-- The compact serialization an envelope holds. -/
  compact : f.Jose → Wire.Bytes
  /-- Unpadded base64url decoding and encoding (RFC 7515 §2). -/
  decode64 : Wire.Bytes → Wire.Bytes → Prop
  encode64 : Wire.Bytes → Wire.Bytes
  /-- A complete UTF-8 JSON object and its members as written (RFC 7515
      §5.2 step 3, RFC 7519 §7.2 step 10). -/
  protectedObject : Wire.Bytes → Object → Prop
  claimsObject : Wire.Bytes → Object → Prop
  /-- §11.5.2 step 2: the issuer's key from `{iss}/.well-known/{dwk}`,
      located by `kid`. -/
  issuerKey : Name → Metadata → Name → Option Wire.Bytes
  /-- The members of a key's JWK and the public key they encode. -/
  jwkMembers : Key → Object
  publicKey : Key → Wire.Bytes
  /-- Signature verification under an algorithm, over the signing input. -/
  verifies : Algorithm → Wire.Bytes → Wire.Bytes → Wire.Bytes → Bool
  /-- The RFC 8032 §5.1.7 equation the verifier uses. -/
  equation : Equation
  /-- The hash of the JWK thumbprint (RFC 7638 §3.4). -/
  thumbprintHash : Wire.Bytes → Wire.Bytes

/-- §§11.5.1 and 11.5.2 on the wire for one token. The envelope is a compact
    JWS that validates under RFC 7515 §5.2 with the issuer's key; it is a
    direct JWT (RFC 7519 §7.2); its header carries the expected `typ`, the
    `kid` and a fully-specified `alg`; and its claims object has the `iss`,
    `dwk`, `jti`, `iat` and `exp` the parsed token reports. AAuth defines no
    `crit` extension, and member names are unique in both objects. -/
def JwtOnWire (api : Interface f) (wire : Jose f) (token : Jwt f) : Prop :=
  let common := token.claims.common
  ∃ key payload rawClaims members header algorithm claims,
    wire.issuerKey common.iss common.dwk common.kid = some key ∧
    CompactValidation wire.decode64 wire.protectedObject .reject
      (fun spelled => spelled = octets algorithm) (fun _ => False)
      (fun protectedHeader message signature =>
        protectedHeader = header ∧ DirectJwtContent protectedHeader ∧
          wire.verifies common.alg key message signature = true)
      (wire.compact token.jose) payload ∧
    common.alg = Algorithm.ofJose api.joseProhibited api.registeredAlgorithm (some algorithm) ∧
    lookup (utf8 "typ") header = some (.text (utf8 (typName common.typ))) ∧
    lookup (utf8 "kid") header = some (.text (octets (api.text common.kid))) ∧
    wire.claimsObject payload rawClaims ∧ resolveMembers .reject rawClaims = some members ∧
    ClaimsGrammar members claims ∧
    claims.iss = some (octets (api.text common.iss)) ∧
    claims.jti = some (octets (api.text common.jti)) ∧
    claims.iat = some (common.iat.toNat : Rat) ∧
    claims.exp = some (common.exp.toNat : Rat) ∧
    lookup (utf8 "dwk") members = some (.text (utf8 (dwkName common.dwk)))

/-- §11.3.1 and RFC 8037 §2 for an Ed25519 key: its JWK is a valid OKP key
    with unique member names, no private part, and an `alg` member that is
    exactly "Ed25519". -/
def Ed25519KeyOnWire (wire : Jose f) (key : Key) : Prop :=
  JwkValidation .reject wire.encode64 (wire.jwkMembers key) (wire.publicKey key) none ∧
    lookup (utf8 "alg") (wire.jwkMembers key) = some (.text (utf8 "Ed25519"))

/-- The JWK thumbprint (RFC 7638) a resource token carries as `agent_jkt`
    (§6.7.1), in its base64url spelling. -/
def ThumbprintOnWire (api : Interface f) (wire : Jose f) (key : Key) : Prop :=
  octets (api.text (api.thumbprint key)) =
    wire.encode64 (thumbprintDigest wire.thumbprintHash wire.encode64 (wire.publicKey key))

/-- The HTTP side of the wire. -/
structure Http (f : Formats) where
  /-- Structured Field types of the fields a signature may cover. -/
  fields : SignatureBase.StructuredFields
  /-- The received HTTP message of a parsed request. -/
  context : Request f → SignatureBase.Context
  /-- §11.3.4 step 4: the label of the Signature-Key member being verified. -/
  label : Request f → Option String

/-- The RFC 9421 §3.2 verifier AAuth §11.3.4 describes for one request and
    key. The signature is the one labelled like the Signature-Key member.
    `created` is required and is the time the parsed input reports, and the
    base components of §11.3.3.1 are covered. The key is the one conveyed by
    Signature-Key and the algorithm comes from that key: "verifiers MUST
    ignore [alg] if present" (§11.3.3.2), so an `alg` parameter names the
    key's algorithm and nothing else. -/
def verifier (wire : Jose f) (http : Http f) (key : Key) (request : Request f)
    (input : SignatureInput f) : SignatureBase.Verifier Wire.Bytes Algorithm where
  select := fun _ => http.label request
  requirements := fun received =>
    SignatureBase.aauthCreated received == some (input.created.toNat : Int) &&
      SignatureBase.covers received
        (SignatureBase.plainComponents ["@method", "@authority", "@path", "signature-key"])
  key := fun _ => some (wire.publicKey key)
  allowed := fun algorithm => decide (permittedAlgorithm algorithm)
  configured := none
  ofKey := fun _ => some key.algorithm
  registry := fun _ => some key.algorithm
  appropriate := fun _ _ => true
  httpVerify := fun algorithm base publicKey signature =>
    wire.verifies algorithm publicKey (wireOctets base) (wireOctets signature)

/-- §11.3.4 on the wire: RFC 9421 verification of the received message
    succeeds under the AAuth verifier for this key. -/
def HttpOnWire (wire : Jose f) (http : Http f) (key : Key) (request : Request f) : Prop :=
  ∃ input, request.signature = some input ∧
    SignatureBase.verifyMessage http.fields (verifier wire http key request input)
      (http.context request) = .ok ()

/-- An adapter's `Interface` says on the wire what the machines take it to
    say. -/
structure Realizes (api : Interface f) (wire : Jose f) (http : Http f) : Prop where
  /-- Ed25519 verification is RFC 8032 §5.1.7. -/
  ed25519 : ∀ key message signature,
    wire.verifies .ed25519 key message signature =
      CryptoSpec.ed25519Verify wire.equation.usesCofactor key message signature
  /-- `authenticJwt` is JWS and JWT validation of the envelope (§11.5.2). -/
  jwt : ∀ token, api.authenticJwt token → JwtOnWire api wire token
  /-- `decodes` is JWK validation of the key (§11.3.1). -/
  key : ∀ key, api.decodes key → key.algorithm = .ed25519 → Ed25519KeyOnWire wire key
  /-- `thumbprint` is the RFC 7638 thumbprint of the key. -/
  thumbprint : ∀ key, api.decodes key → ThumbprintOnWire api wire key
  /-- `authenticHttp` is RFC 9421 verification of the message (§11.3.4). -/
  http : ∀ key request, api.authenticHttp key request → HttpOnWire wire http key request
  /-- Interned names are compared as exact strings (§§5.2, 11.1.1). -/
  exact : api.ExactComparison

/-- A token the common verifier accepts is, on the wire, a JWS that validates
    under the issuer's key with an unexpired `exp`: `validateJwt` refines
    RFC 7515 §5.2 and RFC 7519 §7.2 as §11.5.2 applies them. -/
theorem validateJwt_on_wire (api : Interface f) (wire : Jose f) (http : Http f)
    (realized : Realizes api wire http) (now : Time) (kind : TokenKind) (metadata : Metadata)
    (token : Jwt f) (accepted : validateJwt api now kind metadata token = .ok ()) :
    JwtOnWire api wire token ∧ token.claims.common.typ = kind ∧
      token.claims.common.dwk = metadata ∧ api.validIssuer token.claims.common.iss ∧
      now.toNat < token.claims.common.exp.toNat := by
  have := api.issuerOK token.claims.common.iss
  have := api.jwtOK token
  by_cases typ : token.claims.common.typ = kind <;>
    by_cases dwk : token.claims.common.dwk = metadata <;>
    by_cases alg : permittedAlgorithm token.claims.common.alg <;>
    by_cases issuer : api.validIssuer token.claims.common.iss <;>
    by_cases signed : api.authenticJwt token <;>
    by_cases live : now.toNat < token.claims.common.exp.toNat <;>
    by_cases capped : kind = .person ∨ kind = .auth <;>
    by_cases short : token.claims.common.exp.toNat ≤ token.claims.common.iat.toNat + 3600 <;>
    simp_all [validateJwt, validateJwtClaims, validateExpiry, bind, Except.bind]
  all_goals exact realized.jwt token signed

/-- A request whose HTTP proof the machines accept verifies under RFC 9421
    §3.2 on the wire, with a usable key. -/
theorem validateHttpProof_on_wire (p : Profile) (api : Interface f) (wire : Jose f)
    (http : Http f) (realized : Realizes api wire http) (now : Time) (request : Request f)
    (key : Key) (input : SignatureInput f)
    (accepted : validateHttpProof p api now request key input = .ok ()) :
    HttpOnWire wire http key request ∧ api.jwkOK key := by
  unfold validateHttpProof at accepted
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at accepted
  repeat' split at accepted
  all_goals first
    | contradiction
    | (have usable : api.jwkOK key := by simp_all
       have proved : api.authenticHttp key request := by simp_all
       exact ⟨realized.http key request proved, usable⟩)

end AAuth.Wire

module

public import Jose.Facts.ProtoSpec

@[expose] public section

open Wire

namespace JoseProtoSpec

/-- The header has no `b64` member. The translated `check_header` refuses
every `b64` member, `true` included, so the payload is always the encoded
one RFC 7515 specifies; RFC 7797 §7 forbids `false` in JWTs and calls
`true` legal, so this refuses headers RFC 7797 allows. -/
def EncodedPayload (members : Object) : Prop :=
  lookup (utf8 "b64") members = none

/-- AAuth -11 §§11.3.1, 11.5.1 and 13.11 select the fully specified Ed25519
algorithm and the explicit type expected by the token's consumer. RFC 7515
§4 permits duplicate refusal. This interface supports no critical
extension, so RFC 7515 §4.1.11 makes every `crit` invalid for it. It has no
`b64` member, and no `cty`: it has no nested JWTs (RFC 7519 §7.2 step 8). -/
structure HeaderGrammar (expected : Bytes) (members : Object) : Prop where
  unique : NamesUnique members
  nonempty : expected ≠ []
  alg : lookup (utf8 "alg") members = some (.text (utf8 "Ed25519"))
  typ : lookup (utf8 "typ") members = some (.text expected)
  crit : lookup (utf8 "crit") members = none
  encoded : EncodedPayload members
  cty : lookup (utf8 "cty") members = none

def readHeader (expected : Bytes) (members : Object) : Option Bytes :=
  if (members.map Prod.fst).Nodup ∧ expected ≠ [] ∧
      lookup (utf8 "alg") members = some (.text (utf8 "Ed25519")) ∧
      lookup (utf8 "typ") members = some (.text expected) ∧
      lookup (utf8 "crit") members = none ∧
      lookup (utf8 "b64") members = none ∧
      lookup (utf8 "cty") members = none then
    some expected
  else none

theorem header_refines (admitted : HeaderGrammar expected members) :
    CompactHeader (· = utf8 "Ed25519") (fun _ => False) members :=
  ⟨admitted.unique, ⟨_, admitted.alg, rfl⟩, by simp [CriticalRecipient, admitted.crit]⟩

theorem profile_resolves_unique (unique : NamesUnique members) :
    resolveMembers .reject members = some members := by
  simpa [NamesUnique, resolveMembers] using unique

theorem claim_dates_refine (accepted : ClaimsValid uri3986 recipient now claims) :
    DateValidWithLeeway now 0 0 claims := by
  unfold ClaimsValid at accepted
  casesm* _ ∧ _
  have expiration : ∀ exp, claims.exp = some exp → now < exp := by assumption
  have notBefore : ∀ nbf, claims.nbf = some nbf → nbf ≤ now := by assumption
  exact ⟨by decide, by decide, by simpa using expiration, by simpa using notBefore⟩

/-- Witness for a valid typed Ed25519 JWS. -/
structure ValidJwsWitness (encode64 : Bytes → Bytes) (parseObject : Bytes → Option Object)
    (verify : Bytes → Bytes → Bytes → Bool) (expected pk wire : Bytes) where
  header : Bytes
  payload : Bytes
  signature : Bytes
  members : Object
  wireEq : wire = compact encode64 header payload signature
  sigLen : signature.length = 64
  parsed : parseObject header = some members
  checked : HeaderGrammar expected members
  verified : verify pk (signingInput encode64 header payload) signature = true

def ValidJws (encode64 : Bytes → Bytes) (parseObject : Bytes → Option Object)
    (verify : Bytes → Bytes → Bytes → Bool) (expected pk wire : Bytes) : Prop :=
  pk.length = 32 ∧ Nonempty (ValidJwsWitness encode64 parseObject verify expected pk wire)

/-- An accepted typed Ed25519 JWS meets the RFC compact recipient rules
with duplicate refusal, the selected key and the canonical encoding. -/
theorem validJws_refines {encode64 : Bytes → Bytes} {decode64 : Bytes → Bytes → Prop}
    {parseObject : Bytes → Option Object} {protectedObject : Bytes → Object → Prop}
    {verify : Bytes → Bytes → Bytes → Bool} {expected pk wire : Bytes}
    (noDot : ∀ raw, dot ∉ encode64 raw)
    (decodes : ∀ raw, decode64 (encode64 raw) raw)
    (parses : ∀ header members, parseObject header = some members → protectedObject header members)
    (accepted : ValidJws encode64 parseObject verify expected pk wire) :
    ∃ payload, CompactValidation decode64 protectedObject .reject
      (· = utf8 "Ed25519") (fun _ => False) .acceptViolations (fun _ message signature =>
        verify pk message signature = true) wire payload := by
  obtain ⟨w⟩ := accepted.2
  exists w.payload, encode64 w.header, encode64 w.payload, encode64 w.signature, w.header, w.signature,
    w.members, w.members
  refine ⟨noDot w.header, noDot w.payload, noDot w.signature, ?_⟩
  refine ⟨w.wireEq, decodes w.header, parses _ _ w.parsed, ?_⟩
  refine ⟨profile_resolves_unique w.checked.unique, header_refines w.checked, trivial, ?_⟩
  exact ⟨decodes w.payload, decodes w.signature, w.verified⟩

/-- Witness for a valid typed JWT. -/
structure ValidJwtWitness (encode64 : Bytes → Bytes) (parseObject : Bytes → Option Object)
    (verify : Bytes → Bytes → Bytes → Bool) (expected pk wire recipient : Bytes) (now : Rat) where
  header : Bytes
  payload : Bytes
  signature : Bytes
  protectedObject : Object
  claimObject : Object
  claims : Claims
  wireEq : wire = compact encode64 header payload signature
  sigLen : signature.length = 64
  parsed : parseObject header = some protectedObject
  checked : HeaderGrammar expected protectedObject
  direct : DirectJwtContent protectedObject
  verified : verify pk (signingInput encode64 header payload) signature = true
  parsedClaims : parseObject payload = some claimObject
  grammar : ClaimsGrammar claimObject claims
  valid : ClaimsValid Uri3986 recipient now claims

/-- The typed JWT this interface accepts. -/
def ValidJwt (encode64 : Bytes → Bytes) (parseObject : Bytes → Option Object)
    (verify : Bytes → Bytes → Bytes → Bool) (expected pk wire : Bytes)
    (recipient : Bytes) (now : Rat) : Prop :=
  pk.length = 32 ∧ Nonempty (ValidJwtWitness encode64 parseObject verify expected pk wire recipient now)

/-- An accepted typed JWT meets RFC 7519 §7.2 direct signed JWT validation
with duplicate refusal for both objects, the RFC 3986 URI grammar and no
clock leeway. Nothing about the claims is left to the caller. -/
theorem validJwt_refines {encode64 : Bytes → Bytes} {decode64 : Bytes → Bytes → Prop}
    {parseObject : Bytes → Option Object} {protectedObject claimsObject : Bytes → Object → Prop}
    {verify : Bytes → Bytes → Bytes → Bool} {expected pk wire recipient : Bytes} {now : Rat}
    (noDot : ∀ raw, dot ∉ encode64 raw)
    (decodes : ∀ raw, decode64 (encode64 raw) raw)
    (parses : ∀ header members, parseObject header = some members → protectedObject header members)
    (parsesClaims : ∀ payload members, parseObject payload = some members →
      claimsObject payload members)
    (accepted : ValidJwt encode64 parseObject verify expected pk wire recipient now) :
    ∃ claims, SignedJwtValidation decode64 protectedObject claimsObject .reject .reject
      (· = utf8 "Ed25519") (fun _ => False) .acceptViolations (fun _ message signature =>
        verify pk message signature = true) recipient now 0 0 wire claims := by
  obtain ⟨w⟩ := accepted.2
  exists w.claims, w.payload, w.claimObject, w.claimObject
  refine ⟨?_, parsesClaims _ _ w.parsedClaims, profile_resolves_unique w.grammar.1, ?_⟩
  · exists encode64 w.header, encode64 w.payload, encode64 w.signature, w.header, w.signature,
      w.protectedObject, w.protectedObject
    refine ⟨noDot w.header, noDot w.payload, noDot w.signature, ?_⟩
    refine ⟨w.wireEq, decodes w.header, parses _ _ w.parsed, ?_⟩
    refine ⟨profile_resolves_unique w.checked.unique, header_refines w.checked, trivial, ?_⟩
    refine ⟨decodes w.payload, decodes w.signature, w.direct, ?_⟩
    exact ⟨Or.inl w.checked.encoded, w.verified⟩
  · exact ⟨w.grammar, claims_valid_zero_leeway w.valid⟩

/-- RFC 7517 §4.3 says `use` and `key_ops` should not be used together.
This interface refuses a key that has both. -/
def SingleKeyUse (members : Object) : Prop :=
  lookup (utf8 "use") members = none ∨ lookup (utf8 "key_ops") members = none

theorem single_key_use_consistent (single : SingleKeyUse members) : UseKeyOpsConsistent members := by
  unfold UseKeyOpsConsistent
  rcases single with absent | absent
  · rw [absent]
    trivial
  · rw [absent]
    cases lookup (utf8 "use") members <;> trivial

/-- AAuth -11 §11.3.1 requires the fully specified algorithm to be present
and to agree with the key type and curve. -/
structure JwkGrammar (encode64 : Bytes → Bytes) (members : Object) (publicKey : Bytes)
    (seed : Option Bytes) : Prop where
  unique : NamesUnique members
  kty : lookup (utf8 "kty") members = some (.text (utf8 "OKP"))
  crv : lookup (utf8 "crv") members = some (.text (utf8 "Ed25519"))
  alg : lookup (utf8 "alg") members = some (.text (utf8 "Ed25519"))
  keyLen : publicKey.length = 32
  x : lookup (utf8 "x") members = some (.text (encode64 publicKey))
  singleUse : SingleKeyUse members
  seedField : match seed with
    | none => lookup (utf8 "d") members = none
    | some d => d.length = 32 ∧ lookup (utf8 "d") members = some (.text (encode64 d))

theorem jwk_refines (admitted : JwkGrammar encode64 members key seed) :
    Ed25519Okp encode64 members key seed := by
  refine ⟨admitted.unique, admitted.kty, admitted.crv, ?_⟩
  refine ⟨Or.inr ⟨_, admitted.alg⟩, admitted.keyLen, admitted.x, ?_⟩
  exact ⟨single_key_use_consistent admitted.singleUse, admitted.seedField⟩

/-- The interface's duplicate refusal is one of the two parser choices
RFC 7517 §4 allows. -/
theorem jwk_validation_refines (admitted : JwkGrammar encode64 members key seed) :
    JwkValidation .reject encode64 members key seed :=
  ⟨members, profile_resolves_unique admitted.unique, jwk_refines admitted⟩

/-- The RFC 7638 §3.4 SHA-256 choice, encoded for use as a JOSE identifier. -/
def thumbprint (encode64 : Bytes → Bytes) (key : Bytes) : Bytes :=
  encode64 (thumbprintDigest CryptoSpec.sha256Digest encode64 key)

def thumbprintFromMembers (encode64 : Bytes → Bytes) (members : Object) : Option Bytes :=
  (thumbprintInputFromMembers members).map (encode64 ∘ CryptoSpec.sha256Digest)

end JoseProtoSpec

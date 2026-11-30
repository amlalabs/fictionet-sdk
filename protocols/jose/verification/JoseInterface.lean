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
def HeaderGrammar (expected : Bytes) (members : Object) : Prop :=
  NamesUnique members ∧ expected ≠ [] ∧
    lookup (utf8 "alg") members = some (.text (utf8 "Ed25519")) ∧
    lookup (utf8 "typ") members = some (.text expected) ∧
    lookup (utf8 "crit") members = none ∧ EncodedPayload members ∧
    lookup (utf8 "cty") members = none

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
    CompactHeader (· = utf8 "Ed25519") (fun _ => False) members := by
  obtain ⟨unique, _, algorithm, _, critical, _, _⟩ := admitted
  exact ⟨unique, ⟨_, algorithm, rfl⟩, by simp [CriticalRecipient, critical]⟩

theorem profile_resolves_unique (unique : NamesUnique members) :
    resolveMembers .reject members = some members := by
  simpa [NamesUnique, resolveMembers] using unique

theorem claim_dates_refine (accepted : ClaimsValid uri3986 recipient now claims) :
    DateValidWithLeeway now 0 0 claims := by
  obtain ⟨_, _, _, expiration, notBefore⟩ := accepted
  exact ⟨by decide, by decide, by simpa using expiration, by simpa using notBefore⟩

def ValidJws (encode64 : Bytes → Bytes) (parseObject : Bytes → Option Object)
    (verify : Bytes → Bytes → Bytes → Bool) (expected pk wire : Bytes) : Prop :=
  pk.length = 32 ∧ ∃ header payload signature members,
    wire = compact encode64 header payload signature ∧ signature.length = 64 ∧
    parseObject header = some members ∧ HeaderGrammar expected members ∧
    verify pk (signingInput encode64 header payload) signature = true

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
  obtain ⟨_, header, payload, signature, members, received, _, parsed, checked, verified⟩ := accepted
  exact ⟨payload, encode64 header, encode64 payload, encode64 signature, header, signature,
    members, members, noDot header, noDot payload, noDot signature, received, decodes header, parses _ _ parsed,
    profile_resolves_unique checked.1, header_refines checked, trivial, decodes payload, decodes signature,
    verified⟩

/-- The typed JWT this interface accepts. It is a typed JWS whose header
does not announce a nested JWT (RFC 7519 §7.2 step 8) and whose payload is
a claims object that passes every recipient check of RFC 7519 §§4.1.1–4.1.5:
StringOrURI values that contain a colon are RFC 3986 URIs, a present `aud`
names the recipient, and the recipient's clock is before `exp` and at or
after `nbf`. The interface allows no clock leeway, which §§4.1.4–4.1.5
leave optional, and does not process nested JWTs, whose support §7.2 makes
optional. -/
def ValidJwt (encode64 : Bytes → Bytes) (parseObject : Bytes → Option Object)
    (verify : Bytes → Bytes → Bytes → Bool) (expected pk wire : Bytes)
    (recipient : Bytes) (now : Rat) : Prop :=
  pk.length = 32 ∧ ∃ header payload signature protectedObject claimObject claims,
    wire = compact encode64 header payload signature ∧ signature.length = 64 ∧
    parseObject header = some protectedObject ∧ HeaderGrammar expected protectedObject ∧
    DirectJwtContent protectedObject ∧
    verify pk (signingInput encode64 header payload) signature = true ∧
    parseObject payload = some claimObject ∧ ClaimsGrammar claimObject claims ∧
    ClaimsValid Uri3986 recipient now claims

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
  obtain ⟨_, header, payload, signature, members, claimMembers, claims, received, _, parsed,
    checked, direct, verified, parsedClaims, grammar, valid⟩ := accepted
  refine ⟨claims, payload, claimMembers, claimMembers, ?_, parsesClaims _ _ parsedClaims,
    profile_resolves_unique grammar.1, grammar, claims_valid_zero_leeway valid⟩
  exact ⟨encode64 header, encode64 payload, encode64 signature, header, signature, members,
    members, noDot header, noDot payload, noDot signature, received, decodes header,
    parses _ _ parsed, profile_resolves_unique checked.1, header_refines checked, trivial,
    decodes payload, decodes signature, direct, Or.inl checked.2.2.2.2.2.1, verified⟩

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
def JwkGrammar (encode64 : Bytes → Bytes) (members : Object) (publicKey : Bytes)
    (seed : Option Bytes) : Prop :=
  NamesUnique members ∧
  lookup (utf8 "kty") members = some (.text (utf8 "OKP")) ∧
  lookup (utf8 "crv") members = some (.text (utf8 "Ed25519")) ∧
  lookup (utf8 "alg") members = some (.text (utf8 "Ed25519")) ∧
  publicKey.length = 32 ∧ lookup (utf8 "x") members = some (.text (encode64 publicKey)) ∧
  SingleKeyUse members ∧
  match seed with
  | none => lookup (utf8 "d") members = none
  | some d => d.length = 32 ∧ lookup (utf8 "d") members = some (.text (encode64 d))

theorem jwk_refines (admitted : JwkGrammar encode64 members key seed) :
    Ed25519Okp encode64 members key seed := by
  obtain ⟨unique, keyType, curve, algorithm, size, x, single, seedField⟩ := admitted
  exact ⟨unique, keyType, curve, Or.inr ⟨_, algorithm⟩, size, x,
    single_key_use_consistent single, seedField⟩

/-- The interface's duplicate refusal is one of the two parser choices
RFC 7517 §4 allows. -/
theorem jwk_validation_refines (admitted : JwkGrammar encode64 members key seed) :
    JwkValidation .reject encode64 members key seed :=
  ⟨members, profile_resolves_unique admitted.1, jwk_refines admitted⟩

/-- The RFC 7638 §3.4 SHA-256 choice, encoded for use as a JOSE identifier. -/
def thumbprint (encode64 : Bytes → Bytes) (key : Bytes) : Bytes :=
  encode64 (thumbprintDigest CryptoSpec.sha256Digest encode64 key)

def thumbprintFromMembers (encode64 : Bytes → Bytes) (members : Object) : Option Bytes :=
  (thumbprintInputFromMembers members).map (encode64 ∘ CryptoSpec.sha256Digest)

end JoseProtoSpec

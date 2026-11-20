module

public import CryptoSpec.Ed25519

@[expose] public section

open Aeneas.Std Wire

namespace JoseProtoSpec

/-- UTF-8 of literal member names and fixed JSON punctuation. -/
def utf8 (s : String) : Bytes := s.toUTF8.data.toList.map (fun b => byte b.toNat)

def dot : Wire.Byte := 46#u8

/-- The JOSE projection of JSON values after unescaping. The number is its
exact decimal value. Mixed arrays project to `.other`. -/
inductive Value where
  | text (value : Bytes)
  | number (value : Rat)
  | texts (values : List Bytes)
  | other
  deriving DecidableEq

abbrev Object := List (Bytes × Value)

def lookup (fieldName : Bytes) (members : Object) : Option Value :=
  (members.find? (fun member => member.1 == fieldName)).map Prod.snd

def NamesUnique (members : Object) : Prop := (members.map Prod.fst).Nodup

/-- The receiving choices in RFC 7515 §4, RFC 7519 §4 and RFC 7517 §4.
Producers require `NamesUnique` on the original members. -/
inductive DuplicatePolicy where
  | reject
  | last

def lastMembers : Object → Object
  | [] => []
  | field :: rest =>
    if rest.any (fun later => later.1 == field.1) then lastMembers rest
    else field :: lastMembers rest

def resolveMembers (policy : DuplicatePolicy) (members : Object) : Option Object :=
  match policy with
  | .reject => if (members.map Prod.fst).Nodup then some members else none
  | .last => some (lastMembers members)

/-- RFC 7515 §§4.1.9–4.1.10. A recipient that uses the media type treats a
value without a slash as having the `application/` prefix. -/
def mediaType (value : Bytes) : Bytes :=
  if (47#u8 : Wire.Byte) ∈ value then value else utf8 "application/" ++ value

/-- RFC 7515 §4.1.11 producer rules for `crit` in compact serialization,
where every header parameter is protected. `reserved` covers the JWS
parameters defined by RFC 7515 and JWA. -/
def CriticalProducer (reserved : Bytes → Prop) (members : Object) : Prop :=
  match lookup (utf8 "crit") members with
  | none => True
  | some (.texts names) => names ≠ [] ∧ names.Nodup ∧
      ∀ field ∈ names, ¬ reserved field ∧ lookup field members ≠ none
  | _ => False

/-- RFC 7515 §4.1.11 recipients must understand and process every named
extension. Recipients may additionally enforce `CriticalProducer`. -/
def CriticalRecipient (supports : Bytes → Prop) (members : Object) : Prop :=
  match lookup (utf8 "crit") members with
  | none => True
  | some (.texts names) => ∀ field ∈ names, supports field
  | _ => False

/-- RFC 7515 §§4.1.1 and 5.2 recipient requirements for the compact header.
The supplied algorithm predicate identifies understood algorithms. -/
def CompactHeader (algorithm supports : Bytes → Prop) (members : Object) : Prop :=
  NamesUnique members ∧
    (∃ alg, lookup (utf8 "alg") members = some (.text alg) ∧ algorithm alg) ∧
    CriticalRecipient supports members

/-- RFC 7519 §5.1 permits omission of `typ` and recommends uppercase `JWT`
when used to denote a JWT. The application interprets the optional value. -/
def TypRecommendation (members : Object) : Prop :=
  lookup (utf8 "typ") members = none ∨ lookup (utf8 "typ") members = some (.text (utf8 "JWT"))

structure Claims where
  iss : Option Bytes
  sub : Option Bytes
  aud : Option (List Bytes)
  exp : Option Rat
  nbf : Option Rat
  iat : Option Rat
  jti : Option Bytes
  deriving DecidableEq

def TextValue : Value → Option Bytes
  | .text s => some s
  | _ => none

def NumberValue : Value → Option Rat
  | .number n => some n
  | _ => none

def AudienceValue : Value → Option (List Bytes)
  | .text s => some [s]
  | .texts ss => some ss
  | _ => none

/-- Required shape of a present claim. Absence is allowed by RFC 7519 §4.1. -/
def OptionalClaim {α : Type} (view : Value → Option α) (member : Option Value)
    (claim : Option α) : Prop :=
  match member with
  | none => claim = none
  | some v => ∃ a, view v = some a ∧ claim = some a

def ClaimsGrammar (members : Object) (claims : Claims) : Prop :=
  NamesUnique members ∧
    OptionalClaim TextValue (lookup (utf8 "iss") members) claims.iss ∧
    OptionalClaim TextValue (lookup (utf8 "sub") members) claims.sub ∧
    OptionalClaim AudienceValue (lookup (utf8 "aud") members) claims.aud ∧
    OptionalClaim NumberValue (lookup (utf8 "exp") members) claims.exp ∧
    OptionalClaim NumberValue (lookup (utf8 "nbf") members) claims.nbf ∧
    OptionalClaim NumberValue (lookup (utf8 "iat") members) claims.iat ∧
    OptionalClaim TextValue (lookup (utf8 "jti") members) claims.jti

def readOptional {α : Type} (view : Value → Option α) (member : Option Value) :
    Option (Option α) :=
  match member with
  | none => some none
  | some v => (view v).map some

def readClaims (members : Object) : Option Claims := do
  if ¬ (members.map Prod.fst).Nodup then none else
    let iss ← readOptional TextValue (lookup (utf8 "iss") members)
    let sub ← readOptional TextValue (lookup (utf8 "sub") members)
    let aud ← readOptional AudienceValue (lookup (utf8 "aud") members)
    let exp ← readOptional NumberValue (lookup (utf8 "exp") members)
    let nbf ← readOptional NumberValue (lookup (utf8 "nbf") members)
    let iat ← readOptional NumberValue (lookup (utf8 "iat") members)
    let jti ← readOptional TextValue (lookup (utf8 "jti") members)
    some ⟨iss, sub, aud, exp, nbf, iat, jti⟩

/-- RFC 7519 §2. The URI predicate is the URI grammar in RFC 3986 §3.
Strings and URIs are compared as their original, unescaped octets. -/
def StringOrURI (uri3986 : Bytes → Prop) (s : Bytes) : Prop :=
  (58#u8 : Wire.Byte) ∈ s → uri3986 s

/-- RFC 7519 §§4.1.1–4.1.7. Issuer, subject and identifier policy and
replay storage depend on the application. There is no default clock leeway. -/
def ClaimsValid (uri3986 : Bytes → Prop) (recipient : Bytes) (now : Rat) (claims : Claims) : Prop :=
  (∀ iss, claims.iss = some iss → StringOrURI uri3986 iss) ∧
  (∀ sub, claims.sub = some sub → StringOrURI uri3986 sub) ∧
  (∀ aud, claims.aud = some aud → recipient ∈ aud ∧ ∀ s ∈ aud, StringOrURI uri3986 s) ∧
  (∀ exp, claims.exp = some exp → now < exp) ∧
  (∀ nbf, claims.nbf = some nbf → nbf ≤ now)

/-- RFC 7519 §§4.1.4–4.1.5 permits a small allowance for clock skew.
The RFC gives guidance in minutes and leaves the amount to the recipient. -/
def DateValidWithLeeway (now expLeeway nbfLeeway : Rat) (claims : Claims) : Prop :=
  0 ≤ expLeeway ∧ 0 ≤ nbfLeeway ∧
  (∀ exp, claims.exp = some exp → now < exp + expLeeway) ∧
  (∀ nbf, claims.nbf = some nbf → nbf ≤ now + nbfLeeway)

/-- The StringOrURI and audience requirements also apply when a recipient
allows clock skew. Only the two time comparisons use the allowance. -/
def ClaimsValidWithLeeway (uri3986 : Bytes → Prop) (recipient : Bytes)
    (now expLeeway nbfLeeway : Rat) (claims : Claims) : Prop :=
  (∀ iss, claims.iss = some iss → StringOrURI uri3986 iss) ∧
  (∀ sub, claims.sub = some sub → StringOrURI uri3986 sub) ∧
  (∀ aud, claims.aud = some aud → recipient ∈ aud ∧ ∀ s ∈ aud, StringOrURI uri3986 s) ∧
  DateValidWithLeeway now expLeeway nbfLeeway claims

theorem claims_valid_zero_leeway (valid : ClaimsValid uri3986 recipient now claims) :
    ClaimsValidWithLeeway uri3986 recipient now 0 0 claims := by
  obtain ⟨issuer, subject, audience, expiration, notBefore⟩ := valid
  exact ⟨issuer, subject, audience, le_rfl, le_rfl, by simpa using expiration, by simpa using notBefore⟩

/-- RFC 7515 §§2, 5.1 and 7.1. The base64url function encodes raw octets
without padding. The protectedObject header holds the original UTF-8 bytes. -/
def signingInput (base64url : Bytes → Bytes) (header payload : Bytes) : Bytes :=
  base64url header ++ [dot] ++ base64url payload

def compact (base64url : Bytes → Bytes) (header payload signature : Bytes) : Bytes :=
  signingInput base64url header payload ++ [dot] ++ base64url signature

/-- RFC 7515 §§5.2 and 7.1 recipient validation for a compact JWS.
`decode64` is unpadded base64url decoding. Its unused-bit policy is the
recipient's choice under RFC 4648 §3.5. `protectedObject` recognizes a
complete UTF-8 JSON object and preserves member occurrences until
duplicate resolution. `validate` checks the required header values,
processes the listed critical extensions, and verifies the signature or
MAC with the algorithm identified by `alg` and an appropriate key. The
signing bytes retain the received spelling of both encoded segments. -/
def CompactValidation (decode64 : Bytes → Bytes → Prop)
    (protectedObject : Bytes → Object → Prop) (policy : DuplicatePolicy)
    (algorithm supports : Bytes → Prop) (validate : Object → Bytes → Bytes → Prop)
    (wire payload : Bytes) : Prop :=
  ∃ encodedHeader encodedPayload encodedSignature header signature rawMembers members,
    dot ∉ encodedHeader ∧ dot ∉ encodedPayload ∧ dot ∉ encodedSignature ∧
    wire = encodedHeader ++ [dot] ++ encodedPayload ++ [dot] ++ encodedSignature ∧
    decode64 encodedHeader header ∧ protectedObject header rawMembers ∧
    resolveMembers policy rawMembers = some members ∧ CompactHeader algorithm supports members ∧
    decode64 encodedPayload payload ∧ decode64 encodedSignature signature ∧
    validate members (encodedHeader ++ [dot] ++ encodedPayload) signature

/-- RFC 7515 §4.1.10 treats the media type name as case-insensitive and
expands the abbreviated spelling. RFC 7519 §10.3 registers `application/jwt`. -/
def jwtMediaType (contentType : Bytes) : Prop :=
  (mediaType contentType).map (fun (b : Wire.Byte) =>
    if 65 ≤ b.val ∧ b.val ≤ 90 then Wire.byte (b.val + 32) else b) = utf8 "application/jwt"

/-- RFC 7519 §§5.2 and 7.2 step 8. A `cty` identifying a nested JWT goes
through another JOSE validation step instead of the direct claims path. -/
def DirectJwtContent (members : Object) : Prop :=
  match lookup (utf8 "cty") members with
  | none => True
  | some (.text contentType) => ¬ jwtMediaType contentType
  | _ => False

/-- RFC 7519 §7.2 direct signed compact JWT validation. `claimsObject`
recognizes a complete UTF-8 claims object with its original name occurrences.
The recipient chooses the two duplicate policies and clock allowances.
`uri3986` represents the URI grammar used by `StringOrURI`. -/
def DirectSignedJwtValidation (decode64 : Bytes → Bytes → Prop)
    (protectedObject claimsObject : Bytes → Object → Prop)
    (headerPolicy claimsPolicy : DuplicatePolicy)
    (algorithm supports : Bytes → Prop) (validate : Object → Bytes → Bytes → Prop)
    (uri3986 : Bytes → Prop) (recipient : Bytes) (now expLeeway nbfLeeway : Rat)
    (wire : Bytes) (claims : Claims) : Prop :=
  ∃ payload rawClaims members,
    CompactValidation decode64 protectedObject headerPolicy algorithm supports
      (fun header message signature =>
        DirectJwtContent header ∧ validate header message signature) wire payload ∧
    claimsObject payload rawClaims ∧ resolveMembers claimsPolicy rawClaims = some members ∧
    ClaimsGrammar members claims ∧ ClaimsValidWithLeeway uri3986 recipient now expLeeway nbfLeeway claims

/-- An admissible implementation of core's RFC 8032 §5.1.7 operation.
The verifier chooses one of the two equations allowed in that section. -/
inductive Equation where
  | cofactored
  | uncofactored

/-- The flag used by core's two verification equations. -/
def Equation.usesCofactor : Equation → Bool
  | .cofactored => true
  | .uncofactored => false

def VerifyContract (equation : Equation) (verify : Bytes → Bytes → Bytes → Bool) : Prop :=
  ∀ key message signature,
    verify key message signature = CryptoSpec.ed25519Verify equation.usesCofactor key message signature

/-- RFC 7517 §4.3 key operations for signatures and MACs. -/
def signatureOperations : List Bytes := [utf8 "sign", utf8 "verify"]

/-- RFC 7517 §4.3 key operations for encryption, key wrapping and key
derivation. Section 4.2 gives all of these the `enc` use. -/
def encryptionOperations : List Bytes :=
  [utf8 "encrypt", utf8 "decrypt", utf8 "wrapKey", utf8 "unwrapKey",
    utf8 "deriveKey", utf8 "deriveBits"]

/-- RFC 7517 §4.3: "if both are used, the information they convey MUST be
consistent." A `sig` key lists no encryption operation and an `enc` key
lists no signature operation. The RFC assigns no meaning to other values. -/
def UseKeyOpsConsistent (members : Object) : Prop :=
  match lookup (utf8 "use") members, lookup (utf8 "key_ops") members with
  | none, _ => True
  | _, none => True
  | some (.text use), some (.texts operations) =>
    (use = utf8 "sig" → ∀ operation ∈ operations, operation ∉ encryptionOperations) ∧
    (use = utf8 "enc" → ∀ operation ∈ operations, operation ∉ signatureOperations)
  | _, _ => False

/-- RFC 7517 §§4.2–4.3 producer rules. `use` is a string. `key_ops` is an
array of strings without duplicates. The two members should not be used
together and agree when they are. -/
def KeyUseProducer (members : Object) : Prop :=
  (lookup (utf8 "use") members = none ∨ ∃ use, lookup (utf8 "use") members = some (.text use)) ∧
  (lookup (utf8 "key_ops") members = none ∨
    ∃ operations, lookup (utf8 "key_ops") members = some (.texts operations) ∧ operations.Nodup) ∧
  UseKeyOpsConsistent members

/-- RFC 8037 §2 OKP fields specialized to Ed25519 as sized in RFC 8032 §5.1.
The generic `alg` field of RFC 7517 §4.4 is optional. A key with both `use`
and `key_ops` has consistent values (RFC 7517 §4.3). -/
def Ed25519Okp (encode64 : Bytes → Bytes) (members : Object) (publicKey : Bytes)
    (seed : Option Bytes) : Prop :=
  NamesUnique members ∧
  lookup (utf8 "kty") members = some (.text (utf8 "OKP")) ∧
  lookup (utf8 "crv") members = some (.text (utf8 "Ed25519")) ∧
  (lookup (utf8 "alg") members = none ∨ ∃ alg, lookup (utf8 "alg") members = some (.text alg)) ∧
  publicKey.length = 32 ∧ lookup (utf8 "x") members = some (.text (encode64 publicKey)) ∧
  UseKeyOpsConsistent members ∧
  match seed with
  | none => lookup (utf8 "d") members = none
  | some d => d.length = 32 ∧ lookup (utf8 "d") members = some (.text (encode64 d))

/-- RFC 7517 §4: "JWK parsers MUST either reject JWKs with duplicate member
names or use a JSON parser that returns only the lexically last duplicate
member name". The key fields are read from the resolved members. -/
def JwkValidation (policy : DuplicatePolicy) (encode64 : Bytes → Bytes) (rawMembers : Object)
    (publicKey : Bytes) (seed : Option Bytes) : Prop :=
  ∃ members, resolveMembers policy rawMembers = some members ∧
    Ed25519Okp encode64 members publicKey seed

/-- RFC 7638 §§3 and 3.2, RFC 8037 §2. Only the public required members
in Unicode code point order, with no whitespace. -/
def thumbprintInput (encode64 : Bytes → Bytes) (key : Bytes) : Bytes :=
  utf8 "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"" ++ encode64 key ++ utf8 "\"}"

/-- RFC 7638 §§3 and 3.4 leave the hash function to the application.
The thumbprint with that function is the resulting digest. -/
def thumbprintDigest (hash encode64 : Bytes → Bytes) (key : Bytes) : Bytes :=
  hash (thumbprintInput encode64 key)

/-- Canonical hash input from the decoded required Ed25519 members. Their
values have the spellings specified by the OKP grammar. -/
def thumbprintInputFromMembers (members : Object) : Option Bytes :=
  match lookup (utf8 "crv") members, lookup (utf8 "kty") members, lookup (utf8 "x") members with
  | some (.text crv), some (.text kty), some (.text x) =>
    some (utf8 "{\"crv\":\"" ++ crv ++ utf8 "\",\"kty\":\"" ++ kty ++ utf8 "\",\"x\":\"" ++ x ++ utf8 "\"}")
  | _, _, _ => none

end JoseProtoSpec

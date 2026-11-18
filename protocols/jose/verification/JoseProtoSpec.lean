module

public import CryptoSpec.Ed25519

@[expose] public section

open Aeneas.Std Wire

namespace JoseProtoSpec

/-- UTF-8 of literal member names and fixed JSON punctuation. -/
def utf8 (s : String) : Bytes := s.toUTF8.data.toList.map (fun b => byte b.toNat)

def dot : Wire.Byte := 46#u8

/-- The JOSE projection of values after bounded JSON parsing and unescaping.
The number is its exact decimal value. Mixed arrays project to `.other`. -/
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

/-- RFC 7515 §4 and RFC 7519 §5.1, restricted to an explicit type, RFC 9864
Ed25519 and the understood base64url compact profile. -/
def HeaderGrammar (expected : Bytes) (members : Object) : Prop :=
  NamesUnique members ∧ expected ≠ [] ∧
    lookup (utf8 "alg") members = some (.text (utf8 "Ed25519")) ∧
    lookup (utf8 "typ") members = some (.text expected) ∧
    lookup (utf8 "crit") members = none ∧ lookup (utf8 "b64") members = none

def readHeader (expected : Bytes) (members : Object) : Option Bytes :=
  if (members.map Prod.fst).Nodup ∧ expected ≠ [] ∧
      lookup (utf8 "alg") members = some (.text (utf8 "Ed25519")) ∧
      lookup (utf8 "typ") members = some (.text expected) ∧
      lookup (utf8 "crit") members = none ∧ lookup (utf8 "b64") members = none then
    some expected
  else none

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

/-- RFC 7515 §§2, 5.1 and 7.1. The base64url function encodes raw octets
without padding. The protectedObject header holds the original UTF-8 bytes. -/
def signingInput (base64url : Bytes → Bytes) (header payload : Bytes) : Bytes :=
  base64url header ++ [dot] ++ base64url payload

def compact (base64url : Bytes → Bytes) (header payload signature : Bytes) : Bytes :=
  signingInput base64url header payload ++ [dot] ++ base64url signature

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

def ValidJws (encode64 : Bytes → Bytes) (parseObject : Bytes → Option Object)
    (verify : Bytes → Bytes → Bytes → Bool) (expected pk wire : Bytes) : Prop :=
  pk.length = 32 ∧ ∃ header payload signature members,
    wire = compact encode64 header payload signature ∧ signature.length = 64 ∧
    parseObject header = some members ∧ HeaderGrammar expected members ∧
    verify pk (signingInput encode64 header payload) signature = true

def ValidJwt (encode64 : Bytes → Bytes) (parseObject : Bytes → Option Object)
    (verify : Bytes → Bytes → Bytes → Bool) (expected pk wire : Bytes)
    (uri3986 : Bytes → Prop) (recipient : Bytes) (now : Rat) : Prop :=
  pk.length = 32 ∧ ∃ header payload signature protectedObject claimObject claims,
    wire = compact encode64 header payload signature ∧ signature.length = 64 ∧
    parseObject header = some protectedObject ∧ HeaderGrammar expected protectedObject ∧
    verify pk (signingInput encode64 header payload) signature = true ∧
    parseObject payload = some claimObject ∧ ClaimsGrammar claimObject claims ∧
    ClaimsValid uri3986 recipient now claims

/-- The key fields defined by RFC 8037 §2. The AAuth profile additionally
requires the fully specified algorithm and agrees with the curve. -/
def JwkGrammar (encode64 : Bytes → Bytes) (members : Object) (publicKey : Bytes)
    (seed : Option Bytes) : Prop :=
  NamesUnique members ∧
  lookup (utf8 "kty") members = some (.text (utf8 "OKP")) ∧
  lookup (utf8 "crv") members = some (.text (utf8 "Ed25519")) ∧
  lookup (utf8 "alg") members = some (.text (utf8 "Ed25519")) ∧
  publicKey.length = 32 ∧ lookup (utf8 "x") members = some (.text (encode64 publicKey)) ∧
  match seed with
  | none => lookup (utf8 "d") members = none
  | some d => d.length = 32 ∧ lookup (utf8 "d") members = some (.text (encode64 d))

/-- RFC 7638 §§3 and 3.2, RFC 8037 §2. Only the public required members
in Unicode code point order, with no whitespace. -/
def thumbprintInput (encode64 : Bytes → Bytes) (key : Bytes) : Bytes :=
  utf8 "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"" ++ encode64 key ++ utf8 "\"}"

def thumbprint (encode64 : Bytes → Bytes) (key : Bytes) : Bytes :=
  encode64 (CryptoSpec.sha256Digest (thumbprintInput encode64 key))

def thumbprintFromMembers (encode64 : Bytes → Bytes) (members : Object) : Option Bytes :=
  match lookup (utf8 "crv") members, lookup (utf8 "kty") members, lookup (utf8 "x") members with
  | some (.text crv), some (.text kty), some (.text x) =>
    some (encode64 (CryptoSpec.sha256Digest
      (utf8 "{\"crv\":\"" ++ crv ++ utf8 "\",\"kty\":\"" ++ kty ++ utf8 "\",\"x\":\"" ++ x ++ utf8 "\"}")))
  | _, _, _ => none

end JoseProtoSpec

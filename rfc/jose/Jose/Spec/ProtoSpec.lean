module

public import CryptoSpec.Ed25519
public import Jose.Spec.ProtoSpec.RfcQuotes1
public import Jose.Spec.ProtoSpec.RfcQuotes2

section

@[expose] public section

open Aeneas.Std Wire

namespace JoseProtoSpec

/- States no RFC rule: the UTF-8 octets of a literal name or punctuation, the UTF8() of RFC 7515 1.1. -/
/-- UTF-8 of literal member names and fixed JSON punctuation. -/
def utf8 (s : String) : Bytes := s.toUTF8.data.toList.map (fun b => byte b.toNat)

def dot : Wire.Byte := 46#u8

/- States no RFC rule: the JOSE view of a decoded JSON value; the JSON grammar is in rfc/json. -/
/-- The JOSE projection of JSON values after unescaping. The number is its
exact decimal value. `bool` is the literal `true` or `false`. Mixed arrays,
objects and `null` project to `.other`. -/
inductive Value where
  | text (value : Bytes)
  | number (value : Rat)
  | texts (values : List Bytes)
  | bool (value : Bool)
  | other
  deriving DecidableEq

/- States no RFC rule: a JSON object as its member occurrences in order. -/
abbrev Object := List (Bytes × Value)

/- States no RFC rule: the value of the first occurrence of a member name. -/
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

/-- The recipient's choice RFC 7515 §4.1.11 allows for a `crit` list that
breaks the producer rules: accept it, or consider the JWS invalid. With
`rejectViolations reserved`, a list naming a parameter in `reserved` (the
names RFC 7515 and JWA define for JWS), an empty list, a duplicate, or a
name absent from the header makes the JWS invalid (`CriticalProducer`). -/
inductive CriticalChoice where
  | acceptViolations
  | rejectViolations (reserved : Bytes → Prop)

/- States no RFC rule: applies a CriticalChoice to a header; the rule is quoted on CriticalChoice. -/
def CriticalChoice.Holds : CriticalChoice → Object → Prop
  | .acceptViolations, _ => True
  | .rejectViolations reserved, members => CriticalProducer reserved members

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

/- States no RFC rule: computes OptionalClaim. -/
def readOptional {α : Type} (view : Value → Option α) (member : Option Value) :
    Option (Option α) :=
  match member with
  | none => some none
  | some v => (view v).map some

/- States no RFC rule: computes ClaimsGrammar with duplicate refusal. -/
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

/-! ### RFC 3986 URI

The collected ABNF of RFC 3986 Appendix A, production by production. ABNF
string literals are case-insensitive (RFC 5234 §2.3), so `HEXDIG` and the
`v` of `IPvFuture` match either case. -/
namespace Rfc3986

def alpha (b : Wire.Byte) : Prop := (65 ≤ b.val ∧ b.val ≤ 90) ∨ (97 ≤ b.val ∧ b.val ≤ 122)

def digit (b : Wire.Byte) : Prop := 48 ≤ b.val ∧ b.val ≤ 57

def hexdig (b : Wire.Byte) : Prop :=
  digit b ∨ (65 ≤ b.val ∧ b.val ≤ 70) ∨ (97 ≤ b.val ∧ b.val ≤ 102)

/-- `unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~"` -/
def unreserved (b : Wire.Byte) : Prop := alpha b ∨ digit b ∨ b.val ∈ [45, 46, 95, 126]

/-- `sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="` -/
def subDelim (b : Wire.Byte) : Prop := b.val ∈ [33, 36, 38, 39, 40, 41, 42, 43, 44, 59, 61]

/-- `*( plain / pct-encoded )` with `pct-encoded = "%" HEXDIG HEXDIG`. -/
inductive Run (plain : Wire.Byte → Prop) : Bytes → Prop where
  | nil : Run plain []
  | plain {b : Wire.Byte} {rest : Bytes} : plain b → Run plain rest → Run plain (b :: rest)
  | escaped {high low : Wire.Byte} {rest : Bytes} :
      hexdig high → hexdig low → Run plain rest → Run plain (37#u8 :: high :: low :: rest)

/-- The characters of `pchar` other than `pct-encoded`:
`unreserved / sub-delims / ":" / "@"`. -/
def pcharPlain (b : Wire.Byte) : Prop := unreserved b ∨ subDelim b ∨ b.val = 58 ∨ b.val = 64

/-- `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )` -/
def Scheme (s : Bytes) : Prop :=
  ∃ first rest, s = first :: rest ∧ alpha first ∧
    ∀ b ∈ rest, alpha b ∨ digit b ∨ b.val ∈ [43, 45, 46]

/-- `userinfo = *( unreserved / pct-encoded / sub-delims / ":" )` -/
def Userinfo (s : Bytes) : Prop := Run (fun b => unreserved b ∨ subDelim b ∨ b.val = 58) s

/-- `dec-octet = DIGIT / %x31-39 DIGIT / "1" 2DIGIT / "2" %x30-34 DIGIT / "25" %x30-35` -/
def DecOctet (s : Bytes) : Prop :=
  (∃ a, s = [a] ∧ digit a) ∨
  (∃ a b, s = [a, b] ∧ 49 ≤ a.val ∧ a.val ≤ 57 ∧ digit b) ∨
  (∃ a b, s = [49#u8, a, b] ∧ digit a ∧ digit b) ∨
  (∃ a b, s = [50#u8, a, b] ∧ 48 ≤ a.val ∧ a.val ≤ 52 ∧ digit b) ∨
  (∃ a, s = [50#u8, 53#u8, a] ∧ 48 ≤ a.val ∧ a.val ≤ 53)

/-- `IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet` -/
def IPv4address (s : Bytes) : Prop :=
  ∃ a b c d, DecOctet a ∧ DecOctet b ∧ DecOctet c ∧ DecOctet d ∧
    s = a ++ [46#u8] ++ b ++ [46#u8] ++ c ++ [46#u8] ++ d

/-- `h16 = 1*4HEXDIG` -/
def H16 (s : Bytes) : Prop := 1 ≤ s.length ∧ s.length ≤ 4 ∧ ∀ b ∈ s, hexdig b

/-- `ls32 = ( h16 ":" h16 ) / IPv4address` -/
def Ls32 (s : Bytes) : Prop :=
  (∃ a b, H16 a ∧ H16 b ∧ s = a ++ [58#u8] ++ b) ∨ IPv4address s

/-- `count( h16 ":" )` -/
def Groups (count : Nat) (s : Bytes) : Prop :=
  ∃ groups : List Bytes, groups.length = count ∧ (∀ group ∈ groups, H16 group) ∧
    s = groups.flatMap (fun group => group ++ [58#u8])

/-- `[ *most( h16 ":" ) h16 ]` -/
def Leading (most : Nat) (s : Bytes) : Prop :=
  s = [] ∨ ∃ (groups : List Bytes) (final : Bytes), groups.length ≤ most ∧
    (∀ group ∈ groups, H16 group) ∧ H16 final ∧
    s = groups.flatMap (fun group => group ++ [58#u8]) ++ final

/-- The nine alternatives of `IPv6address` in RFC 3986 §3.2.2. The third
to seventh are `[ *k( h16 ":" ) h16 ] "::" (4-k)( h16 ":" ) ls32` for
`k` from 0 to 4. -/
def IPv6address (s : Bytes) : Prop :=
  (∃ groups low, Groups 6 groups ∧ Ls32 low ∧ s = groups ++ low) ∨
  (∃ groups low, Groups 5 groups ∧ Ls32 low ∧ s = [58#u8, 58#u8] ++ groups ++ low) ∨
  (∃ k leading groups low, k ≤ 4 ∧ Leading k leading ∧ Groups (4 - k) groups ∧ Ls32 low ∧
    s = leading ++ [58#u8, 58#u8] ++ groups ++ low) ∨
  (∃ leading final, Leading 5 leading ∧ H16 final ∧ s = leading ++ [58#u8, 58#u8] ++ final) ∨
  (∃ leading, Leading 6 leading ∧ s = leading ++ [58#u8, 58#u8])

/-- `IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )` -/
def IPvFuture (s : Bytes) : Prop :=
  ∃ v version rest, (v.val = 118 ∨ v.val = 86) ∧ version ≠ [] ∧ (∀ b ∈ version, hexdig b) ∧
    rest ≠ [] ∧ (∀ b ∈ rest, unreserved b ∨ subDelim b ∨ b.val = 58) ∧
    s = [v] ++ version ++ [46#u8] ++ rest

/-- `IP-literal = "[" ( IPv6address / IPvFuture ) "]"` -/
def IPLiteral (s : Bytes) : Prop :=
  ∃ inner, (IPv6address inner ∨ IPvFuture inner) ∧ s = [91#u8] ++ inner ++ [93#u8]

/-- `reg-name = *( unreserved / pct-encoded / sub-delims )` -/
def RegName (s : Bytes) : Prop := Run (fun b => unreserved b ∨ subDelim b) s

/-- `host = IP-literal / IPv4address / reg-name` -/
def Host (s : Bytes) : Prop := IPLiteral s ∨ IPv4address s ∨ RegName s

/-- `authority = [ userinfo "@" ] host [ ":" port ]` with `port = *DIGIT`. -/
def Authority (s : Bytes) : Prop :=
  ∃ user host port, s = user ++ host ++ port ∧
    (user = [] ∨ ∃ info, Userinfo info ∧ user = info ++ [64#u8]) ∧ Host host ∧
    (port = [] ∨ ∃ digits, (∀ b ∈ digits, digit b) ∧ port = 58#u8 :: digits)

/-- `segment = *pchar` -/
def Segment (s : Bytes) : Prop := Run pcharPlain s

/-- `segment-nz = 1*pchar` -/
def SegmentNz (s : Bytes) : Prop := s ≠ [] ∧ Segment s

/-- `*( "/" segment )`, which is also `path-abempty`. -/
def PathAbempty (s : Bytes) : Prop :=
  ∃ segments : List Bytes, (∀ segment ∈ segments, Segment segment) ∧
    s = segments.flatMap (fun segment => 47#u8 :: segment)

/-- `path-absolute = "/" [ segment-nz *( "/" segment ) ]` -/
def PathAbsolute (s : Bytes) : Prop :=
  s = [47#u8] ∨ ∃ first rest, SegmentNz first ∧ PathAbempty rest ∧ s = 47#u8 :: first ++ rest

/-- `path-rootless = segment-nz *( "/" segment )` -/
def PathRootless (s : Bytes) : Prop :=
  ∃ first rest, SegmentNz first ∧ PathAbempty rest ∧ s = first ++ rest

/-- `hier-part = "//" authority path-abempty / path-absolute / path-rootless / path-empty` -/
def HierPart (s : Bytes) : Prop :=
  (∃ authority path, Authority authority ∧ PathAbempty path ∧
    s = [47#u8, 47#u8] ++ authority ++ path) ∨
  PathAbsolute s ∨ PathRootless s ∨ s = []

/-- `query = *( pchar / "/" / "?" )`, and `fragment` has the same form. -/
def Query (s : Bytes) : Prop := Run (fun b => pcharPlain b ∨ b.val = 47 ∨ b.val = 63) s

/-- `URI = scheme ":" hier-part [ "?" query ] [ "#" fragment ]` -/
def Uri (s : Bytes) : Prop :=
  ∃ scheme hier query fragment, Scheme scheme ∧ HierPart hier ∧
    (query = [] ∨ ∃ body, Query body ∧ query = 63#u8 :: body) ∧
    (fragment = [] ∨ ∃ body, Query body ∧ fragment = 35#u8 :: body) ∧
    s = scheme ++ [58#u8] ++ hier ++ query ++ fragment

end Rfc3986

/-- The `URI` production of RFC 3986 §3, which RFC 7519 §2 names. -/
abbrev Uri3986 : Bytes → Prop := Rfc3986.Uri

/-- RFC 7519 §2. The URI predicate is the URI grammar in RFC 3986 §3, `Uri3986`.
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
    (algorithm supports : Bytes → Prop) (critical : CriticalChoice)
    (validate : Object → Bytes → Bytes → Prop)
    (wire payload : Bytes) : Prop :=
  ∃ encodedHeader encodedPayload encodedSignature header signature rawMembers members,
    dot ∉ encodedHeader ∧ dot ∉ encodedPayload ∧ dot ∉ encodedSignature ∧
    wire = encodedHeader ++ [dot] ++ encodedPayload ++ [dot] ++ encodedSignature ∧
    decode64 encodedHeader header ∧ protectedObject header rawMembers ∧
    resolveMembers policy rawMembers = some members ∧ CompactHeader algorithm supports members ∧
    critical.Holds members ∧ decode64 encodedPayload payload ∧ decode64 encodedSignature signature ∧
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

/-- RFC 7797 §7: a JWT never uses `b64` with the value `false`. The value
of `b64` is a JSON boolean with default `true` (RFC 7797 §3), so a JWT
header has no `b64` member or has `b64` set to `true`. -/
def JwtEncodedPayload (members : Object) : Prop :=
  lookup (utf8 "b64") members = none ∨ lookup (utf8 "b64") members = some (.bool true)

/-- RFC 7519 §7.2 direct signed compact JWT validation, with steps 9 and 10
as erratum 8225 corrects them (owner, 2026-11-20: "follow erratum"). Step 7:
the Message is the base64url decoding of the JWS Payload (`message`, which
`CompactValidation` decodes). Corrected step 9: "Verify that the resulting
octet sequence is a UTF-8-encoded representation of a completely valid JSON
object conforming to RFC 7159 [RFC7159]; let the JWT Claims Set be this JSON
object." There is no second base64url decoding: the claims object is the
decoded JWS Payload. The printed step 9 is quoted above with the erratum;
`rfc7519_section_3_1_payload` shows RFC 7519's own example reads this way.
`claimsObject` recognizes a complete UTF-8 claims object with its original
name occurrences. The recipient chooses the two duplicate policies and clock
allowances. `uri3986` represents the URI grammar used by `StringOrURI`. -/
def DirectSignedJwtValidation (decode64 : Bytes → Bytes → Prop)
    (protectedObject claimsObject : Bytes → Object → Prop)
    (headerPolicy claimsPolicy : DuplicatePolicy)
    (algorithm supports : Bytes → Prop) (critical : CriticalChoice)
    (validate : Object → Bytes → Bytes → Prop)
    (uri3986 : Bytes → Prop) (recipient : Bytes) (now expLeeway nbfLeeway : Rat)
    (wire : Bytes) (claims : Claims) : Prop :=
  ∃ message rawClaims members,
    CompactValidation decode64 protectedObject headerPolicy algorithm supports critical
      (fun header signingInput signature =>
        DirectJwtContent header ∧ JwtEncodedPayload header ∧
          validate header signingInput signature) wire message ∧
    claimsObject message rawClaims ∧ resolveMembers claimsPolicy rawClaims = some members ∧
    ClaimsGrammar members claims ∧ ClaimsValidWithLeeway uri3986 recipient now expLeeway nbfLeeway claims

/-- RFC 7519 §7.2 direct signed JWT validation with StringOrURI read
against the RFC 3986 `URI` production, as RFC 7519 §2 requires. -/
def SignedJwtValidation (decode64 : Bytes → Bytes → Prop)
    (protectedObject claimsObject : Bytes → Object → Prop)
    (headerPolicy claimsPolicy : DuplicatePolicy)
    (algorithm supports : Bytes → Prop) (critical : CriticalChoice)
    (validate : Object → Bytes → Bytes → Prop)
    (recipient : Bytes) (now expLeeway nbfLeeway : Rat) (wire : Bytes) (claims : Claims) : Prop :=
  DirectSignedJwtValidation decode64 protectedObject claimsObject headerPolicy claimsPolicy
    algorithm supports critical validate Uri3986 recipient now expLeeway nbfLeeway wire claims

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

/-- RFC 7517 §5: "The JSON object MUST have a "keys" member, with its value
being an array of JWKs." JWK Set parsers reject duplicate member names or
keep the last one, and ignore members they do not understand. `keyArray`
recognizes an array of JSON objects and gives each element's member
occurrences in array order (§5.1). -/
def JwkSetValidation (policy : DuplicatePolicy) (keyArray : Value → List Object → Prop)
    (rawMembers : Object) (rawKeys : List Object) : Prop :=
  ∃ members value, resolveMembers policy rawMembers = some members ∧
    lookup (utf8 "keys") members = some value ∧ keyArray value rawKeys

/-- RFC 7517 §5: "Implementations SHOULD ignore JWKs within a JWK Set that
use "kty" (key type) values that are not understood by them, that are
missing required members, or for which values are out of the supported
ranges." The Ed25519 keys a set offers are its elements that pass JWK
validation. The other elements do not make the set invalid. -/
def JwkSetEd25519Key (policy : DuplicatePolicy) (encode64 : Bytes → Bytes)
    (rawKeys : List Object) (publicKey : Bytes) : Prop :=
  ∃ rawKey ∈ rawKeys, JwkValidation policy encode64 rawKey publicKey none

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

end

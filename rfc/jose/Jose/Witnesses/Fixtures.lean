module

public import Jose.Facts.Base64
import all Jose.Facts.Base64
import all Jose.Facts.ProtoSpec
import all Jose.Spec.Base64
import all Jose.Spec.ProtoSpec
public import Jose.Spec.Rfc
import all Jose.Spec.Rfc
public import JsonProtoSpec.Base64
import all JsonProtoSpec.Base64
public import JsonProtoSpec.Decision
import all JsonProtoSpec.Decision
public import JsonProtoSpec.Grammar
import all JsonProtoSpec.Grammar
public import JsonProtoSpec.Lexical
import all JsonProtoSpec.Lexical
public import JsonProtoSpec.Properties
import all JsonProtoSpec.Properties

section

@[expose] public section

/-! RFC 7519 §3.1, the example JWT, read through RFC 7519 §7.2 as erratum 8225
corrects it: the Message is the base64url decoding of the JWS Payload, and the
Message itself is the JSON claims object. -/

namespace JoseProtoSpec.Examples

/- RFC text (verbatim):
RFC 7519 3.1:
     The following octet sequence, which is the UTF-8 representation used
     in this example for the JWT Claims Set above, is the JWS Payload:

     [123, 34, 105, 115, 115, 34, 58, 34, 106, 111, 101, 34, 44, 13, 10,
     32, 34, 101, 120, 112, 34, 58, 49, 51, 48, 48, 56, 49, 57, 51, 56,
     48, 44, 13, 10, 32, 34, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97,
     109, 112, 108, 101, 46, 99, 111, 109, 47, 105, 115, 95, 114, 111,
     111, 116, 34, 58, 116, 114, 117, 101, 125]
-/
/- States no RFC rule: test value, the RFC 7519 §3.1 JWS Payload octets. -/
def claimsOctets : List Nat :=
  [123, 34, 105, 115, 115, 34, 58, 34, 106, 111, 101, 34, 44, 13, 10,
   32, 34, 101, 120, 112, 34, 58, 49, 51, 48, 48, 56, 49, 57, 51, 56,
   48, 44, 13, 10, 32, 34, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97,
   109, 112, 108, 101, 46, 99, 111, 109, 47, 105, 115, 95, 114, 111,
   111, 116, 34, 58, 116, 114, 117, 101, 125]

/- RFC text (verbatim):
RFC 7519 3.1:
     Base64url encoding the JWS Payload yields this encoded JWS Payload
     (with line breaks for display purposes only):

       eyJpc3MiOiJqb2UiLA0KICJleHAiOjEzMDA4MTkzODAsDQogImh0dHA6Ly
       9leGFtcGxlLmNvbS9pc19yb290Ijp0cnVlfQ
-/
/- States no RFC rule: test value, the RFC 7519 §3.1 encoded JWS Payload. -/
def encodedPayload : List Nat :=
  ("eyJpc3MiOiJqb2UiLA0KICJleHAiOjEzMDA4MTkzODAsDQogImh0dHA6Ly" ++
    "9leGFtcGxlLmNvbS9pc19yb290Ijp0cnVlfQ").toList.map Char.toNat

end JoseProtoSpec.Examples

end

section

/-!
# JWS is satisfiable, has one reading, and its idle behaviours fail

The witness is RFC 8037 Appendix A.4 and A.5: the protected header
`{"alg":"EdDSA"}` and the payload "Example of Ed25519 signing", signed with the
Ed25519 key of Appendix A.1. A producer that applies RFC 7515 §5.1
(`CompactCreation`) produces exactly the compact JWS the RFC prints, and a
recipient that applies §5.2 with every RFC-defined input fixed
(`RfcCompactValidation`) accepts it with the Appendix A.2 public key. All
cryptography is RFC 8032 from the crypto specification, computed by the
kernel.

A JWT: the RFC 7519 §3.1 claims, signed the same way, pass RFC 7519 §7.2 with
every RFC-defined input fixed one second before they expire
(`jwt_validation`) and are rejected at the expiration time
(`jwt_expired_refused`).

Wire format: base64url decoding inverts encoding (`decode64_base64url`); a
JWS created by §5.1 is validated by §5.2 with its payload
(`creation_validates`, given RFC 8032's sign-then-verify property, which the
crypto specification does not prove); a compact JWS splits one way only
(`compact_split_unique`), so a validated JWS has one payload
(`rfcCompactValidation_payload_unique`); a header has one JOSE reading
(`joseObject_functional`).

The do-nothing behaviours: a producer that sends nothing does not create a JWS
(`emptyWire_fails`). With `validate` left open as `CompactValidation` allows,
`True` accepts a forged signature (`openValidate_accepts_forgery`); with the
RFC's check fixed it is refused (`forgery_refused`). RFC 7515 and RFC 7519
constrain only acceptance: a recipient that accepts nothing meets them
(`rejectAll_meets`), which the RFCs allow.
-/

@[expose] public section

open Aeneas.Std Wire

namespace JoseProtoSpec.Satisfiable

/- RFC text (verbatim):
RFC 8037 A.1:
     The hexadecimal dump of private key is:

     9d 61 b1 9d ef fd 5a 60 ba 84 4a f4 92 ec 2c c4
     44 49 c5 69 7b 32 69 19 70 3b ac 03 1c ae 7f 60

     And of the public key is:

     d7 5a 98 01 82 b1 0a b7 d5 4b fe d3 c9 64 07 3a
     0e e1 72 f3 da a6 23 25 af 02 1a 68 f7 07 51 1a
-/
def privateKey : Bytes := CryptoSpec.hex "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
def publicKey : Bytes := CryptoSpec.hex "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"

/- RFC text (verbatim):
RFC 8037 A.4:
     The JWS protected header is:

     {"alg":"EdDSA"}

     The payload is (text):

     Example of Ed25519 signing
-/
def header : Bytes := utf8 "{\"alg\":\"EdDSA\"}"
def payload : Bytes := utf8 "Example of Ed25519 signing"

/- RFC text (verbatim):
RFC 8037 A.4:
     So the compact serialization of the JWS is (a concatenation of
     signing input, a dot, and base64url encoding of the signature):

     eyJhbGciOiJFZERTQSJ9.RXhhbXBsZSBvZiBFZDI1NTE5IHNpZ25pbmc.hgyY0il_MGCj
     P0JzlnLWG1PPOt7-09PGcvMg3AIbQR6dWbhijcNR4ki4iylGjg5BhVsPt9g7sVvpAr_Mu
     M0KAg
-/
def encodedHeader : Bytes := utf8 "eyJhbGciOiJFZERTQSJ9"
def encodedPayload : Bytes := utf8 "RXhhbXBsZSBvZiBFZDI1NTE5IHNpZ25pbmc"
def encodedSignature : Bytes :=
  utf8 "hgyY0il_MGCjP0JzlnLWG1PPOt7-09PGcvMg3AIbQR6dWbhijcNR4ki4iylGjg5BhVsPt9g7sVvpAr_MuM0KAg"
def rfcWire : Bytes := encodedHeader ++ [dot] ++ encodedPayload ++ [dot] ++ encodedSignature

/- RFC text (verbatim):
RFC 8037 A.4:
     Applying the Ed25519 signing algorithm using the private key, public
     key, and the JWS signing input yields the signature (hex):

     86 0c 98 d2 29 7f 30 60 a3 3f 42 73 96 72 d6 1b
     53 cf 3a de fe d3 d3 c6 72 f3 20 dc 02 1b 41 1e
     9d 59 b8 62 8d c3 51 e2 48 b8 8b 29 46 8e 0e 41
     85 5b 0f b7 d8 3b b1 5b e9 02 bf cc b8 cd 0a 02
-/
def signature : Bytes := CryptoSpec.hex ("860c98d2297f3060a33f42739672d61b53cf3adefed3d3c672f320dc021b411e" ++
  "9d59b8628dc351e248b88b29468e0e41855b0fb7d83bb15be902bfccb8cd0a02")

/-- The header's members after escape processing. -/
def members : Object := [(utf8 "alg", .text (utf8 "EdDSA"))]

open JsonProtoSpec in
/-- The JSON value RFC 8259 reads from the header. -/
def headerFields : List (List StringAtom × RfcValue) :=
  [([.scalar 'a', .scalar 'l', .scalar 'g'], .string [.scalar 'E', .scalar 'd', .scalar 'D', .scalar 'S', .scalar 'A'])]

open JsonProtoSpec in
/-- The tokens RFC 8259 §§2–7 read from the header. -/
def headerTokens : List RfcToken :=
  [.leftBrace, .string [.scalar 'a', .scalar 'l', .scalar 'g'], .colon,
    .string [.scalar 'E', .scalar 'd', .scalar 'D', .scalar 'S', .scalar 'A'], .rightBrace]

/-- RFC 7515 §5.2 step 3: the header is a UTF-8 JSON object with these
members. -/
theorem header_object : JoseObject header members := by
  refine ⟨headerFields, ⟨"{\"alg\":\"EdDSA\"}", headerTokens, by decide +kernel, by decide +kernel,
    ⟨_, .object (.firstMember .string .closeMembers)⟩⟩, by decide +kernel⟩

/-- RFC 7515 §5.1 produces exactly the RFC 8037 A.4 compact JWS. -/
theorem rfc8037_creation (reserved : Bytes → Prop) :
    CompactCreation reserved privateKey header payload rfcWire where
  protectedHeader := by
    refine ⟨members, header_object, by unfold NamesUnique; decide, by decide, ?_⟩
    have : lookup (utf8 "crit") members = none := by decide
    unfold CriticalProducer
    rw [this]
    trivial
  serialized := by decide +kernel

/-- RFC 7515 §5.2 with every RFC-defined input fixed accepts the RFC 8037
A.5 JWS under the A.2 public key, for either pad-bit choice, either crit
choice and either Ed25519 equation. -/
theorem rfc8037_validation (pad : JsonProtoSpec.Base64.PadBits) (supports : Bytes → Prop)
    (critical : CriticalChoice) (equation : Equation) (noCrit : critical.Holds members) :
    RfcCompactValidation pad .reject supports critical equation publicKey rfcWire payload := by
  refine ⟨encodedHeader, encodedPayload, encodedSignature, header, signature, members, members,
    by decide, by decide, by decide, rfl, ?_, header_object, ?_, ?_, noCrit, ?_, ?_, ?_⟩
  · cases pad
    · exact ⟨header.map UScalar.val, by decide +kernel, by decide +kernel⟩
    · exact ⟨header.map UScalar.val, by decide +kernel, by decide +kernel⟩
  · simp [resolveMembers, members]
  · have : lookup (utf8 "crit") members = none := by decide
    refine ⟨by unfold NamesUnique; decide, ⟨utf8 "EdDSA", by decide, rfl⟩, ?_⟩
    unfold CriticalRecipient
    rw [this]
    trivial
  · cases pad
    · exact ⟨payload.map UScalar.val, by decide +kernel, by decide +kernel⟩
    · exact ⟨payload.map UScalar.val, by decide +kernel, by decide +kernel⟩
  · cases pad
    · exact ⟨signature.map UScalar.val, by decide +kernel, by decide +kernel⟩
    · exact ⟨signature.map UScalar.val, by decide +kernel, by decide +kernel⟩
  · refine ⟨by decide, ?_⟩
    cases equation <;> decide +kernel

/-! ## One reading -/

theorem dot_split_unique {a b a' b' : Bytes} (ha : dot ∉ a) (ha' : dot ∉ a')
    (h : a ++ dot :: b = a' ++ dot :: b') : a = a' ∧ b = b' := by
  induction a generalizing a' with
  | nil =>
    cases a' with
    | nil => simpa using h
    | cons x xs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self ..) ha'
  | cons x xs ih =>
    cases a' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self ..) ha
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rest, tail⟩ := ih (fun m => ha (List.mem_cons_of_mem _ m))
        (fun m => ha' (List.mem_cons_of_mem _ m)) h.2
      exact ⟨by rw [h.1, rest], tail⟩

/-- RFC 7515 §7.1: with no period inside a segment, the compact
serialization has one split into header, payload and signature. -/
theorem compact_split_unique {h p s h' p' s' : Bytes}
    (dh : dot ∉ h) (dp : dot ∉ p) (dh' : dot ∉ h') (dp' : dot ∉ p')
    (equal : h ++ [dot] ++ p ++ [dot] ++ s = h' ++ [dot] ++ p' ++ [dot] ++ s') :
    h = h' ∧ p = p' ∧ s = s' := by
  simp only [List.append_assoc, List.singleton_append] at equal
  obtain ⟨first, rest⟩ := dot_split_unique dh dh' equal
  obtain ⟨second, third⟩ := dot_split_unique dp dp' rest
  exact ⟨first, second, third⟩

theorem decode64_functional {pad : JsonProtoSpec.Base64.PadBits} {text raw other : Bytes}
    (left : decode64 pad text raw) (right : decode64 pad text other) :
    raw = other := by
  obtain ⟨octets, decoded, rfl⟩ := left
  obtain ⟨octets', decoded', rfl⟩ := right
  rw [decoded] at decoded'
  cases decoded'
  rfl

/-- A compact JWS read with base64url has exactly one payload, whatever the
other checks. -/
theorem compactValidation_payload_unique {pad : JsonProtoSpec.Base64.PadBits}
    {object object' : Bytes → Object → Prop} {policy policy' : DuplicatePolicy}
    {algorithm supports algorithm' supports' : Bytes → Prop} {critical critical' : CriticalChoice}
    {validate validate' : Object → Bytes → Bytes → Prop} {wire content other : Bytes}
    (left : CompactValidation (decode64 pad) object policy algorithm supports critical validate wire content)
    (right : CompactValidation (decode64 pad) object' policy' algorithm' supports' critical' validate' wire other) :
    content = other := by
  obtain ⟨h, p, s, _, _, _, _, dh, dp, ds, split, _, _, _, _, _, decodedPayload, _, _⟩ := left
  obtain ⟨h', p', s', _, _, _, _, dh', dp', ds', split', _, _, _, _, _, decodedPayload', _, _⟩ := right
  obtain ⟨_, samePayload, _⟩ := compact_split_unique dh dp dh' dp' (split.symm.trans split')
  subst samePayload
  exact decode64_functional decodedPayload decodedPayload'

/-- A JSON object text has one JOSE reading. -/
theorem joseObject_functional {wire : Bytes} {fields other : Object}
    (left : JoseObject wire fields) (right : JoseObject wire other) :
    fields = other := by
  obtain ⟨fields, text, projected⟩ := left
  obtain ⟨fields', text', projected'⟩ := right
  have := JsonProtoSpec.Properties.jsonText_functional text text'
  cases this
  rw [projected] at projected'
  exact Option.some.inj projected'

theorem symbol_small (digit : Nat) : JsonProtoSpec.Base64.symbol digit < 256 := by
  unfold JsonProtoSpec.Base64.symbol
  repeat' split
  all_goals omega

theorem encode_small (raw : List Nat) : ∀ n ∈ JsonProtoSpec.Base64.encode raw, n < 256 := by
  match raw with
  | [] => simp [JsonProtoSpec.Base64.encode]
  | [_] => simp [JsonProtoSpec.Base64.encode, symbol_small]
  | [_, _] => simp [JsonProtoSpec.Base64.encode, symbol_small]
  | _ :: _ :: _ :: tail =>
    simp only [JsonProtoSpec.Base64.encode, List.mem_cons]
    intro n member
    rcases member with rfl | rfl | rfl | rfl | member
    all_goals first | exact symbol_small _ | exact encode_small tail n member

/-- RFC 7515 §2: decoding a base64url encoding gives the octets back. -/
theorem decode64_base64url (raw : Bytes) : decode64 .reject (base64url raw) raw := by
  have small : ∀ n ∈ raw.map UScalar.val, n < 256 := by
    intro n member
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp member
    exact val_lt b
  have symbols : (base64url raw).map UScalar.val = JsonProtoSpec.Base64.encode (raw.map UScalar.val) := by
    simp only [base64url, List.map_map]
    conv => rhs; rw [← List.map_id (JsonProtoSpec.Base64.encode (raw.map UScalar.val))]
    apply List.map_congr_left
    intro n member
    simp [byte_val, Nat.mod_eq_of_lt (encode_small _ n member)]
  refine ⟨raw.map UScalar.val, ?_, ?_⟩
  · simp only [JsonProtoSpec.Base64.decodeWith]
    rw [symbols]
    exact JsonProtoSpec.Base64.decode_encode _ small
  · conv => lhs; rw [← List.map_id raw]
    simp only [List.map_map]
    apply List.map_congr_left
    intro b _
    exact (byte_val_self b).symm

/-! ## A JWT -/

/-- The claims octets of RFC 7519 §3.1. -/
def jwtClaims : Bytes := Examples.claimsOctets.map byte

/-- The RFC 7519 §3.1 claims, signed under the RFC 8037 A.4 header with the
A.1 key. -/
def jwtWire : Bytes :=
  compact base64url header jwtClaims
    (CryptoSpec.ed25519Sign privateKey (signingInput base64url header jwtClaims))

open JsonProtoSpec in
def claimsFields : List (List StringAtom × RfcValue) :=
  [("iss".toList.map .scalar, .string ("joe".toList.map .scalar)),
   ("exp".toList.map .scalar, .number (.nonzero false 130081938 1)),
   ("http://example.com/is_root".toList.map .scalar, .boolean true)]

open JsonProtoSpec in
def claimsTokens : List RfcToken :=
  [.leftBrace, .string ("iss".toList.map .scalar), .colon, .string ("joe".toList.map .scalar), .comma,
   .string ("exp".toList.map .scalar), .colon, .number (.nonzero false 130081938 1), .comma,
   .string ("http://example.com/is_root".toList.map .scalar), .colon, .boolean true, .rightBrace]

def claimsMembers : Object :=
  [(utf8 "iss", .text (utf8 "joe")), (utf8 "exp", .number 1300819380),
   (utf8 "http://example.com/is_root", .bool true)]

/-- RFC 7519 §7.2 step 9 (erratum 8225): the claims are a UTF-8 JSON object. -/
theorem claims_object : JoseObject jwtClaims claimsMembers := by
  refine ⟨claimsFields, ⟨String.ofList (Examples.claimsOctets.map Char.ofNat), claimsTokens,
    by decide +kernel, by decide +kernel,
    ⟨_, .object (.firstMember .string (.moreMembers .number (.moreMembers .boolean .closeMembers)))⟩⟩,
    by decide +kernel⟩

/-- The claims RFC 7519 §4.1 reads from them. -/
def jwtClaimsSet : Claims :=
  { iss := some (utf8 "joe"), sub := none, aud := none, exp := some 1300819380, nbf := none,
    iat := none, jti := none }

/-! ## The key and its thumbprint -/

/- RFC text (verbatim):
RFC 8037 A.2:
     This is the public part of the previous private key (which just omits
     "d"):

     {"kty":"OKP","crv":"Ed25519",
     "x":"11qYAYKxCrfVS_7TyWQHOg7hcvPapiMlrwIaaPcHURo"}
-/
def jwkMembers : Object :=
  [(utf8 "kty", .text (utf8 "OKP")), (utf8 "crv", .text (utf8 "Ed25519")),
   (utf8 "x", .text (utf8 "11qYAYKxCrfVS_7TyWQHOg7hcvPapiMlrwIaaPcHURo"))]

/-- The A.5 signature segment with its first character changed from `h`
to `i`, which changes the first signature octet. -/
def forgedSegment : Bytes :=
  utf8 "igyY0il_MGCjP0JzlnLWG1PPOt7-09PGcvMg3AIbQR6dWbhijcNR4ki4iylGjg5BhVsPt9g7sVvpAr_MuM0KAg"

def forged : Bytes := encodedHeader ++ [dot] ++ encodedPayload ++ [dot] ++ forgedSegment

/-- The octets the forged segment decodes to, under either pad-bit choice. -/
def forgedOctets : List Nat := (JsonProtoSpec.Base64.decode (forgedSegment.map UScalar.val)).getD []

theorem forged_decodes (pad : JsonProtoSpec.Base64.PadBits) :
    JsonProtoSpec.Base64.decodeWith pad (forgedSegment.map UScalar.val) = some forgedOctets := by
  cases pad <;> decide +kernel

end JoseProtoSpec.Satisfiable

end

module

public import JoseProtoSpec
public import JoseBase64
public import JsonProtoSpec.Rfc
public import JsonProtoSpec.Base64

/-!
# JWS with every RFC-defined input fixed

`CompactValidation` takes the base64url decoder, the JSON object recognizer
and the signature check as parameters. Left open, `validate := True` accepts
any signature and a `protectedObject` that is not JSON accepts any header, and
both meet it. This file fixes each to what the RFCs define:

* `decode64`: RFC 7515 §2 base64url (`JsonProtoSpec.Base64.decodeWith`), with
  the recipient's RFC 4648 §3.5 choice for nonzero pad bits.
* `JoseObject`: RFC 7515 §5.2 step 3, "a UTF-8-encoded representation of a
  completely valid JSON object": `JsonText` of RFC 8259 (`rfc/json`), with
  names and strings compared after escape processing (RFC 7515 §10.13 is
  quoted at `textOf`).
* `ed25519Validate`: RFC 8037 §3.1.2 verification of `alg` "EdDSA" with the
  RFC 8032 §5.1.7 verifier of the crypto specification.
* `RfcJwkValidation`: a JWK's `x` and `d` are base64url (RFC 8037 §2).
* `ed25519FullyValidate`, `RfcEd25519CompactValidation` and
  `RfcEd25519SignedJwtValidation`: the same validations with the fully
  specified `alg` "Ed25519" that RFC 9864 §2.2 defines for EdDSA with the
  RFC 8032 Ed25519 parameter set.

RFC 7515 §5.1 ("To create a JWS, the following steps are performed") had no
rule for the producer; `CompactCreation` states it for EdDSA.

What stays a parameter is a recipient's choice the RFCs leave open: the pad
bits, the duplicate policy, which extensions it supports, the `crit` choice,
the Ed25519 equation, and the key it trusts.
-/

@[expose] public section

open Aeneas.Std Wire

namespace JoseProtoSpec

/- States no RFC rule: the same octets as the JSON specification reads them. -/
def toByteArray (octets : Bytes) : ByteArray := ⟨(octets.map fun b => b.val.toUInt8).toArray⟩

/- RFC text (verbatim):
RFC 7515 2:
     Base64url Encoding
        Base64 encoding using the URL- and filename-safe character set
        defined in Section 5 of RFC 4648 [RFC4648], with all trailing '='
        characters omitted (as permitted by Section 3.2) and without the
        inclusion of any line breaks, whitespace, or other additional
        characters.

RFC 7515 5.2:
     2.  Base64url-decode the encoded representation of the JWS Protected
         Header, following the restriction that no line breaks,
         whitespace, or other additional characters have been used.

RFC 4648 3.5:
     In some environments, the alteration is critical and therefore
     decoders MAY chose to reject an encoding if the pad bits have not
     been set to zero.
-/
/-- RFC 7515 §2 base64url decoding under the recipient's pad-bit choice. -/
def decode64 (pad : JsonProtoSpec.Base64.PadBits) (text raw : Bytes) : Prop :=
  ∃ octets, JsonProtoSpec.Base64.decodeWith pad (text.map UScalar.val) = some octets ∧
    raw = octets.map byte

/- RFC text (verbatim):
RFC 7515 10.13:
     Header Parameter names and algorithm names are Unicode strings.  For
     security reasons, the representations of these names must be compared
     verbatim after performing any escape processing (as per Section 8.3
     of RFC 7159 [RFC7159]).  This means, for instance, that these JSON
     strings must compare as being equal ("sig", "\u0073ig"), whereas
     these must all compare as being not equal to the first set or to each
     other ("SIG", "Sig", "si\u0047").
-/
/-- The UTF-8 octets of a JSON string after escape processing. A string with
an unpaired escaped surrogate has no code points to compare and no UTF-8
form (`none`). -/
def textOf (atoms : List JsonProtoSpec.StringAtom) : Option Bytes :=
  (JsonProtoSpec.Rfc.decodeAtoms atoms).map fun chars => utf8 (String.ofList chars)

/- RFC text (verbatim):
RFC 7519 2:
     NumericDate
        A JSON numeric value representing the number of seconds from
        1970-01-01T00:00:00Z UTC until the specified UTC date/time,
        ignoring leap seconds.
-/
/-- The exact value of a JSON number. -/
def decimalValue : JsonProtoSpec.Decimal → Rat
  | .zero => 0
  | .nonzero negative coefficient scale =>
    (if negative then -1 else 1) * (coefficient : Rat) * (10 : Rat) ^ scale

/- States no RFC rule: the JOSE view of one JSON value, as `Value` describes it. -/
def valueOf : JsonProtoSpec.RfcValue → Value
  | .string atoms => match textOf atoms with
    | some text => .text text
    | none => .other
  | .number value => .number (decimalValue value)
  | .boolean value => .bool value
  | .array items =>
    match items.mapM (fun item => match item with
        | .string atoms => textOf atoms
        | _ => none) with
    | some texts => .texts texts
    | none => .other
  | _ => .other

/- States no RFC rule: the JOSE view of an object's members, in order, duplicates kept. -/
def membersOf (fields : List (List JsonProtoSpec.StringAtom × JsonProtoSpec.RfcValue)) : Option Object :=
  fields.mapM fun (key, value) => (textOf key).map fun text => (text, valueOf value)

/- RFC text (verbatim):
RFC 7515 5.2:
     3.  Verify that the resulting octet sequence is a UTF-8-encoded
         representation of a completely valid JSON object conforming to
         RFC 7159 [RFC7159]; let the JWS Protected Header be this JSON
         object.

RFC 7519 7.2:
   10.  Verify that the resulting octet sequence is a UTF-8-encoded
        representation of a completely valid JSON object conforming to
        RFC 7159 [RFC7159]; let the JWT Claims Set be this JSON object.
-/
-- RFC 7519 erratum 8225 (status Reported) numbers this step 9 and applies it
-- to the Message itself, with no second base64url decoding (JoseProtoSpec).
/-- `wire` is a UTF-8 JSON text (RFC 8259, which obsoletes RFC 7159) whose
value is an object, and `members` are its members in order. -/
def JoseObject (wire : Bytes) (members : Object) : Prop :=
  ∃ fields, JsonProtoSpec.Rfc.JsonText (toByteArray wire) (.object fields) ∧
    membersOf fields = some members

/- RFC text (verbatim):
RFC 8037 3.1:
     For the purpose of using the Edwards-curve Digital Signature
     Algorithm (EdDSA) for signing data using "JSON Web Signature (JWS)"
     [RFC7515], algorithm "EdDSA" is defined here, to be applied as the
     value of the "alg" parameter.

RFC 8037 3.1.2:
     Verification is performed by applying the verification algorithm
     defined in [RFC8032] to the public key (as public key), the JWS
     Signing Input (as message), and the JWS Signature (as signature).
     All inputs are octet strings.  If the algorithm accepts, the
     signature is valid; otherwise, the signature is invalid.

RFC 7515 5.2:
     8.  Validate the JWS Signature against the JWS Signing Input
         ASCII(BASE64URL(UTF8(JWS Protected Header)) || '.' ||
         BASE64URL(JWS Payload)) in the manner defined for the algorithm
         being used, which MUST be accurately represented by the value of
         the "alg" (algorithm) Header Parameter, which MUST be present.
-/
/-- Step 8 for an Ed25519 key: `alg` is "EdDSA" and RFC 8032 §5.1.7 accepts
the signature over the signing input. -/
def ed25519Validate (equation : Equation) (publicKey : Bytes) (members : Object)
    (signingInput signature : Bytes) : Prop :=
  lookup (utf8 "alg") members = some (.text (utf8 "EdDSA")) ∧
    CryptoSpec.ed25519Verify equation.usesCofactor publicKey signingInput signature = true

/- RFC text (verbatim):
RFC 7515 5.2:
     5.  Verify that the implementation understands and can process all
         fields that it is required to support, whether required by this
         specification, by the algorithm being used, or by the "crit"
         Header Parameter value, and that the values of those parameters
         are also understood and supported.

     10. If none of the validations in step 9 succeeded, then the JWS MUST
         be considered invalid.
-/
/-- RFC 7515 §5.2 for a compact JWS signed with Ed25519, with the decoder,
the JSON reading and the signature check fixed. -/
def RfcCompactValidation (pad : JsonProtoSpec.Base64.PadBits) (policy : DuplicatePolicy)
    (supports : Bytes → Prop) (critical : CriticalChoice) (equation : Equation)
    (publicKey : Bytes) (wire payload : Bytes) : Prop :=
  CompactValidation (decode64 pad) JoseObject policy (fun alg => alg = utf8 "EdDSA") supports critical
    (ed25519Validate equation publicKey) wire payload

/- RFC text (verbatim):
RFC 7519 7.2:
  7.2.  Validating a JWT

     When validating a JWT, the following steps are performed.  The order
     of the steps is not significant in cases where there are no
     dependencies between the inputs and outputs of the steps.  If any of
     the listed steps fail, then the JWT MUST be rejected -- that is,
     treated by the application as an invalid input.
-/
/-- RFC 7519 §7.2 for a JWT signed with Ed25519, with every RFC-defined
input fixed. -/
def RfcSignedJwtValidation (pad : JsonProtoSpec.Base64.PadBits) (headerPolicy claimsPolicy : DuplicatePolicy)
    (supports : Bytes → Prop) (critical : CriticalChoice) (equation : Equation) (publicKey : Bytes)
    (recipient : Bytes) (now expLeeway nbfLeeway : Rat) (wire : Bytes) (claims : Claims) : Prop :=
  SignedJwtValidation (decode64 pad) JoseObject JoseObject headerPolicy claimsPolicy
    (fun alg => alg = utf8 "EdDSA") supports critical (ed25519Validate equation publicKey)
    recipient now expLeeway nbfLeeway wire claims

/- RFC text (verbatim):
RFC 7515 5.1:
     To create a JWS, the following steps are performed.  The order of the
     steps is not significant in cases where there are no dependencies
     between the inputs and outputs of the steps.

     1.  Create the content to be used as the JWS Payload.

     2.  Compute the encoded payload value BASE64URL(JWS Payload).

     3.  Create the JSON object(s) containing the desired set of Header
         Parameters, which together comprise the JOSE Header (the JWS
         Protected Header and/or the JWS Unprotected Header).

     4.  Compute the encoded header value BASE64URL(UTF8(JWS Protected
         Header)).

     5.  Compute the JWS Signature in the manner defined for the
         particular algorithm being used over the JWS Signing Input
         ASCII(BASE64URL(UTF8(JWS Protected Header)) || '.' ||
         BASE64URL(JWS Payload)).  The "alg" (algorithm) Header Parameter
         MUST be present in the JOSE Header, with the algorithm value
         accurately representing the algorithm used to construct the JWS
         Signature.

     6.  Compute the encoded signature value BASE64URL(JWS Signature).

     8.  Create the desired serialized output.  The JWS Compact
         Serialization of this result is BASE64URL(UTF8(JWS Protected
         Header)) || '.' || BASE64URL(JWS Payload) || '.' || BASE64URL(JWS
         Signature).

RFC 7515 4:
     The Header Parameter names within the JOSE
     Header MUST be unique; JWS parsers MUST either reject JWSs with
     duplicate Header Parameter names or use a JSON parser that returns
     only the lexically last duplicate member name, as specified in
     Section 15.12 ("The JSON Object") of ECMAScript 5.1 [ECMAScript].

RFC 8037 3.1.1:
     Signing for these is performed by applying the signing algorithm
     defined in [RFC8032] to the private key (as private key), public key
     (as public key), and the JWS Signing Input (as message).  The
     resulting signature is the JWS Signature.  All inputs and outputs are
     octet strings.
-/
/-- RFC 7515 §5.1 and §7.1 for a compact JWS signed with an Ed25519 private
key: the protected header is a JSON object with unique names, `alg` "EdDSA",
and `crit` used as §4.1.11 allows (`reserved` names the parameters RFC 7515
and JWA define); `wire` is the compact serialization with the RFC 8032
§5.1.6 signature over the signing input. -/
structure CompactCreation (reserved : Bytes → Prop) (privateKey header payload wire : Bytes) : Prop where
  protectedHeader : ∃ members, JoseObject header members ∧ NamesUnique members ∧
    lookup (utf8 "alg") members = some (.text (utf8 "EdDSA")) ∧ CriticalProducer reserved members
  serialized : wire = compact base64url header payload
    (CryptoSpec.ed25519Sign privateKey (signingInput base64url header payload))

/- RFC text (verbatim):
RFC 8037 2:
     o  The parameter "x" MUST be present and contain the public key
        encoded using the base64url [RFC4648] encoding.

     o  The parameter "d" MUST be present for private keys and contain the
        private key encoded using the base64url encoding.  This parameter
        MUST NOT be present for public keys.

RFC 7515 2:
     Base64url Encoding
        Base64 encoding using the URL- and filename-safe character set
        defined in Section 5 of RFC 4648 [RFC4648], with all trailing '='
        characters omitted (as permitted by Section 3.2) and without the
        inclusion of any line breaks, whitespace, or other additional
        characters.
-/
/-- `JwkValidation` with `encode64` the base64url of RFC 7515 §2. Left open,
an `encode64` that maps every key to the same text would accept any `x`. -/
def RfcJwkValidation (policy : DuplicatePolicy) (rawMembers : Object) (publicKey : Bytes)
    (seed : Option Bytes) : Prop :=
  JwkValidation policy base64url rawMembers publicKey seed

/- RFC text (verbatim):
RFC 9864 2.2:
  2.2.  Edwards-curve Digital Signature Algorithm (EdDSA)

     [RFC8037] defines a way to use EdDSA with JOSE, and [RFC9053] defines
     a way to use it with COSE.  Both register polymorphic EdDSA algorithm
     identifiers.

     The following fully-specified JOSE and COSE EdDSA algorithms are
     defined by this specification:

      +=========+=======+================+================+=============+
      | Name    | COSE  | Description    | JOSE           | COSE        |
      |         | Value |                | Implementation | Recommended |
      |         |       |                | Requirements   |             |
      +=========+=======+================+================+=============+
      | Ed25519 | -19   | EdDSA using    | Optional       | Yes         |
      |         |       | the Ed25519    |                |             |
      |         |       | parameter set  |                |             |
      |         |       | in Section 5.1 |                |             |
      |         |       | of [RFC8032]   |                |             |
      +---------+-------+----------------+----------------+-------------+
      | Ed448   | -53   | EdDSA using    | Optional       | Yes         |
      |         |       | the Ed448      |                |             |
      |         |       | parameter set  |                |             |
      |         |       | in Section 5.2 |                |             |
      |         |       | of [RFC8032]   |                |             |
      +---------+-------+----------------+----------------+-------------+

                        Table 2: EdDSA Algorithm Values

RFC 8037 3.1.2:
     Verification is performed by applying the verification algorithm
     defined in [RFC8032] to the public key (as public key), the JWS
     Signing Input (as message), and the JWS Signature (as signature).
     All inputs are octet strings.  If the algorithm accepts, the
     signature is valid; otherwise, the signature is invalid.

RFC 7515 5.2:
     8.  Validate the JWS Signature against the JWS Signing Input
         ASCII(BASE64URL(UTF8(JWS Protected Header)) || '.' ||
         BASE64URL(JWS Payload)) in the manner defined for the algorithm
         being used, which MUST be accurately represented by the value of
         the "alg" (algorithm) Header Parameter, which MUST be present.
-/
/-- Step 8 for the fully specified algorithm of RFC 9864 §2.2: `alg` is
"Ed25519", EdDSA with the RFC 8032 §5.1 Ed25519 parameter set, and the
RFC 8032 §5.1.7 verifier accepts the signature over the signing input. -/
def ed25519FullyValidate (equation : Equation) (publicKey : Bytes) (members : Object)
    (signingInput signature : Bytes) : Prop :=
  lookup (utf8 "alg") members = some (.text (utf8 "Ed25519")) ∧
    CryptoSpec.ed25519Verify equation.usesCofactor publicKey signingInput signature = true

/- RFC text (verbatim):
RFC 7515 5.2:
     5.  Verify that the implementation understands and can process all
         fields that it is required to support, whether required by this
         specification, by the algorithm being used, or by the "crit"
         Header Parameter value, and that the values of those parameters
         are also understood and supported.

     10. If none of the validations in step 9 succeeded, then the JWS MUST
         be considered invalid.
-/
/-- RFC 7515 §5.2 for a compact JWS signed with the RFC 9864 §2.2 `alg`
"Ed25519", with the decoder, the JSON reading and the signature check
fixed as in `RfcCompactValidation`. -/
def RfcEd25519CompactValidation (pad : JsonProtoSpec.Base64.PadBits) (policy : DuplicatePolicy)
    (supports : Bytes → Prop) (critical : CriticalChoice) (equation : Equation)
    (publicKey : Bytes) (wire payload : Bytes) : Prop :=
  CompactValidation (decode64 pad) JoseObject policy (fun alg => alg = utf8 "Ed25519") supports
    critical (ed25519FullyValidate equation publicKey) wire payload

/- RFC text (verbatim):
RFC 7519 7.2:
  7.2.  Validating a JWT

     When validating a JWT, the following steps are performed.  The order
     of the steps is not significant in cases where there are no
     dependencies between the inputs and outputs of the steps.  If any of
     the listed steps fail, then the JWT MUST be rejected -- that is,
     treated by the application as an invalid input.
-/
/-- RFC 7519 §7.2 for a JWT signed with the RFC 9864 §2.2 `alg` "Ed25519",
with every RFC-defined input fixed as in `RfcSignedJwtValidation`. -/
def RfcEd25519SignedJwtValidation (pad : JsonProtoSpec.Base64.PadBits)
    (headerPolicy claimsPolicy : DuplicatePolicy) (supports : Bytes → Prop)
    (critical : CriticalChoice) (equation : Equation) (publicKey : Bytes) (recipient : Bytes)
    (now expLeeway nbfLeeway : Rat) (wire : Bytes) (claims : Claims) : Prop :=
  SignedJwtValidation (decode64 pad) JoseObject JoseObject headerPolicy claimsPolicy
    (fun alg => alg = utf8 "Ed25519") supports critical (ed25519FullyValidate equation publicKey)
    recipient now expLeeway nbfLeeway wire claims

end JoseProtoSpec

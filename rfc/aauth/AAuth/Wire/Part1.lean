module

public import AAuth.Machines
public import Jose.Facts.ProtoSpec
public import Jose.Spec.Rfc
public import Jose.Facts.Base64
public import SignatureBase.Verification
public import AAuth.SignatureProfile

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

/- States no RFC rule: the octets of an ASCII string. -/
def octets (text : Text) : Wire.Bytes := utf8 (String.ofList text)

/- States no RFC rule: the octets of the exact characters of a wire value. -/
/-- The base as the octets a JOSE signature primitive takes. -/
def wireOctets (bytes : List UInt8) : Wire.Bytes := bytes.map fun b => Wire.byte b.toNat

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.5.1:
  11.5.1.  Common JWT Claims

     Header:

     *  alg: Signing algorithm, per Section 11.3.1.  A fully-specified
        identifier is REQUIRED; Ed25519 is RECOMMENDED.  Implementations
        MUST NOT accept none, the polymorphic EdDSA identifier, or any
        symmetric algorithm.
     *  typ: The token type, aa-<type>+jwt.  A recipient MUST check typ
        before acting on any AAuth JWT Section 13.11.
     *  kid: Key identifier of the issuer's signing key in its JWKS.

     Payload:

     *  iss: The issuer's server identifier Section 11.1.1.
     *  dwk: The issuer's well-known metadata document name, for key
        discovery ([I-D.hardt-httpbis-signature-key]).
     *  jti: Unique token identifier for replay detection, audit, and
        revocation Section 11.12.
     *  iat: Issued-at timestamp.  REQUIRED.  Not a validity check
        Section 11.5.2.
     *  exp: Expiration timestamp.  Lifetime limits are stated per token
        type.
     *  cnf: Confirmation claim ([RFC7800]) with jwk containing the public
        key the token is bound to.  The JWK MUST carry a fully-specified
        alg member Section 11.3.1.  A resource token carries agent_jkt in
        place of cnf Section 6.7.1.
-/
/-- §11.5.1 `typ`: "The token type, aa-<type>+jwt." -/
def typName : TokenKind → String
  | .agent => "aa-agent+jwt"
  | .person => "aa-person+jwt"
  | .resource => "aa-resource+jwt"
  | .auth => "aa-auth+jwt"

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.2:
  11.3.2.  Keying Material

     The signing key is conveyed in the Signature-Key header
     ([I-D.hardt-httpbis-signature-key]).  Agents MUST use the jwt scheme,
     presenting a token that carries their public key in cnf; agents MUST
     NOT use the jwks_uri or hwk scheme for AAuth resource, PS, or AS
     requests.  Which token the agent presents depends on what the
     recipient needs to know.  All three carry the same key in cnf, so

     signature verification is identical.

       +==============+==================================+============+
       | Token        | Presented to                     | Asserts    |
       +==============+==================================+============+
       | Agent token  | the PS and the AP always; a      | which      |
       | Section 5.3  | resource for agent identity and  | agent      |
       |              | resource-managed access          |            |
       +--------------+----------------------------------+------------+
       | Person token | a resource, at its authorization | which      |
       | Section      | endpoint or where it requires    | person     |
       | 7.1.1        | the person's identity            |            |
       +--------------+----------------------------------+------------+
       | Auth token   | a resource, once it has          | what is    |
       | Section 9.4  | authorized the agent             | authorized |
       +--------------+----------------------------------+------------+

                                   Table 13

     A PS, AS, AP, or resource making a signed AAuth request in its own
     right, such as a PS-to-AS token request Section 9.1.1 or a revocation
     Section 11.12, MUST use the jwks_uri scheme.  The id parameter MUST
     be the server's issuer as published in its metadata Section 11.2, and
     dwk MUST be that metadata document's well-known name: aauth-
     person.json, aauth-access.json, aauth-agent.json, or aauth-
     resource.json.

     Signature-Key: sig=jwks_uri;id="https://ps.example";
         dwk="aauth-person.json";kid="key-1"

     The recipient resolves id to the caller's identity, which is the iss
     of every token that server mints.  A resource that acts as an agent
     to reach a downstream resource Section 10.1 signs as an agent: it
     presents its own agent token under the jwt scheme.

     AAuth does not use the hwk scheme; the agent token is the minimum
     AAuth credential.  The jkt-jwt scheme is used only in the agent
     provider's key-refresh ceremony ([I-D.hardt-aauth-bootstrap]).
-/
/-- §11.3.2: the well-known metadata document names. -/
def dwkName : Metadata → String
  | .agent => "aauth-agent.json"
  | .person => "aauth-person.json"
  | .resource => "aauth-resource.json"
  | .access => "aauth-access.json"

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.5.2:
  11.5.2.  Common JWT Verification

     Verify per [RFC7515] and [RFC7519]:

     1.  Decode the JWT header.  Verify typ is the expected type.
     2.  Verify dwk is the expected metadata document name.  Discover the
         issuer's JWKS via {iss}/.well-known/{dwk} per the HTTP Signature
         Keys specification ([I-D.hardt-httpbis-signature-key]) and
         Section 11.4.  Locate the key matching the JWT header kid and
         verify the JWT signature.

     3.  Verify exp is in the future, judged by the verifier's own clock.
         This document defines no tolerance for clock skew on exp.
     4.  Verify iss is a valid server identifier Section 11.1.1.

     iat is not a validity check.  A verifier MAY refuse a token whose iat
     is ahead of its clock by its own policy; the bound SHOULD be its
     signature validity window Section 11.3.4, 60 seconds by default.  A
     verifier that refuses answers clock_skew: in the body for a token
     carried as a request parameter Section 11.9.3, and as Signature-
     Error: error=clock_skew ([I-D.hardt-httpbis-signature-key]) for the
     token in the Signature-Key header.  A verifier MAY use iat to bound
     the age of a token by its own policy; this document defines no such
     bound. exp minus iat MUST NOT exceed the one-hour ceiling of a person
     token Section 7.1.2 or an auth token Section 9.4.1, and SHOULD NOT
     exceed the recommended lifetime of an agent token Section 5.3 or a
     resource token Section 6.7.1.

     The token's own section adds the checks specific to it.  A token
     presented in the Signature-Key header that fails any of these steps
     is a signature failure and is answered per Section 11.3.4; a token
     carried as a request parameter that fails is answered with the
     parameter's own error code Section 11.9.3.

RFC 7515 5.2:
  5.2.  Message Signature or MAC Validation

     When validating a JWS, the following steps are performed.  The order
     of the steps is not significant in cases where there are no
     dependencies between the inputs and outputs of the steps.  If any of
     the listed steps fails, then the signature or MAC cannot be
     validated.

     When there are multiple JWS Signature values, it is an application
     decision which of the JWS Signature values must successfully validate
     for the JWS to be accepted.  In some cases, all must successfully
     validate, or the JWS will be considered invalid.  In other cases,
     only a specific JWS Signature value needs to be successfully
     validated.  However, in all cases, at least one JWS Signature value
     MUST successfully validate, or the JWS MUST be considered invalid.

     1.  Parse the JWS representation to extract the serialized values for
         the components of the JWS.  When using the JWS Compact
         Serialization, these components are the base64url-encoded
         representations of the JWS Protected Header, the JWS Payload, and
         the JWS Signature, and when using the JWS JSON Serialization,
         these components also include the unencoded JWS Unprotected
         Header value.  When using the JWS Compact Serialization, the JWS
         Protected Header, the JWS Payload, and the JWS Signature are
         represented as base64url-encoded values in that order, with each
         value being separated from the next by a single period ('.')
         character, resulting in exactly two delimiting period characters
         being used.  The JWS JSON Serialization is described in
         Section 7.2.

     2.  Base64url-decode the encoded representation of the JWS Protected
         Header, following the restriction that no line breaks,
         whitespace, or other additional characters have been used.

     3.  Verify that the resulting octet sequence is a UTF-8-encoded
         representation of a completely valid JSON object conforming to
         RFC 7159 [RFC7159]; let the JWS Protected Header be this JSON
         object.

     4.  If using the JWS Compact Serialization, let the JOSE Header be
         the JWS Protected Header.  Otherwise, when using the JWS JSON
         Serialization, let the JOSE Header be the union of the members of
         the corresponding JWS Protected Header and JWS Unprotected
         Header, all of which must be completely valid JSON objects.
         During this step, verify that the resulting JOSE Header does not
         contain duplicate Header Parameter names.  When using the JWS

         JSON Serialization, this restriction includes that the same
         Header Parameter name also MUST NOT occur in distinct JSON object
         values that together comprise the JOSE Header.

     5.  Verify that the implementation understands and can process all
         fields that it is required to support, whether required by this
         specification, by the algorithm being used, or by the "crit"
         Header Parameter value, and that the values of those parameters
         are also understood and supported.

     6.  Base64url-decode the encoded representation of the JWS Payload,
         following the restriction that no line breaks, whitespace, or
         other additional characters have been used.

     7.  Base64url-decode the encoded representation of the JWS Signature,
         following the restriction that no line breaks, whitespace, or
         other additional characters have been used.

     8.  Validate the JWS Signature against the JWS Signing Input
         ASCII(BASE64URL(UTF8(JWS Protected Header)) || '.' ||
         BASE64URL(JWS Payload)) in the manner defined for the algorithm
         being used, which MUST be accurately represented by the value of
         the "alg" (algorithm) Header Parameter, which MUST be present.
         See Section 10.6 for security considerations on algorithm
         validation.  Record whether the validation succeeded or not.

     9.  If the JWS JSON Serialization is being used, repeat this process
         (steps 4-8) for each digital signature or MAC value contained in
         the representation.

     10. If none of the validations in step 9 succeeded, then the JWS MUST
         be considered invalid.  Otherwise, in the JWS JSON Serialization
         case, return a result to the application indicating which of the
         validations succeeded and failed.  In the JWS Compact
         Serialization case, the result can simply indicate whether or not
         the JWS was successfully validated.

     Finally, note that it is an application decision which algorithms may
     be used in a given context.  Even if a JWS can be successfully
     validated, unless the algorithm(s) used in the JWS are acceptable to
     the application, it SHOULD consider the JWS to be invalid.
-/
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

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.5.1:
  11.5.1.  Common JWT Claims

     Header:

     *  alg: Signing algorithm, per Section 11.3.1.  A fully-specified
        identifier is REQUIRED; Ed25519 is RECOMMENDED.  Implementations
        MUST NOT accept none, the polymorphic EdDSA identifier, or any
        symmetric algorithm.
     *  typ: The token type, aa-<type>+jwt.  A recipient MUST check typ
        before acting on any AAuth JWT Section 13.11.
     *  kid: Key identifier of the issuer's signing key in its JWKS.

     Payload:

     *  iss: The issuer's server identifier Section 11.1.1.
     *  dwk: The issuer's well-known metadata document name, for key
        discovery ([I-D.hardt-httpbis-signature-key]).
     *  jti: Unique token identifier for replay detection, audit, and
        revocation Section 11.12.
     *  iat: Issued-at timestamp.  REQUIRED.  Not a validity check
        Section 11.5.2.
     *  exp: Expiration timestamp.  Lifetime limits are stated per token
        type.
     *  cnf: Confirmation claim ([RFC7800]) with jwk containing the public
        key the token is bound to.  The JWK MUST carry a fully-specified
        alg member Section 11.3.1.  A resource token carries agent_jkt in
        place of cnf Section 6.7.1.

draft-hardt-oauth-aauth-protocol-11 11.5.2:
  11.5.2.  Common JWT Verification

     Verify per [RFC7515] and [RFC7519]:

     1.  Decode the JWT header.  Verify typ is the expected type.
     2.  Verify dwk is the expected metadata document name.  Discover the
         issuer's JWKS via {iss}/.well-known/{dwk} per the HTTP Signature
         Keys specification ([I-D.hardt-httpbis-signature-key]) and
         Section 11.4.  Locate the key matching the JWT header kid and
         verify the JWT signature.

     3.  Verify exp is in the future, judged by the verifier's own clock.
         This document defines no tolerance for clock skew on exp.
     4.  Verify iss is a valid server identifier Section 11.1.1.

     iat is not a validity check.  A verifier MAY refuse a token whose iat
     is ahead of its clock by its own policy; the bound SHOULD be its
     signature validity window Section 11.3.4, 60 seconds by default.  A
     verifier that refuses answers clock_skew: in the body for a token
     carried as a request parameter Section 11.9.3, and as Signature-
     Error: error=clock_skew ([I-D.hardt-httpbis-signature-key]) for the
     token in the Signature-Key header.  A verifier MAY use iat to bound
     the age of a token by its own policy; this document defines no such
     bound. exp minus iat MUST NOT exceed the one-hour ceiling of a person
     token Section 7.1.2 or an auth token Section 9.4.1, and SHOULD NOT
     exceed the recommended lifetime of an agent token Section 5.3 or a
     resource token Section 6.7.1.

     The token's own section adds the checks specific to it.  A token
     presented in the Signature-Key header that fails any of these steps
     is a signature failure and is answered per Section 11.3.4; a token
     carried as a request parameter that fails is answered with the
     parameter's own error code Section 11.9.3.

RFC 7515 5.2:
  5.2.  Message Signature or MAC Validation

     When validating a JWS, the following steps are performed.  The order
     of the steps is not significant in cases where there are no
     dependencies between the inputs and outputs of the steps.  If any of
     the listed steps fails, then the signature or MAC cannot be
     validated.

     When there are multiple JWS Signature values, it is an application
     decision which of the JWS Signature values must successfully validate
     for the JWS to be accepted.  In some cases, all must successfully
     validate, or the JWS will be considered invalid.  In other cases,
     only a specific JWS Signature value needs to be successfully
     validated.  However, in all cases, at least one JWS Signature value
     MUST successfully validate, or the JWS MUST be considered invalid.

     1.  Parse the JWS representation to extract the serialized values for
         the components of the JWS.  When using the JWS Compact
         Serialization, these components are the base64url-encoded
         representations of the JWS Protected Header, the JWS Payload, and
         the JWS Signature, and when using the JWS JSON Serialization,
         these components also include the unencoded JWS Unprotected
         Header value.  When using the JWS Compact Serialization, the JWS
         Protected Header, the JWS Payload, and the JWS Signature are
         represented as base64url-encoded values in that order, with each
         value being separated from the next by a single period ('.')
         character, resulting in exactly two delimiting period characters
         being used.  The JWS JSON Serialization is described in
         Section 7.2.

     2.  Base64url-decode the encoded representation of the JWS Protected
         Header, following the restriction that no line breaks,
         whitespace, or other additional characters have been used.

     3.  Verify that the resulting octet sequence is a UTF-8-encoded
         representation of a completely valid JSON object conforming to
         RFC 7159 [RFC7159]; let the JWS Protected Header be this JSON
         object.

     4.  If using the JWS Compact Serialization, let the JOSE Header be
         the JWS Protected Header.  Otherwise, when using the JWS JSON
         Serialization, let the JOSE Header be the union of the members of
         the corresponding JWS Protected Header and JWS Unprotected
         Header, all of which must be completely valid JSON objects.
         During this step, verify that the resulting JOSE Header does not
         contain duplicate Header Parameter names.  When using the JWS

         JSON Serialization, this restriction includes that the same
         Header Parameter name also MUST NOT occur in distinct JSON object
         values that together comprise the JOSE Header.

     5.  Verify that the implementation understands and can process all
         fields that it is required to support, whether required by this
         specification, by the algorithm being used, or by the "crit"
         Header Parameter value, and that the values of those parameters
         are also understood and supported.

     6.  Base64url-decode the encoded representation of the JWS Payload,
         following the restriction that no line breaks, whitespace, or
         other additional characters have been used.

     7.  Base64url-decode the encoded representation of the JWS Signature,
         following the restriction that no line breaks, whitespace, or
         other additional characters have been used.

     8.  Validate the JWS Signature against the JWS Signing Input
         ASCII(BASE64URL(UTF8(JWS Protected Header)) || '.' ||
         BASE64URL(JWS Payload)) in the manner defined for the algorithm
         being used, which MUST be accurately represented by the value of
         the "alg" (algorithm) Header Parameter, which MUST be present.
         See Section 10.6 for security considerations on algorithm
         validation.  Record whether the validation succeeded or not.

     9.  If the JWS JSON Serialization is being used, repeat this process
         (steps 4-8) for each digital signature or MAC value contained in
         the representation.

     10. If none of the validations in step 9 succeeded, then the JWS MUST
         be considered invalid.  Otherwise, in the JWS JSON Serialization
         case, return a result to the application indicating which of the
         validations succeeded and failed.  In the JWS Compact
         Serialization case, the result can simply indicate whether or not
         the JWS was successfully validated.

     Finally, note that it is an application decision which algorithms may
     be used in a given context.  Even if a JWS can be successfully
     validated, unless the algorithm(s) used in the JWS are acceptable to
     the application, it SHOULD consider the JWS to be invalid.

RFC 7519 7.2:
  7.2.  Validating a JWT

     When validating a JWT, the following steps are performed.  The order
     of the steps is not significant in cases where there are no
     dependencies between the inputs and outputs of the steps.  If any of
     the listed steps fail, then the JWT MUST be rejected -- that is,
     treated by the application as an invalid input.

     1.   Verify that the JWT contains at least one period ('.')
          character.

     2.   Let the Encoded JOSE Header be the portion of the JWT before the
          first period ('.') character.

     3.   Base64url decode the Encoded JOSE Header following the
          restriction that no line breaks, whitespace, or other additional
          characters have been used.

     4.   Verify that the resulting octet sequence is a UTF-8-encoded
          representation of a completely valid JSON object conforming to
          RFC 7159 [RFC7159]; let the JOSE Header be this JSON object.

     5.   Verify that the resulting JOSE Header includes only parameters
          and values whose syntax and semantics are both understood and
          supported or that are specified as being ignored when not
          understood.

     6.   Determine whether the JWT is a JWS or a JWE using any of the
          methods described in Section 9 of [JWE].

     7.   Depending upon whether the JWT is a JWS or JWE, there are two
          cases:

          *  If the JWT is a JWS, follow the steps specified in [JWS] for
             validating a JWS.  Let the Message be the result of base64url
             decoding the JWS Payload.

          *  Else, if the JWT is a JWE, follow the steps specified in
             [JWE] for validating a JWE.  Let the Message be the resulting
             plaintext.

     8.   If the JOSE Header contains a "cty" (content type) value of
          "JWT", then the Message is a JWT that was the subject of nested
          signing or encryption operations.  In this case, return to Step
          1, using the Message as the JWT.

     9.   Otherwise, base64url decode the Message following the
          restriction that no line breaks, whitespace, or other additional
          characters have been used.

     10.  Verify that the resulting octet sequence is a UTF-8-encoded
          representation of a completely valid JSON object conforming to
          RFC 7159 [RFC7159]; let the JWT Claims Set be this JSON object.

     Finally, note that it is an application decision which algorithms may
     be used in a given context.  Even if a JWT can be successfully
     validated, unless the algorithms used in the JWT are acceptable to
     the application, it SHOULD reject the JWT.
-/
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
      (fun spelled => spelled = octets algorithm) (fun _ => False) .acceptViolations
      (fun protectedHeader message signature =>
        protectedHeader = header ∧ DirectJwtContent protectedHeader ∧ JwtEncodedPayload protectedHeader ∧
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

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.1:
  11.3.1.  Signature Algorithms

     Every party MUST support Ed25519 ([RFC8032]) and SHOULD support
     ES256.  Algorithm identifiers are values from the IANA "JSON Web
     Signature and Encryption Algorithms" registry [IANA.JOSE.Algorithms],
     carried in the alg member of the JWK ([RFC7517]).

     Every key AAuth conveys or references is subject to the Algorithm
     Determination rules of the HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).  In particular:

     *  The alg member MUST be present and MUST be a fully-specified
        identifier, one that determines the signature operation
        completely, including curve and hash.  A verifier MUST reject a
        key whose alg is absent.
     *  The polymorphic EdDSA identifier MUST NOT be used.  Use Ed25519
        (or Ed448), which [RFC9864] registered as its fully-specified
        replacements.
     *  none, any algorithm whose JOSE Implementation Requirement is
        Prohibited, and symmetric algorithms (the oct key type and the
        HS256, HS384, and HS512 identifiers) MUST NOT be used.
     *  A verifier MUST reject a key whose kty or, where present, crv
        disagrees with its alg.

     ES256 is RECOMMENDED where a platform's keys are ECDSA on P-256, such
     as hardware-backed keys whose secure enclave does not offer Ed25519.
     The ML-DSA identifiers registered by [RFC9964] are fully specified
     and are used directly as the alg value.

RFC 8037 2:
  2.  Key Type "OKP"

     A new key type (kty) value "OKP" (Octet Key Pair) is defined for
     public key algorithms that use octet strings as private and public
     keys.  It has the following parameters:

     o  The parameter "kty" MUST be "OKP".

     o  The parameter "crv" MUST be present and contain the subtype of the
        key (from the "JSON Web Elliptic Curve" registry).

     o  The parameter "x" MUST be present and contain the public key
        encoded using the base64url [RFC4648] encoding.

     o  The parameter "d" MUST be present for private keys and contain the
        private key encoded using the base64url encoding.  This parameter
        MUST NOT be present for public keys.

     Note: Do not assume that there is an underlying elliptic curve,
     despite the existence of the "crv" and "x" parameters.  (For
     instance, this key type could be extended to represent Diffie-Hellman
     (DH) algorithms based on hyperelliptic surfaces.)

     When calculating JWK Thumbprints [RFC7638], the three public key
     fields are included in the hash input in lexicographic order: "crv",
     "kty", and "x".
-/
/-- §11.3.1 and RFC 8037 §2 for an Ed25519 key: its JWK is a valid OKP key
    with unique member names, no private part, and an `alg` member that is
    exactly "Ed25519". -/
def Ed25519KeyOnWire (wire : Jose f) (key : Key) : Prop :=
  JwkValidation .reject wire.encode64 (wire.jwkMembers key) (wire.publicKey key) none ∧
    lookup (utf8 "alg") (wire.jwkMembers key) = some (.text (utf8 "Ed25519"))

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 6.7.1:
  6.7.1.  Resource Token Structure

     A resource token is a JWT with typ: aa-resource+jwt.  Its header and
     the claims iss, dwk, jti, iat, and exp are as defined in
     Section 11.5.1, with iss the resource URL and dwk aauth-
     resource.json.  A resource token carries no cnf; agent_jkt binds it
     to the agent's key.

     Required payload claims specific to resource tokens:

     *  aud: The PS URL or the AS URL, as above.
     *  ps: The person server whose namespace sub belongs to: the iss of
        the person token the request carried, or the ps of the auth token
        it carried.
     *  sub: The sub of the token the request carried.
     *  presented_jti: The jti of the token the request carried: the
        person token on the first challenge of a grant, or the auth token
        on a step-up or per-call challenge.  The agent passes that token
        to the PS as presented_token Section 7.2.  Binding the resource
        token to one presented token is what makes mission stripping
        detectable Appendix C.1.9.

     *  agent_jkt: JWK Thumbprint ([RFC7638]) of the agent's current
        signing key.

     A resource token carries no agent identifier.  The recipient learns
     the agent's identity from the agent token that signs the token
     request.

     Optional payload claims:

     *  scope: Requested scopes, as a space-separated string.  Present
        unless a companion specification defines an authorization claim
        that replaces it, as R3 does ([I-D.hardt-aauth-r3]).
     *  account: Echoes the account parameter of the request that produced
        this token Section 11.11.
     *  login_hint: A hint about who the authorization is for, per
        [OpenID.Core] Section 3.1.2.1, for a resource that knows it.  The
        agent passes the value to its PS as the login_hint parameter of
        the token request Section 7.2 and MUST NOT alter it.  The PS MAY
        ignore it.  A resource MUST check the claims in the auth token it
        receives against what it asked for rather than assuming the hint
        was honored.
     *  mission_s256: REQUIRED when the presented token carried one,
        copied unchanged.
     *  tenant: Copied from the presented token when it carried one.
     *  interaction: Present when the resource requires its own user-
        facing flow, such as an OAuth authorization at a third-party
        service, before the PS can issue an auth token Section 7.2.3.
        Contains url, the HTTPS URL of the resource's interaction
        endpoint, and code, the interaction code to present there.

     Resource tokens SHOULD NOT have a lifetime exceeding 5 minutes.  A
     resource token's lifetime is independent of any mission it names: the
     PS verifies that the mission is active when it acts on the token.  If
     a resource token expires before it is redeemed, the agent MUST obtain
     a fresh one from the resource and submit a new token request.  The PS
     SHOULD remember prior consent decisions within a mission so the user
     is not re-prompted for the same resource and scope.  ASes are not
     required to enforce replay detection on resource tokens.
-/
/-- The JWK thumbprint (RFC 7638) a resource token carries as `agent_jkt`
    (§6.7.1), in its base64url spelling. -/
def ThumbprintOnWire (api : Interface f) (wire : Jose f) (key : Key) : Prop :=
  octets (api.text (api.thumbprint key)) =
    wire.encode64 (thumbprintDigest wire.thumbprintHash wire.encode64 (wire.publicKey key))


end AAuth.Wire

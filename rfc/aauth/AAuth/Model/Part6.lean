module

public import AAuth.Model.Part5

@[expose] public section

namespace AAuth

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
-/
def jwtShape (kind : TokenKind) (metadata : Metadata) (c : Common) : Prop :=
  c.typ = kind ∧ c.dwk = metadata ∧ permittedAlgorithm c.alg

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
-/
def lifetime (limit : Nat) (c : Common) : Prop :=
  c.exp.toNat ≤ c.iat.toNat + limit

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
-/
def future (now exp : Time) : Prop := now.toNat < exp.toNat

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.1.1:
  11.1.1.  Server Identifiers

     The issuer values in metadata documents that identify agent
     providers, resources, access servers, and person servers MUST conform
     to the following:

     *  MUST use the https scheme
     *  MUST contain only scheme and host (no port, path, query, or
        fragment)
     *  MUST NOT include a trailing slash
     *  MUST be lowercase
     *  Internationalized domain names MUST use the ASCII-Compatible
        Encoding (ACE) form (A-labels) as defined in [RFC5890]

     Valid identifiers:

     *  https://agent.example
     *  https://xn--nxasmq6b.example (internationalized domain in ACE
        form)

     Invalid identifiers:

     *  http://agent.example (not HTTPS)
     *  https://Agent.Example (not lowercase)
     *  https://agent.example:8443 (contains port)
     *  https://agent.example/v1 (contains path)
     *  https://agent.example/ (trailing slash)

     Implementations MUST perform exact string comparison on server
     identifiers.
-/
def validateJwtClaims (api : Interface f) (kind : TokenKind)
    (metadata : Metadata) (token : Jwt f) : Except Error Unit :=
  let c := token.claims.common
  if c.typ ≠ kind ∨ c.dwk ≠ metadata ∨ ¬ permittedAlgorithm c.alg then
    .error .invalidJwt
  else if !(api.issuerOK c.iss).decide || !(api.jwtOK token).decide then .error .invalidJwt
  else if (kind = .person ∨ kind = .auth) ∧ ¬ (c.exp.toNat ≤ c.iat.toNat + 3600) then
    .error .invalidJwt
  else .ok ()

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
-/
def validateExpiry (now exp : Time) : Except Error Unit :=
  if now.toNat < exp.toNat then .ok () else .error .expiredJwt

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
-/
def validateJwt (api : Interface f) (now : Time) (kind : TokenKind)
    (metadata : Metadata) (token : Jwt f) : Except Error Unit := do
  validateJwtClaims api kind metadata token
  validateExpiry now token.claims.common.exp

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.1.4:
  7.1.4.  Person Token Verification

     Verify the person token per Section 11.5.2, with typ aa-person+jwt
     and dwk aauth-person.json, then:

     1.  Verify aud matches the resource's own identifier.

     2.  cnf.jwk is REQUIRED.  Verify it matches the key used to sign the
         HTTP request, applying the same structural checks as auth token
         verification Section 9.4.3.2.

     A recipient MUST reject an aa-person+jwt wherever an auth token is
     required.  Only typ distinguishes the two Section 13.11.

     sub is unique within the issuer, not globally.  A resource MUST treat
     (iss, sub) as the identifier, MUST treat the value as opaque, and
     MUST NOT match a sub received from one issuer against a record
     established under another, however the values compare.

draft-hardt-oauth-aauth-protocol-11 9.4.2:
  9.4.2.  Auth Token Usage

     Agents present auth tokens via the Signature-Key header
     ([I-D.hardt-httpbis-signature-key]) under the jwt scheme:

     Signature-Key: sig=jwt;
         jwt="eyJhbGciOiJFZDI1NTE5IiwidHlwIjoiYWEtYXV0aCtqd3QiLCJraWQiOiJhcy1rZXktMSJ9..."

     Once an auth token has been issued for a resource, the agent presents
     the auth token (not the agent token) via Signature-Key on subsequent
     requests to that resource.  The auth token's cnf.jwk is the same key
     that signed the request, so HTTP Message Signature verification
     proceeds identically to the agent-token case.

draft-hardt-oauth-aauth-protocol-11 9.4.3.2:
  9.4.3.2.  Request-Context Binding

     2.  Verify aud matches the resource's own identifier.
     3.  cnf.jwk is REQUIRED.  If it is absent, or if its JWK is missing
         kty or the members required for that key type (e.g., crv and x
         for OKP keys; crv, x, and y for EC keys; n and e for RSA keys),
         reject the token as structurally incomplete before attempting key
         decoding.  If present but not parseable as a supported public
         key, reject it as invalid key material.  Otherwise verify cnf.jwk
         matches the key used to sign the HTTP request.
     4.  Verify sub is present, and that (iss, sub) matches or establishes
         the resource's record for this person Section 13.7.

draft-hardt-oauth-aauth-protocol-11 13.11:
  13.11.  Person Token Is Not Authorization

     A PS-issued auth token and a person token carry the same iss, dwk,
     aud, sub, and cnf.  Only typ distinguishes them.  A resource that
     verifies the signature and reads sub without checking typ accepts a
     person token wherever it accepts an auth token.

     Implementations MUST check typ before acting on any AAuth JWT, and
     MUST reject aa-person+jwt where an auth token is required
     Section 7.1.4.  Deployments SHOULD test this case explicitly; it
     fails open. upstream_token is not such a place: it accepts either
     type, and the recipient reads typ to choose the verification
     Section 9.4.5.
-/
def validateBinding (api : Interface f) (aud : Name) (key : Key) (b : Bound) :
    Except Error Unit := do
  if b.aud ≠ aud then throw .wrongAudience
  if !(api.keyOK b.key).decide then throw .invalidKey
  if b.key ≠ key then throw .wrongKey
  return ()

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 6.7.2:
  6.7.2.  Resource Token Verification

     Verify the resource token per Section 11.5.2, with typ aa-
     resource+jwt and dwk aauth-resource.json, then:

     1.  Verify aud matches the recipient's own identifier (the PS in
         three-party, or the AS in four-party).

     2.  Verify agent_jkt matches the JWK Thumbprint of the key used to
         sign the HTTP request.  For a parent-mediated sub-agent
         authorization Section 10.2, verify it against the
         subagent_token's cnf.jwk instead, since the parent signs the
         request.
     3.  Verify the presented_token from the token request Section 7.2 and
         Section 9.1.1 by its typ: a person token (aa-person+jwt) per
         Section 7.1.4 or an auth token (aa-auth+jwt) per Section 9.4.3,
         with two substitutions: aud MUST equal the resource token's iss
         rather than the verifier's own identifier, and cnf.jwk MUST match
         the resource token's agent_jkt rather than the key that signed
         the request.  The resource's record check on sub does not apply.
         A token that fails is rejected with invalid_presented_token, or
         expired_presented_token when only exp fails.  Then verify that
         the presented token's jti equals presented_jti, that its iss
         (person token) or ps (auth token) equals the resource token's ps,
         and that its sub, mission_s256, and tenant match the resource
         token's exactly, rejecting the resource token with
         invalid_resource_token on any mismatch or omission.  A mismatch
         against a token that verifies is evidence of tampering and SHOULD
         be surfaced to operators.  A PS MUST verify that ps names itself;
         an AS MUST verify that ps names the PS that sent the token
         request.
     4.  If mission_s256 is present, a PS MUST verify the mission is
         active and that the current time precedes its expires_at where
         one is set.
-/
inductive Presented (f : Formats) where
  | person (value : PersonClaims)
  | auth (value : AuthClaims f)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 6.7.2:
  6.7.2.  Resource Token Verification

     Verify the resource token per Section 11.5.2, with typ aa-
     resource+jwt and dwk aauth-resource.json, then:

     1.  Verify aud matches the recipient's own identifier (the PS in
         three-party, or the AS in four-party).

     2.  Verify agent_jkt matches the JWK Thumbprint of the key used to
         sign the HTTP request.  For a parent-mediated sub-agent
         authorization Section 10.2, verify it against the
         subagent_token's cnf.jwk instead, since the parent signs the
         request.
     3.  Verify the presented_token from the token request Section 7.2 and
         Section 9.1.1 by its typ: a person token (aa-person+jwt) per
         Section 7.1.4 or an auth token (aa-auth+jwt) per Section 9.4.3,
         with two substitutions: aud MUST equal the resource token's iss
         rather than the verifier's own identifier, and cnf.jwk MUST match
         the resource token's agent_jkt rather than the key that signed
         the request.  The resource's record check on sub does not apply.
         A token that fails is rejected with invalid_presented_token, or
         expired_presented_token when only exp fails.  Then verify that
         the presented token's jti equals presented_jti, that its iss
         (person token) or ps (auth token) equals the resource token's ps,
         and that its sub, mission_s256, and tenant match the resource
         token's exactly, rejecting the resource token with
         invalid_resource_token on any mismatch or omission.  A mismatch
         against a token that verifies is evidence of tampering and SHOULD
         be surfaced to operators.  A PS MUST verify that ps names itself;
         an AS MUST verify that ps names the PS that sent the token
         request.
     4.  If mission_s256 is present, a PS MUST verify the mission is
         active and that the current time precedes its expires_at where
         one is set.
-/
def Presented.common : Presented f → Common
  | .person c => c.common
  | .auth c => c.common

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 6.7.2:
  6.7.2.  Resource Token Verification

     Verify the resource token per Section 11.5.2, with typ aa-
     resource+jwt and dwk aauth-resource.json, then:

     1.  Verify aud matches the recipient's own identifier (the PS in
         three-party, or the AS in four-party).

     2.  Verify agent_jkt matches the JWK Thumbprint of the key used to
         sign the HTTP request.  For a parent-mediated sub-agent
         authorization Section 10.2, verify it against the
         subagent_token's cnf.jwk instead, since the parent signs the
         request.
     3.  Verify the presented_token from the token request Section 7.2 and
         Section 9.1.1 by its typ: a person token (aa-person+jwt) per
         Section 7.1.4 or an auth token (aa-auth+jwt) per Section 9.4.3,
         with two substitutions: aud MUST equal the resource token's iss
         rather than the verifier's own identifier, and cnf.jwk MUST match
         the resource token's agent_jkt rather than the key that signed
         the request.  The resource's record check on sub does not apply.
         A token that fails is rejected with invalid_presented_token, or
         expired_presented_token when only exp fails.  Then verify that
         the presented token's jti equals presented_jti, that its iss
         (person token) or ps (auth token) equals the resource token's ps,
         and that its sub, mission_s256, and tenant match the resource
         token's exactly, rejecting the resource token with
         invalid_resource_token on any mismatch or omission.  A mismatch
         against a token that verifies is evidence of tampering and SHOULD
         be surfaced to operators.  A PS MUST verify that ps names itself;
         an AS MUST verify that ps names the PS that sent the token
         request.
     4.  If mission_s256 is present, a PS MUST verify the mission is
         active and that the current time precedes its expires_at where
         one is set.
-/
def Presented.bound : Presented f → Bound
  | .person c => c.bound
  | .auth c => c.bound

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 6.7.2:
  6.7.2.  Resource Token Verification

     Verify the resource token per Section 11.5.2, with typ aa-
     resource+jwt and dwk aauth-resource.json, then:

     1.  Verify aud matches the recipient's own identifier (the PS in
         three-party, or the AS in four-party).

     2.  Verify agent_jkt matches the JWK Thumbprint of the key used to
         sign the HTTP request.  For a parent-mediated sub-agent
         authorization Section 10.2, verify it against the
         subagent_token's cnf.jwk instead, since the parent signs the
         request.
     3.  Verify the presented_token from the token request Section 7.2 and
         Section 9.1.1 by its typ: a person token (aa-person+jwt) per
         Section 7.1.4 or an auth token (aa-auth+jwt) per Section 9.4.3,
         with two substitutions: aud MUST equal the resource token's iss
         rather than the verifier's own identifier, and cnf.jwk MUST match
         the resource token's agent_jkt rather than the key that signed
         the request.  The resource's record check on sub does not apply.
         A token that fails is rejected with invalid_presented_token, or
         expired_presented_token when only exp fails.  Then verify that
         the presented token's jti equals presented_jti, that its iss
         (person token) or ps (auth token) equals the resource token's ps,
         and that its sub, mission_s256, and tenant match the resource
         token's exactly, rejecting the resource token with
         invalid_resource_token on any mismatch or omission.  A mismatch
         against a token that verifies is evidence of tampering and SHOULD
         be surfaced to operators.  A PS MUST verify that ps names itself;
         an AS MUST verify that ps names the PS that sent the token
         request.
     4.  If mission_s256 is present, a PS MUST verify the mission is
         active and that the current time precedes its expires_at where
         one is set.

draft-hardt-oauth-aauth-protocol-11 11.9.3:
  11.9.3.  Token Endpoint Error Codes

     +=========================+========+===============================+
     | Error                   | Status | Meaning                       |
     +=========================+========+===============================+
     | invalid_request         | 400    | Malformed JSON, missing       |
     |                         |        | required fields               |
     +-------------------------+--------+-------------------------------+
     | invalid_resource_token  | 400    | Resource token malformed or   |
     |                         |        | signature verification failed |
     +-------------------------+--------+-------------------------------+
     | expired_resource_token  | 400    | Resource token has expired    |
     +-------------------------+--------+-------------------------------+
     | revoked_resource_token  | 400    | The resource that issued the  |
     |                         |        | resource token has withdrawn  |
     |                         |        | it Section 11.12.  Terminal   |
     |                         |        | for that token: the agent     |
     |                         |        | MUST NOT resubmit it, and MAY |
     |                         |        | call the resource again.      |
     +-------------------------+--------+-------------------------------+
     | invalid_presented_token | 400    | Presented token malformed,    |
     |                         |        | signature verification        |
     |                         |        | failed, or its typ is neither |
     |                         |        | a person token nor an auth    |
     |                         |        | token Section 6.7.2           |
     +-------------------------+--------+-------------------------------+
     | expired_presented_token | 400    | The presented token has       |
     |                         |        | expired.  The agent obtains a |
     |                         |        | fresh person token, then a    |
     |                         |        | fresh resource token.         |
     +-------------------------+--------+-------------------------------+
     | revoked_presented_token | 400    | The presented token has been  |
     |                         |        | revoked by the server that    |
     |                         |        | issued it Section 11.12.  The |
     |                         |        | agent obtains a fresh person  |
     |                         |        | token, then a fresh resource  |
     |                         |        | token.                        |
     +-------------------------+--------+-------------------------------+

     | invalid_upstream_token  | 400    | Upstream token malformed,     |
     |                         |        | signature verification        |
     |                         |        | failed, or its aud is not the |
     |                         |        | requesting intermediary       |
     |                         |        | Section 9.4.5                 |
     +-------------------------+--------+-------------------------------+
     | expired_upstream_token  | 400    | The upstream token has        |
     |                         |        | expired.  The calling agent   |
     |                         |        | must re-authorize at the      |
     |                         |        | intermediary.                 |
     +-------------------------+--------+-------------------------------+
     | revoked_upstream_token  | 400    | The upstream token has been   |
     |                         |        | revoked, or the PS has        |
     |                         |        | revoked the calling agent's   |
     |                         |        | agent token or its binding to |
     |                         |        | the person Section 9.4.5.     |
     |                         |        | Terminal for that token.      |
     +-------------------------+--------+-------------------------------+
     | invalid_subagent_token  | 400    | Sub-agent token malformed,    |
     |                         |        | signature verification        |
     |                         |        | failed, its parent_agent does |
     |                         |        | not name the signing agent,   |
     |                         |        | or its iss is not the signing |
     |                         |        | agent's Section 10.2          |
     +-------------------------+--------+-------------------------------+
     | expired_subagent_token  | 400    | The sub-agent token has       |
     |                         |        | expired.  The parent obtains  |
     |                         |        | a fresh one.                  |
     +-------------------------+--------+-------------------------------+
     | revoked_subagent_token  | 400    | The sub-agent token has been  |
     |                         |        | revoked by its agent provider |
     |                         |        | Section 11.12.  Terminal for  |
     |                         |        | that token.                   |
     +-------------------------+--------+-------------------------------+
     | clock_skew              | 400    | A token carried as a request  |
     |                         |        | parameter has an iat further  |
     |                         |        | ahead of the verifier's clock |
     |                         |        | than the signature validity   |
     |                         |        | window Section 11.5.2.  A     |
     |                         |        | fresh token from the same     |
     |                         |        | issuer carries the same skew, |
     |                         |        | so the agent does not         |
     |                         |        | refresh; it MAY present the   |
     |                         |        | same token again once its iat |
     |                         |        | is within the window, using   |
     |                         |        | the response's Date header to |
     |                         |        | judge, or surfaces the error. |
     +-------------------------+--------+-------------------------------+

     | user_unreachable        | 403    | Terminal.  The PS has no      |
     |                         |        | channel to reach the user and |
     |                         |        | the agent did not declare the |
     |                         |        | interaction capability.       |
     +-------------------------+--------+-------------------------------+
     | as_unreachable          | 502    | PS token endpoint only.  The  |
     |                         |        | PS could not obtain an auth   |
     |                         |        | token from the access server  |
     |                         |        | named by the resource token's |
     |                         |        | aud: connection failure,      |
     |                         |        | timeout, a malformed          |
     |                         |        | response, or an auth token    |
     |                         |        | that fails delivery           |
     |                         |        | verification Section 9.1.3.   |
     |                         |        | The agent MAY retry with a    |
     |                         |        | fresh resource token after a  |
     |                         |        | backoff.  Distinct from an AS |
     |                         |        | denial, which the PS relays.  |
     +-------------------------+--------+-------------------------------+
     | server_error            | 500    | Internal error                |
     +-------------------------+--------+-------------------------------+

                                   Table 16

     Token-specific codes exist only for tokens carried as request
     parameters, and follow the pattern
     <invalid|expired|revoked>_<parameter>_token.  The token in the
     Signature-Key header has no codes in this table: when it fails, the
     response is 401 with Signature-Error Section 11.3.4.

     Example:

     HTTP/1.1 400 Bad Request
     Content-Type: application/problem+json

     {
       "error": "expired_resource_token",
       "detail": "The resource token expired; obtain a new
         resource token from the resource and retry."
     }
-/
/-- Protocol §6.7.2 distinguishes expiry alone from an invalid presented token. -/
def validateBoundJwt (api : Interface f) (now : Time) (aud : Name) (key : Key)
    (kind : TokenKind) (token : Jwt f) (bound : Bound) : Except Error Unit := do
  validateJwtClaims api kind .person token
  validateBinding api aud key bound
  let common := token.claims.common
  if common.iss ≠ bound.identity.ps then throw .invalidJwt
  validateExpiry now common.exp

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.1.4:
  7.1.4.  Person Token Verification

     Verify the person token per Section 11.5.2, with typ aa-person+jwt
     and dwk aauth-person.json, then:

     1.  Verify aud matches the resource's own identifier.

     2.  cnf.jwk is REQUIRED.  Verify it matches the key used to sign the
         HTTP request, applying the same structural checks as auth token
         verification Section 9.4.3.2.

     A recipient MUST reject an aa-person+jwt wherever an auth token is
     required.  Only typ distinguishes the two Section 13.11.

     sub is unique within the issuer, not globally.  A resource MUST treat
     (iss, sub) as the identifier, MUST treat the value as opaque, and
     MUST NOT match a sub received from one issuer against a record
     established under another, however the values compare.

draft-hardt-oauth-aauth-protocol-11 9.4.2:
  9.4.2.  Auth Token Usage

     Agents present auth tokens via the Signature-Key header
     ([I-D.hardt-httpbis-signature-key]) under the jwt scheme:

     Signature-Key: sig=jwt;
         jwt="eyJhbGciOiJFZDI1NTE5IiwidHlwIjoiYWEtYXV0aCtqd3QiLCJraWQiOiJhcy1rZXktMSJ9..."

     Once an auth token has been issued for a resource, the agent presents
     the auth token (not the agent token) via Signature-Key on subsequent
     requests to that resource.  The auth token's cnf.jwk is the same key
     that signed the request, so HTTP Message Signature verification
     proceeds identically to the agent-token case.

draft-hardt-oauth-aauth-protocol-11 9.4.3.2:
  9.4.3.2.  Request-Context Binding

     2.  Verify aud matches the resource's own identifier.
     3.  cnf.jwk is REQUIRED.  If it is absent, or if its JWK is missing
         kty or the members required for that key type (e.g., crv and x
         for OKP keys; crv, x, and y for EC keys; n and e for RSA keys),
         reject the token as structurally incomplete before attempting key
         decoding.  If present but not parseable as a supported public
         key, reject it as invalid key material.  Otherwise verify cnf.jwk
         matches the key used to sign the HTTP request.
     4.  Verify sub is present, and that (iss, sub) matches or establishes
         the resource's record for this person Section 13.7.

draft-hardt-oauth-aauth-protocol-11 13.11:
  13.11.  Person Token Is Not Authorization

     A PS-issued auth token and a person token carry the same iss, dwk,
     aud, sub, and cnf.  Only typ distinguishes them.  A resource that
     verifies the signature and reads sub without checking typ accepts a
     person token wherever it accepts an auth token.

     Implementations MUST check typ before acting on any AAuth JWT, and
     MUST reject aa-person+jwt where an auth token is required
     Section 7.1.4.  Deployments SHOULD test this case explicitly; it
     fails open. upstream_token is not such a place: it accepts either
     type, and the recipient reads typ to choose the verification
     Section 9.4.5.
-/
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

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.3:
  11.3.3.  Signing (Agent)

     The agent creates an HTTP Message Signature ([RFC9421]) on each
     request, including the Signature-Key, Signature-Input, and Signature
     headers.

draft-hardt-oauth-aauth-protocol-11 11.3.3.2:
  11.3.3.2.  Signature Parameters

     The Signature-Input header ([RFC9421], Section 4.1) MUST include:

     *  created: Signature creation timestamp as an Integer (Unix time).
        The agent MUST set this to the current time.

     Agents MUST NOT include the alg signature parameter, and verifiers
     MUST ignore it if present, per [RFC9421], Section 3.3.7; the
     algorithm is determined from the key Section 11.3.1.

     Agents SHOULD NOT include the keyid parameter ([RFC9421],
     Section 5.1).  If keyid is present for a label that also appears in
     Signature-Key, the two MUST identify the same key, and the verifier
     MUST take the key from Signature-Key.
-/
def requiredComponents : List Component := [.method, .authority, .path, .signatureKey]


end AAuth

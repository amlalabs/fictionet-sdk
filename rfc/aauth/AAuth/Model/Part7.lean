module

public import AAuth.Model.Part6

@[expose] public section

namespace AAuth

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.3.1:
  11.3.3.1.  Covered Components

     The signature MUST cover the following derived components and header
     fields:

     *  @method: The HTTP request method ([RFC9421], Section 2.2.1)
     *  @authority: The target host ([RFC9421], Section 2.2.3)
     *  @path: The request path ([RFC9421], Section 2.2.6)
     *  signature-key: The Signature-Key header value

     On a request carrying a body to a PS or AS endpoint, or to any
     revocation endpoint Section 11.12, the signature MUST additionally
     cover:

     *  content-digest: The Content-Digest header value ([RFC9530])
     *  content-type: The Content-Type header value

     A resource declares any further components it requires through
     additional_signature_components Section 11.2.4.  Servers MAY require
     further covered components; the agent learns of them from server
     metadata or from an invalid_input error response that includes
     required_input.  See Appendix C.2.4.

     The following example shows a fully bound request carrying a session
     token.  Token and key values are placeholders.

     GET /api/documents HTTP/1.1
     Host: resource.example
     Authorization: AAuth session-token-placeholder
     Signature-Input: sig=("@method" "@authority" "@path"
         "authorization" "signature-key");created=1730217600
     Signature: sig=:BASE64URL-SIGNATURE-PLACEHOLDER:
     Signature-Key: sig=jwt;jwt="eyJhbGciOiJFZDI1NTE5IiwidHlwIjoiYWEtYWdlbnQrand0Iiwia2lkIjoiYXAta2V5LTEifQ.PLACEHOLDER.PLACEHOLDER"

draft-hardt-oauth-aauth-protocol-11 11.12.1:
  11.12.1.  Revocation Request

     The endpoint accepts a signed POST.  The caller signs as a server
     Section 11.3.2, and recipients MUST verify the caller's identity via
     HTTP Message Signatures.  The signature MUST cover content-digest and
     content-type along with the base components Section 11.3.3.1, at a
     resource's revocation endpoint as much as a PS's or an AS's.

     POST /revoke HTTP/1.1
     Host: resource.example
     Content-Type: application/json
     Signature-Key: sig=jwks_uri;id="https://ps.example";
         dwk="aauth-person.json";kid="key-1"

     {
       "jti": "unique-token-identifier",
       "exp": 1788727813
     }

     *  jti (REQUIRED): The token to revoke, within the caller's
        namespace.
     *  exp (REQUIRED): The revoked token's own expiration, which bounds
        how long the recipient has to remember the revocation.

     The issuer is not a request parameter.  The recipient takes it from
     the identity it verified on the signature: a caller revokes only its
     own tokens.  Recipients maintaining revocation state MUST key it by
     (iss, jti), where iss is the verified identity of the caller.  A
     recipient MAY discard an entry once the current time is past exp plus
     its clock skew tolerance, and MAY reject a revocation whose exp is
     further in the future than the longest lifetime it accepts for any
     token.
-/
inductive BodyCoverage where
  | optional | mandatory
  deriving DecidableEq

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
def covers (actual required : List Component) : Prop :=
  required.all actual.contains = true

instance (actual required : List Component) : Decidable (covers actual required) := by
  unfold covers
  infer_instance

/- States no RFC rule: a list is within a capacity bound. -/
/-- Stops after the first element beyond the limit, also for rejected input. -/
def listFits : Nat → List α → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, _ :: tail => listFits n tail

theorem list_fits_exact (n : Nat) (xs : List α) :
    listFits n xs = true ↔ xs.length ≤ n := by
  induction xs generalizing n with
  | nil => simp [listFits]
  | cons x xs ih =>
    cases n with
    | zero => simp [listFits]
    | succ n => simp [listFits, ih, Nat.succ_le_succ_iff]

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.4:
  11.3.4.  Verification (Server)

     When a server receives a signed request, it MUST perform the
     following steps.  Any failure MUST result in a 401 response with the
     appropriate Signature-Error header
     ([I-D.hardt-httpbis-signature-key]).

     1.  Extract the Signature, Signature-Input, and Signature-Key
         headers.  If any are missing, return invalid_signature.
     2.  Verify that the Signature-Input covers the required components
         Section 11.3.3.1 and any additional components the server
         requires.  If not, return invalid_input with required_input.
     3.  Verify the created parameter is present and within the server's
         signature validity window of the server's current time.  The
         default window is 60 seconds; servers MAY advertise a different
         window via metadata (signature_window in resource metadata).
         Return invalid_signature if created is older than the window, and
         clock_skew if it is further ahead of the server's clock than the
         window.  Servers and agents SHOULD synchronize their clocks using
         NTP ([RFC5905]).
     4.  Select the Signature-Key dictionary member for the label being
         verified and read its scheme.  If the scheme is not one the
         server implements, including any scheme this profile does not use
         Section 11.3.2 and any unregistered value, return
         unsupported_scheme with an Accept-Signature-Scheme header naming
         the schemes the server accepts.  A server MUST NOT fail in a
         scheme-specific or undefined manner on an unrecognized scheme.
     5.  Obtain the public key from the Signature-Key header according to
         the scheme ([I-D.hardt-httpbis-signature-key]).  Return
         invalid_key if the key cannot be parsed, unknown_key if the key
         is not found at the jwks_uri, invalid_jwt if a JWT scheme fails
         verification, expired_jwt if the JWT has expired, clock_skew if
         the server applies the OPTIONAL bound on iat Section 11.5.2 and
         the JWT's iat is further ahead of the server's clock than the
         validity window, revoked_jwt if the JWT verifies and is unexpired
         but the server holds a revocation for it Section 11.12, or
         issuer_missing / issuer_mismatch if the issuer's metadata
         document fails the checks in Section 11.2.

     6.  Determine the signature algorithm from the alg member of the
         obtained key Section 11.3.1.  Return unsupported_algorithm if alg
         is absent, is a polymorphic identifier, or names an algorithm or
         key type the server does not implement, and include an Accept-
         Signature-Alg header naming the algorithms the server accepts.
         Return invalid_key if the key's kty or crv disagrees with its
         alg.
     7.  Verify the HTTP Message Signature ([RFC9421]) using the obtained
         public key and determined algorithm.  Return invalid_signature if
         verification fails.

     An Accept-Signature-Alg header names exactly the algorithms the
     server accepts.  A server MAY omit either Accept-Signature-* header
     where enumerating what it accepts to an unauthenticated caller is
     judged a disclosure risk.

     This profile uses 401 for every signature failure, where the HTTP
     Signature Keys specification uses 400 for most of them
     Appendix C.2.5.  A 403 response denies access after the signature
     verified.  Per ([I-D.hardt-httpbis-signature-key]), such a response
     MUST NOT include a Signature-Error, Accept-Signature-Scheme, or
     Accept-Signature-Alg header.  This applies to the AAuth errors
     returned with 403 Section 11.9.3 and Section 11.9.4.

draft-hardt-oauth-aauth-protocol-11 11.3.4.2:
  11.3.4.2.  Freshness and Replay

     The created parameter is the primary replay defense: a captured
     signature becomes unusable once the validity window closes. expires
     is OPTIONAL; servers MUST honor it when present and MUST reject
     requests where expires is in the past.

     Within the validity window, a verifier MAY maintain a short-lived
     cache keyed by (signing-key-thumbprint, created, @method, @authority,
     @path) for the duration of the window, rejecting duplicate tuples.
     PSes and ASes are NOT required to maintain replay caches for resource
     tokens Section 6, which are consumed in a single token request.  This
     profile defines no nonce mechanism.

     A verifier that first sees a signed artifact after a delay, such as a
     batch pipeline or store-and-forward, uses the signed created as the
     signing-time anchor: it verifies that the presented token was valid
     at created, and applies its own policy for how much created-to-
     verification skew it accepts.  A replay cache at such a verifier MUST
     span the skew it accepts.
-/
def validateHttpProof (p : Profile) (api : Interface f) (now : Time) (r : Request f)
    (key : Key) (s : SignatureInput f) : Except Error Unit := do
  if s.created.toNat + p.limits.window < now.toNat then throw .invalidSignature
  if now.toNat + p.limits.window < s.created.toNat then throw .clockSkew
  if let some expiry := s.expires then
    if expiry.toNat < now.toNat then throw .invalidSignature
  if let some id := s.keyid then
    if id ≠ key.id then throw .invalidKey
  if !(decide (permittedAlgorithm key.algorithm)) || !(api.supportsAlgorithm key.algorithm).decide then
    throw .unsupportedAlgorithm
  if !(api.keyOK key).decide then throw .invalidKey
  if !(api.httpOK key r).decide then throw .invalidSignature
  return ()

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.3.1:
  11.3.3.1.  Covered Components

     The signature MUST cover the following derived components and header
     fields:

     *  @method: The HTTP request method ([RFC9421], Section 2.2.1)
     *  @authority: The target host ([RFC9421], Section 2.2.3)
     *  @path: The request path ([RFC9421], Section 2.2.6)
     *  signature-key: The Signature-Key header value

     On a request carrying a body to a PS or AS endpoint, or to any
     revocation endpoint Section 11.12, the signature MUST additionally
     cover:

     *  content-digest: The Content-Digest header value ([RFC9530])
     *  content-type: The Content-Type header value

     A resource declares any further components it requires through
     additional_signature_components Section 11.2.4.  Servers MAY require
     further covered components; the agent learns of them from server
     metadata or from an invalid_input error response that includes
     required_input.  See Appendix C.2.4.

     The following example shows a fully bound request carrying a session
     token.  Token and key values are placeholders.

     GET /api/documents HTTP/1.1
     Host: resource.example
     Authorization: AAuth session-token-placeholder
     Signature-Input: sig=("@method" "@authority" "@path"
         "authorization" "signature-key");created=1730217600
     Signature: sig=:BASE64URL-SIGNATURE-PLACEHOLDER:
     Signature-Key: sig=jwt;jwt="eyJhbGciOiJFZDI1NTE5IiwidHlwIjoiYWEtYWdlbnQrand0Iiwia2lkIjoiYXAta2V5LTEifQ.PLACEHOLDER.PLACEHOLDER"

draft-hardt-oauth-aauth-protocol-11 11.12.1:
  11.12.1.  Revocation Request

     The endpoint accepts a signed POST.  The caller signs as a server
     Section 11.3.2, and recipients MUST verify the caller's identity via
     HTTP Message Signatures.  The signature MUST cover content-digest and
     content-type along with the base components Section 11.3.3.1, at a
     resource's revocation endpoint as much as a PS's or an AS's.

     POST /revoke HTTP/1.1
     Host: resource.example
     Content-Type: application/json
     Signature-Key: sig=jwks_uri;id="https://ps.example";
         dwk="aauth-person.json";kid="key-1"

     {
       "jti": "unique-token-identifier",
       "exp": 1788727813
     }

     *  jti (REQUIRED): The token to revoke, within the caller's
        namespace.
     *  exp (REQUIRED): The revoked token's own expiration, which bounds
        how long the recipient has to remember the revocation.

     The issuer is not a request parameter.  The recipient takes it from
     the identity it verified on the signature: a caller revokes only its
     own tokens.  Recipients maintaining revocation state MUST key it by
     (iss, jti), where iss is the verified identity of the caller.  A
     recipient MAY discard an entry once the current time is past exp plus
     its clock skew tolerance, and MAY reject a revocation whose exp is
     further in the future than the longest lifetime it accepts for any
     token.
-/
def validateHttpBody (api : Interface f) (r : Request f) : Except Error Unit :=
  if (api.bodyOK r).decide then .ok () else .error .invalidSignature

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.3.1:
  11.3.3.1.  Covered Components

     The signature MUST cover the following derived components and header
     fields:

     *  @method: The HTTP request method ([RFC9421], Section 2.2.1)
     *  @authority: The target host ([RFC9421], Section 2.2.3)
     *  @path: The request path ([RFC9421], Section 2.2.6)
     *  signature-key: The Signature-Key header value

     On a request carrying a body to a PS or AS endpoint, or to any
     revocation endpoint Section 11.12, the signature MUST additionally
     cover:

     *  content-digest: The Content-Digest header value ([RFC9530])
     *  content-type: The Content-Type header value

     A resource declares any further components it requires through
     additional_signature_components Section 11.2.4.  Servers MAY require
     further covered components; the agent learns of them from server
     metadata or from an invalid_input error response that includes
     required_input.  See Appendix C.2.4.

     The following example shows a fully bound request carrying a session
     token.  Token and key values are placeholders.

     GET /api/documents HTTP/1.1
     Host: resource.example
     Authorization: AAuth session-token-placeholder
     Signature-Input: sig=("@method" "@authority" "@path"
         "authorization" "signature-key");created=1730217600
     Signature: sig=:BASE64URL-SIGNATURE-PLACEHOLDER:
     Signature-Key: sig=jwt;jwt="eyJhbGciOiJFZDI1NTE5IiwidHlwIjoiYWEtYWdlbnQrand0Iiwia2lkIjoiYXAta2V5LTEifQ.PLACEHOLDER.PLACEHOLDER"

draft-hardt-oauth-aauth-protocol-11 11.12.1:
  11.12.1.  Revocation Request

     The endpoint accepts a signed POST.  The caller signs as a server
     Section 11.3.2, and recipients MUST verify the caller's identity via
     HTTP Message Signatures.  The signature MUST cover content-digest and
     content-type along with the base components Section 11.3.3.1, at a
     resource's revocation endpoint as much as a PS's or an AS's.

     POST /revoke HTTP/1.1
     Host: resource.example
     Content-Type: application/json
     Signature-Key: sig=jwks_uri;id="https://ps.example";
         dwk="aauth-person.json";kid="key-1"

     {
       "jti": "unique-token-identifier",
       "exp": 1788727813
     }

     *  jti (REQUIRED): The token to revoke, within the caller's
        namespace.
     *  exp (REQUIRED): The revoked token's own expiration, which bounds
        how long the recipient has to remember the revocation.

     The issuer is not a request parameter.  The recipient takes it from
     the identity it verified on the signature: a caller revokes only its
     own tokens.  Recipients maintaining revocation state MUST key it by
     (iss, jti), where iss is the verified identity of the caller.  A
     recipient MAY discard an entry once the current time is past exp plus
     its clock skew tolerance, and MAY reject a revocation whose exp is
     further in the future than the longest lifetime it accepts for any
     token.
-/
def httpRequiredComponents (extra : List Component) (bodyCoverage : BodyCoverage) :
    List Component :=
  requiredComponents ++ extra ++
    (if bodyCoverage = .mandatory then [.contentDigest, .contentType] else [])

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

draft-hardt-oauth-aauth-protocol-11 11.3.4:
  11.3.4.  Verification (Server)

     When a server receives a signed request, it MUST perform the
     following steps.  Any failure MUST result in a 401 response with the
     appropriate Signature-Error header
     ([I-D.hardt-httpbis-signature-key]).

     1.  Extract the Signature, Signature-Input, and Signature-Key
         headers.  If any are missing, return invalid_signature.
     2.  Verify that the Signature-Input covers the required components
         Section 11.3.3.1 and any additional components the server
         requires.  If not, return invalid_input with required_input.
     3.  Verify the created parameter is present and within the server's
         signature validity window of the server's current time.  The
         default window is 60 seconds; servers MAY advertise a different
         window via metadata (signature_window in resource metadata).
         Return invalid_signature if created is older than the window, and
         clock_skew if it is further ahead of the server's clock than the
         window.  Servers and agents SHOULD synchronize their clocks using
         NTP ([RFC5905]).
     4.  Select the Signature-Key dictionary member for the label being
         verified and read its scheme.  If the scheme is not one the
         server implements, including any scheme this profile does not use
         Section 11.3.2 and any unregistered value, return
         unsupported_scheme with an Accept-Signature-Scheme header naming
         the schemes the server accepts.  A server MUST NOT fail in a
         scheme-specific or undefined manner on an unrecognized scheme.
     5.  Obtain the public key from the Signature-Key header according to
         the scheme ([I-D.hardt-httpbis-signature-key]).  Return
         invalid_key if the key cannot be parsed, unknown_key if the key
         is not found at the jwks_uri, invalid_jwt if a JWT scheme fails
         verification, expired_jwt if the JWT has expired, clock_skew if
         the server applies the OPTIONAL bound on iat Section 11.5.2 and
         the JWT's iat is further ahead of the server's clock than the
         validity window, revoked_jwt if the JWT verifies and is unexpired
         but the server holds a revocation for it Section 11.12, or
         issuer_missing / issuer_mismatch if the issuer's metadata
         document fails the checks in Section 11.2.

     6.  Determine the signature algorithm from the alg member of the
         obtained key Section 11.3.1.  Return unsupported_algorithm if alg
         is absent, is a polymorphic identifier, or names an algorithm or
         key type the server does not implement, and include an Accept-
         Signature-Alg header naming the algorithms the server accepts.
         Return invalid_key if the key's kty or crv disagrees with its
         alg.
     7.  Verify the HTTP Message Signature ([RFC9421]) using the obtained
         public key and determined algorithm.  Return invalid_signature if
         verification fails.

     An Accept-Signature-Alg header names exactly the algorithms the
     server accepts.  A server MAY omit either Accept-Signature-* header
     where enumerating what it accepts to an unauthenticated caller is
     judged a disclosure risk.

     This profile uses 401 for every signature failure, where the HTTP
     Signature Keys specification uses 400 for most of them
     Appendix C.2.5.  A 403 response denies access after the signature
     verified.  Per ([I-D.hardt-httpbis-signature-key]), such a response
     MUST NOT include a Signature-Error, Accept-Signature-Scheme, or
     Accept-Signature-Alg header.  This applies to the AAuth errors
     returned with 403 Section 11.9.3 and Section 11.9.4.

draft-hardt-oauth-aauth-protocol-11 11.9.1:
  11.9.1.  Authentication Errors

     A 401 response from any AAuth endpoint uses the Signature-Error
     header as defined in ([I-D.hardt-httpbis-signature-key]).  The
     header, not the response body, is the machine-readable carrier;
     agents MUST NOT depend on the body for signature error handling.  A
     server returning unsupported_scheme SHOULD include Accept-Signature-
     Scheme, and one returning unsupported_algorithm SHOULD include
     Accept-Signature-Alg Section 11.3.4.

draft-hardt-oauth-aauth-protocol-11 11.3.4.2:
  11.3.4.2.  Freshness and Replay

     The created parameter is the primary replay defense: a captured
     signature becomes unusable once the validity window closes. expires
     is OPTIONAL; servers MUST honor it when present and MUST reject
     requests where expires is in the past.

     Within the validity window, a verifier MAY maintain a short-lived
     cache keyed by (signing-key-thumbprint, created, @method, @authority,
     @path) for the duration of the window, rejecting duplicate tuples.
     PSes and ASes are NOT required to maintain replay caches for resource
     tokens Section 6, which are consumed in a single token request.  This
     profile defines no nonce mechanism.

     A verifier that first sees a signed artifact after a delay, such as a
     batch pipeline or store-and-forward, uses the signed created as the
     signing-time anchor: it verifies that the presented token was valid
     at created, and applies its own policy for how much created-to-
     verification skew it accepts.  A replay cache at such a verifier MUST
     span the skew it accepts.
-/
def validateHttp (p : Profile) (api : Interface f) (now : Time) (r : Request f)
    (key : Key) (extra : List Component) (bodyCoverage : BodyCoverage) : Except Error Unit := do
  let some s := r.signature | throw .invalidSignature
  if !listFits p.limits.components s.covered then throw .invalidInput
  if !listFits p.limits.components extra then throw .invalidInput
  if ¬ covers s.covered (httpRequiredComponents extra bodyCoverage) then throw .invalidInput
  validateHttpProof p api now r key s
  if bodyCoverage == .mandatory || s.covered.contains .contentDigest then
    validateHttpBody api r
  else return ()

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.4:
  11.3.4.  Verification (Server)

     When a server receives a signed request, it MUST perform the
     following steps.  Any failure MUST result in a 401 response with the
     appropriate Signature-Error header
     ([I-D.hardt-httpbis-signature-key]).

     1.  Extract the Signature, Signature-Input, and Signature-Key
         headers.  If any are missing, return invalid_signature.
     2.  Verify that the Signature-Input covers the required components
         Section 11.3.3.1 and any additional components the server
         requires.  If not, return invalid_input with required_input.
     3.  Verify the created parameter is present and within the server's
         signature validity window of the server's current time.  The
         default window is 60 seconds; servers MAY advertise a different
         window via metadata (signature_window in resource metadata).
         Return invalid_signature if created is older than the window, and
         clock_skew if it is further ahead of the server's clock than the
         window.  Servers and agents SHOULD synchronize their clocks using
         NTP ([RFC5905]).
     4.  Select the Signature-Key dictionary member for the label being
         verified and read its scheme.  If the scheme is not one the
         server implements, including any scheme this profile does not use
         Section 11.3.2 and any unregistered value, return
         unsupported_scheme with an Accept-Signature-Scheme header naming
         the schemes the server accepts.  A server MUST NOT fail in a
         scheme-specific or undefined manner on an unrecognized scheme.
     5.  Obtain the public key from the Signature-Key header according to
         the scheme ([I-D.hardt-httpbis-signature-key]).  Return
         invalid_key if the key cannot be parsed, unknown_key if the key
         is not found at the jwks_uri, invalid_jwt if a JWT scheme fails
         verification, expired_jwt if the JWT has expired, clock_skew if
         the server applies the OPTIONAL bound on iat Section 11.5.2 and
         the JWT's iat is further ahead of the server's clock than the
         validity window, revoked_jwt if the JWT verifies and is unexpired
         but the server holds a revocation for it Section 11.12, or
         issuer_missing / issuer_mismatch if the issuer's metadata
         document fails the checks in Section 11.2.

     6.  Determine the signature algorithm from the alg member of the
         obtained key Section 11.3.1.  Return unsupported_algorithm if alg
         is absent, is a polymorphic identifier, or names an algorithm or
         key type the server does not implement, and include an Accept-
         Signature-Alg header naming the algorithms the server accepts.
         Return invalid_key if the key's kty or crv disagrees with its
         alg.
     7.  Verify the HTTP Message Signature ([RFC9421]) using the obtained
         public key and determined algorithm.  Return invalid_signature if
         verification fails.

     An Accept-Signature-Alg header names exactly the algorithms the
     server accepts.  A server MAY omit either Accept-Signature-* header
     where enumerating what it accepts to an unauthenticated caller is
     judged a disclosure risk.

     This profile uses 401 for every signature failure, where the HTTP
     Signature Keys specification uses 400 for most of them
     Appendix C.2.5.  A 403 response denies access after the signature
     verified.  Per ([I-D.hardt-httpbis-signature-key]), such a response
     MUST NOT include a Signature-Error, Accept-Signature-Scheme, or
     Accept-Signature-Alg header.  This applies to the AAuth errors
     returned with 403 Section 11.9.3 and Section 11.9.4.

draft-hardt-oauth-aauth-protocol-11 11.9.1:
  11.9.1.  Authentication Errors

     A 401 response from any AAuth endpoint uses the Signature-Error
     header as defined in ([I-D.hardt-httpbis-signature-key]).  The
     header, not the response body, is the machine-readable carrier;
     agents MUST NOT depend on the body for signature error handling.  A
     server returning unsupported_scheme SHOULD include Accept-Signature-
     Scheme, and one returning unsupported_algorithm SHOULD include
     Accept-Signature-Alg Section 11.3.4.
-/
def jwtKey (req : Request f) : Except Error (Jwt f) := do
  let some s := req.signature | throw .invalidSignature
  let .jwt token := s.key | throw .unsupportedScheme
  return token

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.4:
  11.3.4.  Verification (Server)

     When a server receives a signed request, it MUST perform the
     following steps.  Any failure MUST result in a 401 response with the
     appropriate Signature-Error header
     ([I-D.hardt-httpbis-signature-key]).

     1.  Extract the Signature, Signature-Input, and Signature-Key
         headers.  If any are missing, return invalid_signature.
     2.  Verify that the Signature-Input covers the required components
         Section 11.3.3.1 and any additional components the server
         requires.  If not, return invalid_input with required_input.
     3.  Verify the created parameter is present and within the server's
         signature validity window of the server's current time.  The
         default window is 60 seconds; servers MAY advertise a different
         window via metadata (signature_window in resource metadata).
         Return invalid_signature if created is older than the window, and
         clock_skew if it is further ahead of the server's clock than the
         window.  Servers and agents SHOULD synchronize their clocks using
         NTP ([RFC5905]).
     4.  Select the Signature-Key dictionary member for the label being
         verified and read its scheme.  If the scheme is not one the
         server implements, including any scheme this profile does not use
         Section 11.3.2 and any unregistered value, return
         unsupported_scheme with an Accept-Signature-Scheme header naming
         the schemes the server accepts.  A server MUST NOT fail in a
         scheme-specific or undefined manner on an unrecognized scheme.
     5.  Obtain the public key from the Signature-Key header according to
         the scheme ([I-D.hardt-httpbis-signature-key]).  Return
         invalid_key if the key cannot be parsed, unknown_key if the key
         is not found at the jwks_uri, invalid_jwt if a JWT scheme fails
         verification, expired_jwt if the JWT has expired, clock_skew if
         the server applies the OPTIONAL bound on iat Section 11.5.2 and
         the JWT's iat is further ahead of the server's clock than the
         validity window, revoked_jwt if the JWT verifies and is unexpired
         but the server holds a revocation for it Section 11.12, or
         issuer_missing / issuer_mismatch if the issuer's metadata
         document fails the checks in Section 11.2.

     6.  Determine the signature algorithm from the alg member of the
         obtained key Section 11.3.1.  Return unsupported_algorithm if alg
         is absent, is a polymorphic identifier, or names an algorithm or
         key type the server does not implement, and include an Accept-
         Signature-Alg header naming the algorithms the server accepts.
         Return invalid_key if the key's kty or crv disagrees with its
         alg.
     7.  Verify the HTTP Message Signature ([RFC9421]) using the obtained
         public key and determined algorithm.  Return invalid_signature if
         verification fails.

     An Accept-Signature-Alg header names exactly the algorithms the
     server accepts.  A server MAY omit either Accept-Signature-* header
     where enumerating what it accepts to an unauthenticated caller is
     judged a disclosure risk.

     This profile uses 401 for every signature failure, where the HTTP
     Signature Keys specification uses 400 for most of them
     Appendix C.2.5.  A 403 response denies access after the signature
     verified.  Per ([I-D.hardt-httpbis-signature-key]), such a response
     MUST NOT include a Signature-Error, Accept-Signature-Scheme, or
     Accept-Signature-Alg header.  This applies to the AAuth errors
     returned with 403 Section 11.9.3 and Section 11.9.4.

draft-hardt-oauth-aauth-protocol-11 11.9.1:
  11.9.1.  Authentication Errors

     A 401 response from any AAuth endpoint uses the Signature-Error
     header as defined in ([I-D.hardt-httpbis-signature-key]).  The
     header, not the response body, is the machine-readable carrier;
     agents MUST NOT depend on the body for signature error handling.  A
     server returning unsupported_scheme SHOULD include Accept-Signature-
     Scheme, and one returning unsupported_algorithm SHOULD include
     Accept-Signature-Alg Section 11.3.4.

draft-hardt-aauth-r3-00 11.1:
  11.1.  R3 Document Access Restriction

     A party fetching r3_uri MUST sign the request with an HTTP Message
     Signature as a server in its own right, under the jwks_uri scheme
     with id set to its issuer ([I-D.hardt-oauth-aauth-protocol], Keying
     Material).  The resource MUST verify the signature and MUST reject
     any request whose signer, identified by id, is not a party entitled
     to that document.  Two parties are:

     *  the AS named in the aud of a resource token carrying that r3_uri;
        and
     *  the PS named in the ps claim of that resource token: the issuer of
        the person token the resource verified before issuing it, or on a
        step-up or per-call challenge the ps of the auth token it verified
        ([I-D.hardt-oauth-aauth-protocol], Resource Token Structure).

     In three-party access these are the same party — aud is the PS.  In
     four-party access both fetch, and for different reasons: the AS reads
     operations to evaluate policy, the PS reads display to render consent
     Section 8.  Any other signer MUST be rejected.

     Agent opacity — the agent carries the hash of a document it cannot
     read — depends entirely on this restriction.  A resource that does
     not require the signature, or that accepts signatures from other
     keys, lets an agent follow the r3_uri in its resource token and read
     the document.  Implementations SHOULD verify the restriction during
     deployment testing.
-/
def checkServer (p : Profile) (api : Interface f) (now : Time) (req : Request f)
    (metadata : Metadata) (bodyCoverage : BodyCoverage) : Except Error Name := do
  let some s := req.signature | throw .invalidSignature
  let .server id dwk kid := s.key | throw .unsupportedScheme
  if dwk ≠ metadata then throw .unsupportedIssuer
  let some key := api.actorKey id dwk kid | throw .unsupportedIssuer
  validateHttp p api now req key [] bodyCoverage
  return id

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 9.4.1:
  9.4.1.  Auth Token Structure

     An auth token is a JWT with typ: aa-auth+jwt.  Its header and the
     claims iss, dwk, jti, iat, exp, and cnf are as defined in
     Section 11.5.1, with:

     *  iss: The URL of the server that issued the auth token — an AS
        (four-party) or a PS (three-party)
     *  dwk: aauth-access.json when issued by an AS, aauth-person.json
        when issued by a PS
     *  cnf: jwk is the agent's public key
     *  exp: Auth tokens MUST NOT have a lifetime exceeding 1 hour, MUST
        NOT expire later than the agent token used to obtain them
        Section 7.9, and MUST NOT expire later than the presented_token of
        the token request Section 7.2 and Section 9.1.1 — a person token,
        which the PS capped at the mission's expires_at when mission_s256
        is present Section 7.1.2, or an auth token bounded the same way in
        its turn.  When the token request carried upstream_token
        Section 10.1.1, the auth token MUST NOT expire later than that
        token either.  A PS-issued auth token carrying mission_s256 MUST
        NOT expire later than the mission's expires_at Section 8.2.

     Required payload claims specific to auth tokens: - aud: The URL of
     the resource the agent is authorized to access. - ps: The person
     server the person is represented by.  Equal to iss when a PS issued
     the token.  An intermediary acting as an agent routes its downstream
     token request here Section 10.1.1. - sub: Directed user identifier,
     copied from the resource token.  An opaque string, unique within iss,
     that identifies the person.  The PS SHOULD derive a pairwise
     pseudonymous value per resource (aud), so different resources see
     different values for the same person Section 14.1.  An auth token
     carries no agent identifier and no delegation chain. cnf binds it to
     one key, and the resource enforces against sub and scope.

     Optional payload claims: - scope: Authorized scopes, as a space-
     separated string of scope values consistent with [RFC9068]
     Section 2.2.3 - account: The account the authorization is for, copied
     from the resource token Section 11.11. - mission_s256: Copied from
     the resource token when it carried one.  Present when the auth token
     was issued in the context of a mission. - tenant: Tenant identifier
     per OpenID Connect Enterprise Extensions 1.0 [OpenID.Enterprise],
     declaring the organization the person belongs to. (iss, tenant)
     identifies the organization.  It is not part of the person's
     identifier, which is (iss, sub).

     The auth token MAY include additional claims registered in the IANA
     JSON Web Token Claims Registry [RFC7519] or defined in OpenID Connect
     Core 1.0 [OpenID.Core] Section 5.1.

draft-hardt-oauth-aauth-protocol-11 7.1.2:
  7.1.2.  Person Token Structure

     A person token is a JWT with typ: aa-person+jwt.  Its header and the
     claims iss, dwk, jti, iat, exp, and cnf are as defined in
     Section 11.5.1, with:

     *  iss: PS URL
     *  dwk: aauth-person.json
     *  cnf: jwk is the agent's public key
     *  exp: Person tokens MUST NOT have a lifetime exceeding 1 hour, and
        MUST NOT outlive the agent token presented when the token was
        requested, the upstream_token when the request carried one
        Section 10.1.1, or, when mission_s256 is present, the mission's
        expires_at Section 8.2.

     Required payload claims specific to person tokens:

     *  aud: The URL of the resource this token identifies the person to
     *  sub: Directed user identifier, with the same value the PS uses in
        the sub claim of auth tokens it issues for this aud Section 9.4.1

     Optional payload claims:

     *  mission_s256: The mission the agent is operating under Section 8,
        when the request named one.  The base64url-encoded SHA-256 hash of
        the approved mission JSON, without padding.
     *  tenant: Tenant identifier per OpenID Connect Enterprise Extensions
        1.0 [OpenID.Enterprise], declaring the organization the person
        belongs to.  It lets a resource apply organizational policy before
        it issues anything Section 13.10.  It is not part of the
        identifier; see Section 14.1.

     {
       "typ": "aa-person+jwt",
       "alg": "Ed25519",
       "kid": "ps-key-1"
     }

     {
       "iss": "https://ps.example",
       "dwk": "aauth-person.json",
       "aud": "https://resource.example",
       "sub": "8f14e45fceea167a5a36dedd4bea2543",
       "cnf": { "jwk": { "kty": "OKP", "crv": "Ed25519",
                         "x": "NzbLsXh8uDCcd...", "alg": "Ed25519" } },
       "mission_s256": "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk",
       "jti": "pt-3ab910",
       "iat": 1730217600,
       "exp": 1730221200
     }

     A person token MUST NOT contain scope or account.
-/
def expiresAt (issued : Time) (seconds : Nat) : Time :=
  UInt64.ofNat (min (issued.toNat + seconds) (2 ^ 64 - 1))


end AAuth

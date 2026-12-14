module

public import AAuth.Wire.Part1

@[expose] public section

namespace AAuth.Wire

open JoseProtoSpec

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

RFC 9421 3.2:
  3.2.  Verifying a Signature

     Verification of an HTTP message signature is a process that takes as
     its input the signature context (including the target message,
     particularly its Signature and Signature-Input fields) and the
     requirements for the application.  The output of the verification is
     either a positive verification or an error.

     In order to verify a signature, a verifier MUST apply the following
     algorithm:

     1.  Parse the Signature and Signature-Input fields as described in
         Sections 4.1 and 4.2, and extract the signatures to be verified
         and their labels.

         1.1.  If there is more than one signature value present,
               determine which signature should be processed for this
               message based on the policy and configuration of the
               verifier.  If an applicable signature is not found, produce
               an error.

         1.2.  If the chosen Signature field value does not have a
               corresponding Signature-Input field value (i.e., one with
               the same label), produce an error.

     2.  Parse the values of the chosen Signature-Input field as a
         parameterized Inner List to get the ordered list of covered
         components and the signature parameters for the signature to be
         verified.

     3.  Parse the value of the corresponding Signature field to get the
         byte array value of the signature to be verified.

     4.  Examine the signature parameters to confirm that the signature
         meets the requirements described in this document, as well as any
         additional requirements defined by the application such as which
         message components are required to be covered by the signature
         (Section 3.2.1).

     5.  Determine the verification key material for this signature.  If
         the key material is known through external means such as static
         configuration or external protocol negotiation, the verifier will
         use the applicable technique to obtain the key material from this
         external knowledge.  If the key is identified in the signature
         parameters, the verifier will dereference the key identifier to
         appropriate key material to use with the signature.  The verifier
         has to determine the trustworthiness of the key material for the
         context in which the signature is presented.  If a key is
         identified that the verifier does not know or trust for this
         request or that does not match something preconfigured, the
         verification MUST fail.

     6.  Determine the algorithm to apply for verification:

         6.1.  Start with the set of allowable algorithms known to the
               application.  If any of the following steps select an
               algorithm that is not in this set, the signature validation
               fails.

         6.2.  If the algorithm is known through external means such as
               static configuration or external protocol negotiation, the
               verifier will use that algorithm.

         6.3.  If the algorithm can be determined from the keying
               material, such as through an algorithm field on the key
               value itself, the verifier will use that algorithm.

         6.4.  If the algorithm is explicitly stated in the signature
               parameters using a value from the "HTTP Signature
               Algorithms" registry, the verifier will use the referenced
               algorithm.

         6.5.  If the algorithm is specified in more than one location
               (e.g., a combination of static configuration, the algorithm
               signature parameter, and the key material itself), the
               resolved algorithms MUST be the same.  If the algorithms
               are not the same, the verifier MUST fail the verification.

     7.  Use the received HTTP message and the parsed signature parameters
         to recreate the signature base, using the algorithm defined in
         Section 2.5.  The value of the @signature-params input is the
         value of the Signature-Input field for this signature serialized
         according to the rules described in Section 2.3.  Note that this
         does not include the signature's label from the Signature-Input
         field.

     8.  If the key material is appropriate for the algorithm, apply the
         appropriate HTTP_VERIFY cryptographic verification algorithm to
         the signature, recalculated signature base, key material, and
         signature value.  The HTTP_VERIFY primitive and several concrete
         algorithms are defined in Section 3.3.

     9.  The results of the verification algorithm function are the final
         results of the cryptographic verification function.

     If any of the above steps fail or produce an error, the signature
     validation fails.

     For example, verifying the signature with the label sig1 of the
     following message with the test-key-rsa-pss key (see Appendix B.1.2)
     and the RSASSA-PSS algorithm described in Section 3.3.1:

     NOTE: '\' line wrapping per RFC 8792

     POST /foo?param=Value&Pet=dog HTTP/1.1
     Host: example.com
     Date: Tue, 20 Apr 2021 02:07:55 GMT
     Content-Type: application/json
     Content-Digest: sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX+T\
       aPm+AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:
     Content-Length: 18
     Signature-Input: sig1=("@method" "@authority" "@path" \
       "content-digest" "content-length" "content-type")\
       ;created=1618884473;keyid="test-key-rsa-pss"
     Signature: sig1=:HIbjHC5rS0BYaa9v4QfD4193TORw7u9edguPh0AW3dMq9WImrl\
       FrCGUDih47vAxi4L2YRZ3XMJc1uOKk/J0ZmZ+wcta4nKIgBkKq0rM9hs3CQyxXGxH\
       LMCy8uqK488o+9jrptQ+xFPHK7a9sRL1IXNaagCNN3ZxJsYapFj+JXbmaI5rtAdSf\
       SvzPuBCh+ARHBmWuNo1UzVVdHXrl8ePL4cccqlazIJdC4QEjrF+Sn4IxBQzTZsL9y\
       9TP5FsZYzHvDqbInkTNigBcE9cKOYNFCn4D/WM7F6TNuZO9EgtzepLWcjTymlHzK7\
       aXq6Am6sfOrpIC49yXjj3ae6HRalVc/g==:

     {"hello": "world"}

     With the additional requirements that at least the method, authority,
     path, content-digest, content-length, and content-type entries be
     signed, and that the signature creation timestamp be recent enough at
     the time of verification, the verification passes.
-/
/-- The HTTP side of the wire. -/
structure Http (f : Formats) where
  /-- Structured Field types of the fields a signature may cover. -/
  fields : SignatureBase.StructuredFields
  /-- The received HTTP message of a parsed request. -/
  context : Request f → SignatureBase.Context
  /-- §11.3.4 step 4: the label of the Signature-Key member being verified. -/
  label : Request f → Option String

/- RFC text (verbatim):
RFC 9421 3.2:
  3.2.  Verifying a Signature

     Verification of an HTTP message signature is a process that takes as
     its input the signature context (including the target message,
     particularly its Signature and Signature-Input fields) and the
     requirements for the application.  The output of the verification is
     either a positive verification or an error.

     In order to verify a signature, a verifier MUST apply the following
     algorithm:

     1.  Parse the Signature and Signature-Input fields as described in
         Sections 4.1 and 4.2, and extract the signatures to be verified
         and their labels.

         1.1.  If there is more than one signature value present,
               determine which signature should be processed for this
               message based on the policy and configuration of the
               verifier.  If an applicable signature is not found, produce
               an error.

         1.2.  If the chosen Signature field value does not have a
               corresponding Signature-Input field value (i.e., one with
               the same label), produce an error.

     2.  Parse the values of the chosen Signature-Input field as a
         parameterized Inner List to get the ordered list of covered
         components and the signature parameters for the signature to be
         verified.

     3.  Parse the value of the corresponding Signature field to get the
         byte array value of the signature to be verified.

     4.  Examine the signature parameters to confirm that the signature
         meets the requirements described in this document, as well as any
         additional requirements defined by the application such as which
         message components are required to be covered by the signature
         (Section 3.2.1).

     5.  Determine the verification key material for this signature.  If
         the key material is known through external means such as static
         configuration or external protocol negotiation, the verifier will
         use the applicable technique to obtain the key material from this
         external knowledge.  If the key is identified in the signature
         parameters, the verifier will dereference the key identifier to
         appropriate key material to use with the signature.  The verifier
         has to determine the trustworthiness of the key material for the
         context in which the signature is presented.  If a key is
         identified that the verifier does not know or trust for this
         request or that does not match something preconfigured, the
         verification MUST fail.

     6.  Determine the algorithm to apply for verification:

         6.1.  Start with the set of allowable algorithms known to the
               application.  If any of the following steps select an
               algorithm that is not in this set, the signature validation
               fails.

         6.2.  If the algorithm is known through external means such as
               static configuration or external protocol negotiation, the
               verifier will use that algorithm.

         6.3.  If the algorithm can be determined from the keying
               material, such as through an algorithm field on the key
               value itself, the verifier will use that algorithm.

         6.4.  If the algorithm is explicitly stated in the signature
               parameters using a value from the "HTTP Signature
               Algorithms" registry, the verifier will use the referenced
               algorithm.

         6.5.  If the algorithm is specified in more than one location
               (e.g., a combination of static configuration, the algorithm
               signature parameter, and the key material itself), the
               resolved algorithms MUST be the same.  If the algorithms
               are not the same, the verifier MUST fail the verification.

     7.  Use the received HTTP message and the parsed signature parameters
         to recreate the signature base, using the algorithm defined in
         Section 2.5.  The value of the @signature-params input is the
         value of the Signature-Input field for this signature serialized
         according to the rules described in Section 2.3.  Note that this
         does not include the signature's label from the Signature-Input
         field.

     8.  If the key material is appropriate for the algorithm, apply the
         appropriate HTTP_VERIFY cryptographic verification algorithm to
         the signature, recalculated signature base, key material, and
         signature value.  The HTTP_VERIFY primitive and several concrete
         algorithms are defined in Section 3.3.

     9.  The results of the verification algorithm function are the final
         results of the cryptographic verification function.

     If any of the above steps fail or produce an error, the signature
     validation fails.

     For example, verifying the signature with the label sig1 of the
     following message with the test-key-rsa-pss key (see Appendix B.1.2)
     and the RSASSA-PSS algorithm described in Section 3.3.1:

     NOTE: '\' line wrapping per RFC 8792

     POST /foo?param=Value&Pet=dog HTTP/1.1
     Host: example.com
     Date: Tue, 20 Apr 2021 02:07:55 GMT
     Content-Type: application/json
     Content-Digest: sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX+T\
       aPm+AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:
     Content-Length: 18
     Signature-Input: sig1=("@method" "@authority" "@path" \
       "content-digest" "content-length" "content-type")\
       ;created=1618884473;keyid="test-key-rsa-pss"
     Signature: sig1=:HIbjHC5rS0BYaa9v4QfD4193TORw7u9edguPh0AW3dMq9WImrl\
       FrCGUDih47vAxi4L2YRZ3XMJc1uOKk/J0ZmZ+wcta4nKIgBkKq0rM9hs3CQyxXGxH\
       LMCy8uqK488o+9jrptQ+xFPHK7a9sRL1IXNaagCNN3ZxJsYapFj+JXbmaI5rtAdSf\
       SvzPuBCh+ARHBmWuNo1UzVVdHXrl8ePL4cccqlazIJdC4QEjrF+Sn4IxBQzTZsL9y\
       9TP5FsZYzHvDqbInkTNigBcE9cKOYNFCn4D/WM7F6TNuZO9EgtzepLWcjTymlHzK7\
       aXq6Am6sfOrpIC49yXjj3ae6HRalVc/g==:

     {"hello": "world"}

     With the additional requirements that at least the method, authority,
     path, content-digest, content-length, and content-type entries be
     signed, and that the signature creation timestamp be recent enough at
     the time of verification, the verification passes.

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
/-- The RFC 9421 §3.2 verifier AAuth §11.3.4 describes for one request and
    key. The signature is the one labelled like the Signature-Key member.
    `created` is required and is the time the parsed input reports, and the
    base components of §11.3.3.1 are covered. The key is the one conveyed by
    Signature-Key and the algorithm comes from that key: "verifiers MUST
    ignore [alg] if present" (§11.3.3.2), so an `alg` parameter names the
    key's algorithm and nothing else. -/
def verifier (wire : Jose f) (http : Http f) (key : Key) (request : Request f)
    (input : SignatureInput f) : SignatureBase.Verifier Wire.Bytes Algorithm where
  select := fun _ => http.label request
  requirements := fun received =>
    AAuth.SignatureProfile.aauthCreated received == some (input.created.toNat : Int) &&
      AAuth.SignatureProfile.covers received
        (SignatureBase.plainComponents ["@method", "@authority", "@path", "signature-key"])
  key := fun _ => some (wire.publicKey key)
  allowed := fun algorithm => decide (permittedAlgorithm algorithm)
  configured := none
  ofKey := fun _ => some key.algorithm
  registry := fun _ => some key.algorithm
  appropriate := fun _ _ => true
  httpVerify := fun algorithm base publicKey signature =>
    wire.verifies algorithm publicKey (wireOctets base) (wireOctets signature)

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
-/
/-- §11.3.4 on the wire: RFC 9421 verification of the received message
    succeeds under the AAuth verifier for this key. -/
def HttpOnWire (wire : Jose f) (http : Http f) (key : Key) (request : Request f) : Prop :=
  ∃ input, request.signature = some input ∧
    SignatureBase.verifyMessage http.fields (verifier wire http key request input)
      (http.context request) = .ok ()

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

RFC 8037 3.1.2:
     Verification is performed by applying the verification algorithm
     defined in [RFC8032] to the public key (as public key), the JWS
     Signing Input (as message), and the JWS Signature (as signature).
     All inputs are octet strings.  If the algorithm accepts, the
     signature is valid; otherwise, the signature is invalid.

RFC 9421 3.2:
     9.  The results of the verification algorithm function are the final
         results of the cryptographic verification function.

RFC 7515 5.2:
     2.  Base64url-decode the encoded representation of the JWS Protected
         Header, following the restriction that no line breaks,
         whitespace, or other additional characters have been used.

     3.  Verify that the resulting octet sequence is a UTF-8-encoded
         representation of a completely valid JSON object conforming to
         RFC 7159 [RFC7159]; let the JWS Protected Header be this JSON
         object.
-/
/-- An adapter's `Interface` says on the wire what the machines take it to
    say, and accepts what the wire verifies. -/
structure Realizes (api : Interface f) (wire : Jose f) (http : Http f) : Prop where
  /-- RFC 7515 §5.2 steps 2, 3 and 6: the envelope's segments are base64url
  (RFC 7515 §2, with the RFC 4648 §3.5 pad-bit choice) and its header and
  claims are UTF-8 JSON objects (RFC 8259, RFC 7515 §10.13). -/
  decode64 : ∃ pad, wire.decode64 = JoseProtoSpec.decode64 pad
  objects : wire.protectedObject = JoseObject ∧ wire.claimsObject = JoseObject
  /-- RFC 8037 §3.1.2: "If the algorithm accepts, the signature is valid":
  a token that validates on the wire is authentic (§11.5.2 step 2). -/
  jwtComplete : ∀ token, JwtOnWire api wire token → api.authenticJwt token
  /-- RFC 9421 §3.2 step 9: "The results of the verification algorithm
  function are the final results of the cryptographic verification
  function": a request that verifies on the wire is authentic (§11.3.4
  step 7). -/
  httpComplete : ∀ key request, HttpOnWire wire http key request → api.authenticHttp key request
  /-- Ed25519 verification is RFC 8032 §5.1.7. -/
  ed25519 : ∀ key message signature,
    wire.verifies .ed25519 key message signature =
      CryptoSpec.ed25519Verify wire.equation.usesCofactor key message signature
  /-- `authenticJwt` is JWS and JWT validation of the envelope (§11.5.2). -/
  jwt : ∀ token, api.authenticJwt token → JwtOnWire api wire token
  /-- `decodes` is JWK validation of the key (§11.3.1). -/
  key : ∀ key, api.decodes key → key.algorithm = .ed25519 → Ed25519KeyOnWire wire key
  /-- `thumbprint` is the RFC 7638 thumbprint of the key. -/
  thumbprint : ∀ key, api.decodes key → ThumbprintOnWire api wire key
  /-- `authenticHttp` is RFC 9421 verification of the message (§11.3.4). -/
  http : ∀ key request, api.authenticHttp key request → HttpOnWire wire http key request
  /-- Interned names are compared as exact strings (§§5.2, 11.1.1). -/
  exact : api.ExactComparison

/-- A token the common verifier accepts is, on the wire, a JWS that validates
    under the issuer's key with an unexpired `exp`: `validateJwt` refines
    RFC 7515 §5.2 and RFC 7519 §7.2 as §11.5.2 applies them. -/
theorem validateJwt_on_wire (api : Interface f) (wire : Jose f) (http : Http f)
    (realized : Realizes api wire http) (now : Time) (kind : TokenKind) (metadata : Metadata)
    (token : Jwt f) (accepted : validateJwt api now kind metadata token = .ok ()) :
    JwtOnWire api wire token ∧ token.claims.common.typ = kind ∧
      token.claims.common.dwk = metadata ∧ api.validIssuer token.claims.common.iss ∧
      now.toNat < token.claims.common.exp.toNat := by
  have := api.issuerOK token.claims.common.iss
  have := api.jwtOK token
  by_cases typ : token.claims.common.typ = kind <;>
    by_cases dwk : token.claims.common.dwk = metadata <;>
    by_cases alg : permittedAlgorithm token.claims.common.alg <;>
    by_cases issuer : api.validIssuer token.claims.common.iss <;>
    by_cases signed : api.authenticJwt token <;>
    by_cases live : now.toNat < token.claims.common.exp.toNat <;>
    by_cases capped : kind = .person ∨ kind = .auth <;>
    by_cases short : token.claims.common.exp.toNat ≤ token.claims.common.iat.toNat + 3600 <;>
    simp_all [validateJwt, validateJwtClaims, validateExpiry, bind, Except.bind]
  all_goals exact realized.jwt token signed

/-- A request whose HTTP proof the machines accept verifies under RFC 9421
    §3.2 on the wire, with a usable key. -/
theorem validateHttpProof_on_wire (p : Profile) (api : Interface f) (wire : Jose f)
    (http : Http f) (realized : Realizes api wire http) (now : Time) (request : Request f)
    (key : Key) (input : SignatureInput f)
    (accepted : validateHttpProof p api now request key input = .ok ()) :
    HttpOnWire wire http key request ∧ api.jwkOK key := by
  unfold validateHttpProof at accepted
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at accepted
  repeat' split at accepted
  all_goals first
    | contradiction
    | (have usable : api.jwkOK key := by simp_all
       have proved : api.authenticHttp key request := by simp_all
       exact ⟨realized.http key request proved, usable⟩)

end AAuth.Wire

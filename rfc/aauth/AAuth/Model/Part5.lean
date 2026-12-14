module

public import AAuth.Model.Part4

@[expose] public section

namespace AAuth

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.2.2:
  7.2.2.  PS Response

     The PS returns one of:

     *Direct grant response* (200):

     {
       "auth_token": "eyJhbGc...",
       "expires_in": 3600
     }

     *User interaction required* (202): a deferred response with
     requirement=interaction Section 11.6.3, of the same shape as
     Section 6.2.  In four-party mode the PS may also pass a clarification
     from the AS through to the agent this way Section 9.1.

     An agent MAY have several token requests pending at the PS at once,
     for example when a mission needs several resources.  Each has its own
     pending URL and lifecycle, and the PS MUST handle them independently.
     How the PS manages concurrent user interactions, by batching consent
     prompts or serializing them, is its own choice.

draft-hardt-oauth-aauth-protocol-11 7.3:
  7.3.  User Interaction

     Issuing a token may require the person.  When a server responds with
     202 and requirement=interaction, the agent directs the user to the
     interaction url with the code, optionally relaying through its PS
     first, using the mechanics defined in Section 11.6.3 and
     Section 11.6.3.2.  Two details apply when the agent directs the user
     itself.

     When the agent has a browser, it MAY append a callback parameter,
     constructed from its callback_endpoint metadata:

     {url}?code={code}&callback={callback_url}

     When present, the server redirects the user's browser to the callback
     URL after the user completes the action.  Without it, the server
     displays a completion page and the agent relies on polling.

     The code is single-use: once the user arrives with a valid code, it
     is consumed.  The server hosting the interaction URL MAY instead
     complete the interaction over a channel it already controls, such as
     a notification the person taps, without the person visiting url or
     presenting code; the code is consumed at that completion, and the
     pending URL returns the terminal response Section 11.8.  Only the
     host of url can complete an interaction this way.
-/
inductive Decision where
  | approve | deny
  deriving DecidableEq, Repr

/- States no RFC rule: the model's capacity bounds on untrusted input lists; the draft sets none. -/
structure Limits where
  entries : Nat
  operations : Nat
  components : Nat
  window : Nat := 60
  pendingTTL : Nat := 300
  resultTTL : Nat := 60
  retryAfter : Nat := 0

/- States no RFC rule: the deployment choices the draft leaves open (window, tolerances, retained-result lifetime); each is quoted where it is used. -/
structure Profile where
  limits : Limits
  personServer : Name
  resource : Name
  agentProvider : Name
  authEndpoint : Target
  authorizationEndpoint : Target
  revokeEndpoint : Target
  personRevokeEndpoint : Option Target := none
  additional : List Component := []
  classReference : Option R3Ref := none
  /-- A permissive draft receiver may omit revocation entirely. This machine models receipt. -/
  revokeSkew : Nat := 0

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
-/
/-- Adapters supply parsed-value and cryptographic predicates. A yes decision for JWT
    authentication binds all claims to the envelope; a yes decision for HTTP binds the
    signature to the chosen key, covered components and physical HTTP message.
    A document adapter validates the served bytes against the digest and parsed document.
    The parameter comparison covers both direct JSON values and digest-valued fields.
    `AAuth.Wire` states what each of these means on the wire, in the terms of the JOSE
    and HTTP Message Signatures protocol specifications. -/
structure Interface (f : Formats) where
  /-- The exact characters an interned identifier stands for. Identifier grammar
      (§§5.2, 11.1.1) is checked on these characters. -/
  text : Name → Text
  /-- The algorithm-determining members of a key's JWK, as received. -/
  jwk : Key → Jwk
  /-- The JOSE Implementation Requirements column: whether an identifier is "Prohibited". -/
  joseProhibited : Text → Bool
  /-- The interned name of a registered algorithm identifier other than Ed25519 and ES256. -/
  registeredAlgorithm : Text → Name
  /-- Whether the JWK of a registered algorithm other than Ed25519 and ES256 has the key
      type and curve its registration requires. -/
  otherAgrees : Jwk → Bool
  /-- The JWK is structurally valid and decodes to a public key of its algorithm
      (§§7.1.4, 9.4.3: "Reject missing cnf.jwk, kty, or type-specific members"). -/
  decodes : Key → Prop
  decodesOK : ∀ k, Decidable (decodes k)
  supports : Algorithm → Prop
  supportsAlgorithm : ∀ a, Decidable (supports a)
  authenticJwt : Jwt f → Prop
  jwtOK : ∀ j, Decidable (authenticJwt j)
  joseEq : DecidableEq f.Jose
  authenticHttp : Key → Request f → Prop
  httpOK : ∀ k r, Decidable (authenticHttp k r)
  authenticBody : Request f → Prop
  bodyOK : ∀ r, Decidable (authenticBody r)
  actorKey : Name → Metadata → Name → Option Key
  thumbprint : Key → Name
  signedResource : ResourceClaims f → f.Jose
  signedAuth : AuthClaims f → f.Jose
  loadDocument : R3Ref → Option (Document f)
  createProposal : Call f → Option (Document f)
  chooseDelivery : Call f → Delivery := fun _ => .hold202
  validDocument : Document f → Prop
  documentOK : ∀ d, Decidable (validDocument d)
  sameParameters : Call f → Call f → Prop
  parametersOK : ∀ a b, Decidable (sameParameters a b)
  scopeAllows : f.Scope → Operation → Prop
  scopeOK : ∀ s op, Decidable (scopeAllows s op)
  authorizeScope : Issue f → f.Scope → Decision := fun _ _ => .deny
  consent : Issue f → Document f → Decision
  classGrant : OperationSet → Grant
  execute : Call f → Name

/- States no RFC rule: the issuer's fresh values (time, key id, jti) for one issued token. -/
structure Stamp where
  now : Time
  jti : Name := 0
  kid : Name := 0
  pending : Name := 0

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
-/
def permittedAlgorithm : Algorithm → Prop
  | .prohibited => False
  | _ => True

instance (a : Algorithm) : Decidable (permittedAlgorithm a) := by
  cases a <;> unfold permittedAlgorithm <;> infer_instance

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
/-- §11.5.2 step 4: "Verify iss is a valid server identifier Section 11.1.1." -/
def Interface.validIssuer (api : Interface f) (issuer : Name) : Prop :=
  Identifiers.serverIdentifier (api.text issuer) = true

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
def Interface.issuerOK (api : Interface f) (issuer : Name) : Decidable (api.validIssuer issuer) := by
  unfold Interface.validIssuer
  infer_instance

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 5.2:
  5.2.  Agent Identifiers

     An AP assigns each agent an identifier: a URI using the aauth scheme,
     of the form aauth:local@domain, where domain is the AP's domain.  The
     local part MUST consist of ASCII letters (A-Za-z), digits (0-9),
     hyphen (-), underscore (_), plus (+), and period (.).  The local part
     MUST NOT be empty and MUST NOT exceed 255 characters.  The domain
     part MUST be a valid domain name conforming to the server identifier
     requirements Section 11.1.1 (without scheme).

     The plus character (+) is RESERVED as the sub-agent delimiter
     Section 10.2.  A top-level agent's local part MUST NOT contain +. A
     sub-agent's local part MUST be its parent's local part, followed by
     +, followed by a non-empty discriminator (for example,
     planner.7f3c+search1).  This naming is for operational readability
     only — a sub-agent's identifier shows its parent at a glance in logs.
     Parties MUST NOT parse the local part for protocol decisions; the
     parent_agent claim Section 10.2 is the authoritative sub-agent marker
     and names the parent.

     Valid agent identifiers:

     *  aauth:assistant-v2@agent.example
     *  aauth:planner.7f3c@vendor.example (top-level)
     *  aauth:planner.7f3c+search1@vendor.example (sub-agent of
        planner.7f3c)

     Invalid agent identifiers:

     *  My Agent@agent.example (space in local part)
     *  @agent.example (empty local part)
     *  agent@http://agent.example (domain includes scheme)

     Implementations MUST perform exact string comparison on agent
     identifiers (case-sensitive): aauth:Agent@agent.example and
     aauth:agent@agent.example are different agents, and an implementation
     MUST NOT case-fold the local part.

     An agent identifier is stable across key rotations.  The agent token
     binds it to the agent's current signing key.
-/
/-- §5.2: an agent identifier is `aauth:local@domain` in the domain of the agent
    provider that issued the agent token. -/
def Interface.validAgent (api : Interface f) (provider agent : Name) : Prop :=
  Identifiers.agentOfProvider (api.text provider) (api.text agent) = true

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 5.2:
  5.2.  Agent Identifiers

     An AP assigns each agent an identifier: a URI using the aauth scheme,
     of the form aauth:local@domain, where domain is the AP's domain.  The
     local part MUST consist of ASCII letters (A-Za-z), digits (0-9),
     hyphen (-), underscore (_), plus (+), and period (.).  The local part
     MUST NOT be empty and MUST NOT exceed 255 characters.  The domain
     part MUST be a valid domain name conforming to the server identifier
     requirements Section 11.1.1 (without scheme).

     The plus character (+) is RESERVED as the sub-agent delimiter
     Section 10.2.  A top-level agent's local part MUST NOT contain +. A
     sub-agent's local part MUST be its parent's local part, followed by
     +, followed by a non-empty discriminator (for example,
     planner.7f3c+search1).  This naming is for operational readability
     only — a sub-agent's identifier shows its parent at a glance in logs.
     Parties MUST NOT parse the local part for protocol decisions; the
     parent_agent claim Section 10.2 is the authoritative sub-agent marker
     and names the parent.

     Valid agent identifiers:

     *  aauth:assistant-v2@agent.example
     *  aauth:planner.7f3c@vendor.example (top-level)
     *  aauth:planner.7f3c+search1@vendor.example (sub-agent of
        planner.7f3c)

     Invalid agent identifiers:

     *  My Agent@agent.example (space in local part)
     *  @agent.example (empty local part)
     *  agent@http://agent.example (domain includes scheme)

     Implementations MUST perform exact string comparison on agent
     identifiers (case-sensitive): aauth:Agent@agent.example and
     aauth:agent@agent.example are different agents, and an implementation
     MUST NOT case-fold the local part.

     An agent identifier is stable across key rotations.  The agent token
     binds it to the agent's current signing key.
-/
def Interface.agentOK (api : Interface f) (provider agent : Name) :
    Decidable (api.validAgent provider agent) := by
  unfold Interface.validAgent
  infer_instance

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 5.2:
  5.2.  Agent Identifiers

     An AP assigns each agent an identifier: a URI using the aauth scheme,
     of the form aauth:local@domain, where domain is the AP's domain.  The
     local part MUST consist of ASCII letters (A-Za-z), digits (0-9),
     hyphen (-), underscore (_), plus (+), and period (.).  The local part
     MUST NOT be empty and MUST NOT exceed 255 characters.  The domain
     part MUST be a valid domain name conforming to the server identifier
     requirements Section 11.1.1 (without scheme).

     The plus character (+) is RESERVED as the sub-agent delimiter
     Section 10.2.  A top-level agent's local part MUST NOT contain +. A
     sub-agent's local part MUST be its parent's local part, followed by
     +, followed by a non-empty discriminator (for example,
     planner.7f3c+search1).  This naming is for operational readability
     only — a sub-agent's identifier shows its parent at a glance in logs.
     Parties MUST NOT parse the local part for protocol decisions; the
     parent_agent claim Section 10.2 is the authoritative sub-agent marker
     and names the parent.

     Valid agent identifiers:

     *  aauth:assistant-v2@agent.example
     *  aauth:planner.7f3c@vendor.example (top-level)
     *  aauth:planner.7f3c+search1@vendor.example (sub-agent of
        planner.7f3c)

     Invalid agent identifiers:

     *  My Agent@agent.example (space in local part)
     *  @agent.example (empty local part)
     *  agent@http://agent.example (domain includes scheme)

     Implementations MUST perform exact string comparison on agent
     identifiers (case-sensitive): aauth:Agent@agent.example and
     aauth:agent@agent.example are different agents, and an implementation
     MUST NOT case-fold the local part.

     An agent identifier is stable across key rotations.  The agent token
     binds it to the agent's current signing key.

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
/-- §§5.2 and 11.1.1: "Implementations MUST perform exact string comparison" on agent
    and server identifiers. The machines compare interned names, so two names are equal
    exactly when their characters are. -/
def Interface.ExactComparison (api : Interface f) : Prop :=
  ∀ a b : Name, api.text a = api.text b → a = b

theorem Interface.exact_comparison (api : Interface f) (exact : api.ExactComparison)
    (a b : Name) : a = b ↔ api.text a = api.text b :=
  ⟨fun same => same ▸ rfl, exact a b⟩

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
-/
/-- The algorithm §11.3.1 determines for a key from its JWK `alg` member. -/
def Interface.keyAlgorithm (api : Interface f) (key : Key) : Algorithm :=
  Algorithm.ofJose api.joseProhibited api.registeredAlgorithm (api.jwk key).alg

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
-/
/-- A key AAuth conveys or references is usable (§§11.3.1, 11.5.1): its algorithm is the
    one its `alg` member determines, that algorithm is present, fully specified and not
    refused, its `kty` and `crv` agree with it, and the JWK decodes to a public key. -/
def Interface.jwkOK (api : Interface f) (key : Key) : Prop :=
  key.algorithm = api.keyAlgorithm key ∧ permittedAlgorithm key.algorithm ∧
    (api.jwk key).agrees api.otherAgrees = true ∧ api.decodes key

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
-/
def Interface.keyOK (api : Interface f) (key : Key) : Decidable (api.jwkOK key) := by
  unfold Interface.jwkOK
  haveI := api.decodesOK key
  infer_instance

/-- Every identifier §§11.3.1 and 11.5.1 name as unusable is refused, whatever the
    registry and interning the adapter supplies; so is an absent `alg`. -/
theorem refused_algorithm_not_permitted (joseProhibited : Text → Bool) (registered : Text → Name)
    (name : Text) (refused : name ∈ refusedAlgorithmNames) :
    ¬ permittedAlgorithm (Algorithm.ofJose joseProhibited registered (some name)) := by
  simp only [refusedAlgorithmNames, List.mem_cons, List.not_mem_nil, or_false] at refused
  rcases refused with rfl | rfl | rfl | rfl | rfl <;>
    simp [Algorithm.ofJose, refusedAlgorithmNames, permittedAlgorithm]

theorem absent_algorithm_not_permitted (joseProhibited : Text → Bool) (registered : Text → Name) :
    ¬ permittedAlgorithm (Algorithm.ofJose joseProhibited registered none) := by
  simp [Algorithm.ofJose, permittedAlgorithm]

theorem prohibited_algorithm_not_permitted (joseProhibited : Text → Bool)
    (registered : Text → Name) (name : Text) (prohibited : joseProhibited name = true) :
    ¬ permittedAlgorithm (Algorithm.ofJose joseProhibited registered (some name)) ∨
      name = ['E', 'd', '2', '5', '5', '1', '9'] ∨ name = ['E', 'S', '2', '5', '6'] := by
  by_cases ed : name = ['E', 'd', '2', '5', '5', '1', '9']
  · exact .inr (.inl ed)
  · by_cases es : name = ['E', 'S', '2', '5', '6']
    · exact .inr (.inr es)
    · exact .inl (by simp [Algorithm.ofJose, ed, es, prohibited, permittedAlgorithm])


end AAuth

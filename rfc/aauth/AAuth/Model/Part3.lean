module

public import AAuth.Model.Part2

@[expose] public section

namespace AAuth

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 5.3.1:
  5.3.1.  Agent Token Structure

     An agent token is a JWT with typ: aa-agent+jwt.  Its header and the
     claims iss, dwk, jti, iat, exp, and cnf are as defined in
     Section 11.5.1, with:

     *  iss: Agent provider URL
     *  dwk: aauth-agent.json
     *  cnf: jwk is the agent's public key
     *  exp: Agent tokens SHOULD NOT have a lifetime exceeding 24 hours.

     Required payload claims specific to agent tokens: - sub: Agent
     identifier (stable across key rotations)

     Optional payload claims: - ps: The HTTPS URL of the agent's person
     server.  Configured per agent instance.  When present, it tells a
     resource that the agent has a person server and which one, before the
     resource has verified a person token — enough to decide whether to
     challenge for one.  The PS of an issued authorization is the iss of
     the person token the resource verified Section 7.1.2, not this claim.
     This claim is distinct from iss (which identifies the agent provider
     that issued the token). - parent_agent: Sub-agent marker
     Section 10.2.  When present, the agent is a sub-agent and the value
     is the identifier of its parent agent.  A sub-agent MUST NOT request
     authorization directly; its parent obtains auth tokens on its behalf
     Section 10.2.

     Agent providers MAY include additional claims in the agent token.
     Companion specifications may define additional claims for use by PSes
     or ASes in policy evaluation — for example, software attestation,
     platform integrity, secure enclave status, workload identity
     assertions, or software publisher identity.  PSes and ASes MUST
     ignore unrecognized claims.
-/
structure AgentClaims where
  common : Common
  sub : Name
  key : Key
  ps : Option Name := none

/- RFC text (verbatim):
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
structure PersonClaims where
  common : Common
  bound : Bound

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
structure ResourceClaims (f : Formats) where
  common : Common
  aud : Name
  identity : Identity
  presentedJti : Name
  agentJkt : Name
  scope : Option f.Scope
  account : Option Name
  loginHint : Option Name
  r3 : Option R3Ref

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
-/
structure AuthClaims (f : Formats) where
  common : Common
  bound : Bound
  scope : Option f.Scope
  account : Option Name
  grant : Option Grant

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
inductive Claims (f : Formats) where
  | agent (claims : AgentClaims)
  | person (claims : PersonClaims)
  | resource (claims : ResourceClaims f)
  | auth (claims : AuthClaims f)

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
def Claims.common : Claims f → Common
  | .agent c => c.common
  | .person c => c.common
  | .resource c => c.common
  | .auth c => c.common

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
structure Jwt (f : Formats) where
  claims : Claims f
  jose : f.Jose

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
-/
/-- A signed body is parsed once. The HTTP adapter authenticates these same parsed
    components, including the signature-key label and original body where required. -/
inductive Component where
  | method | authority | path | signatureKey | contentDigest | contentType | query
  | extra (name : Name)
  deriving DecidableEq, Repr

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
-/
inductive Method where
  | get | post | other (name : Name)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.1.2:
  11.1.2.  Endpoint and Other URLs

     The auth_token_endpoint, person_token_endpoint,
     authorization_endpoint, mission_endpoint, and callback_endpoint
     values MUST use the https scheme and MUST NOT contain a query string
     or a fragment.  The jwks_uri, tos_uri, policy_uri, logo_uri, and
     logo_dark_uri values MUST use the https scheme.

     One exception: when localhost_callback_allowed is true in the agent's
     metadata, the agent MAY use a loopback callback URL with the http
     scheme (http://localhost or http://127.0.0.1, any port) as the
     callback parameter to the interaction endpoint, in place of its
     callback_endpoint.
-/
structure Target where
  authority : Name
  path : Name
  deriving DecidableEq, Repr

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
inductive SignatureKey (f : Formats) where
  | jwt (token : Jwt f)
  | server (id : Name) (dwk : Metadata) (kid : Name)
  | unsupported (scheme : Name)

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
structure SignatureInput (f : Formats) where
  created : Time
  covered : List Component
  key : SignatureKey f
  keyid : Option Name
  signature : f.Signature
  expires : Option Time := none

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 6.5:
  6.5.  Auth Token Required

     A resource that needs consent or policy for a scope answers with 401,
     requirement=auth-token, and a resource-token parameter carrying a
     resource token JWT Section 6.7.1:

     HTTP/1.1 401 Unauthorized
     AAuth-Requirement: requirement=auth-token; resource-token="eyJ..."

     A resource MUST use requirement=auth-token when an auth token is
     required, and the header MUST include the resource-token parameter.
     The agent MUST extract and verify the resource token Section 6.7.3
     and present it to its PS's auth token endpoint Section 7.2 to obtain
     an auth token.  It then retries, presenting the auth token via
     Signature-Key Section 9.4.2.

     A resource issues a resource token only after verifying a person
     token or an auth token on the request Section 6.7.  A request that
     carried neither is answered with requirement=person-token instead.  A
     resource MAY also send 402 Payment Required with the same header when
     payment is additionally required Section 11.6.

     A resource MAY return requirement=auth-token with a new resource
     token to a request that already carries an auth token, when the
     request needs more authorization than the token provides.  Agents
     MUST be prepared for this step-up at any time.

draft-hardt-oauth-aauth-protocol-11 6.5.1:
  6.5.1.  Deferred Delivery

     A resource MAY instead deliver the same requirement as a 202 Accepted
     deferred response Section 11.8, holding the invocation rather than
     requiring the agent to retry it:

     HTTP/1.1 202 Accepted
     Location: /pending/f7a3b9c
     Retry-After: 5
     Cache-Control: no-store
     AAuth-Requirement: requirement=auth-token; resource-token="eyJ..."

     {
       "status": "pending"
     }

     The agent obtains an auth token exactly as in the 401 case, then
     polls the pending URL with signed GET requests, presenting the auth
     token via Signature-Key once it holds one.  The resource executes the
     held invocation on the first poll that presents a valid auth token
     and answers with the invocation's response.

     Completion consumes the pending record.  The resource MUST retain the
     record, with the invocation's result, at least until the auth token's
     exp, and MUST answer a repeated presentation of the same auth token
     at the pending URL from that result rather than executing again: a
     response can be lost in transit, and the agent cannot otherwise tell
     "not executed" from "executed, response lost".  The record is keyed
     by the auth token's jti.  If the resource token expires before the
     agent obtains an auth token, the resource MAY include a fresh one in
     the AAuth-Requirement header of a later poll response.

     Which delivery to use is the resource's choice, per invocation.  The
     401 needs no state and works on any transport; the 202 suits a
     resource that can hold the invocation.  Agents MUST support both.
-/
inductive Delivery where
  | retry401 | hold202
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 10.1:
  10.1.  Proposal Document

     In addition to the R3 document fields Section 7, a per-call proposal
     carries:

     *operations* (REQUIRED).  The single r3_per_call operation being
     invoked, in the resource's vocabulary.

     *parameters* (REQUIRED).  The concrete parameters of the call,
     machine-readable, for the issuer to evaluate and the resource to
     bind.  A large or sensitive value MAY be represented by a digest
     object in place of the inline value:

     *  s256 (REQUIRED).  BASE64URL(SHA-256(value-bytes)) of the parameter
        value as it will be presented at call time.
     *  excerpt (OPTIONAL).  A short, human-readable excerpt of the value
        for display.
     *  media_type (OPTIONAL).  The media type of the value.

     *result* (OPTIONAL).  What the resource holds, present only when the
     resource has already run the operation and is seeking approval to
     release the result to the agent Section 10.4.  Its absence means the
     call has not run and the approval is for execution.

     Its members are resource-defined.  They describe the result in terms
     the issuer can evaluate and the PS can act on — how many records came
     back, which categories of data they hold — and they are what a later
     request from the same agent is judged against Section 10.4.  The
     result itself is not carried, and the prose a person reads belongs in
     display, as it does for any other proposal.

     *display* (RECOMMENDED).  Per-call human context for the user's
     approval decision.  In addition to the structured fields defined in
     Section 7, a proposal's display MAY include a detail Markdown string.
     The following sections are RECOMMENDED as a convention (not normative
     requirements): ## Action, ## To / ## Recipient, ## Details, ##
     Content (excerpt), ## Irreversible.

     {
       "vocabulary": "urn:aauth:vocabulary:mcp",
       "operations": [ { "tool": "send_email" } ],
       "parameters": {
         "to": "mom@example.com",
         "subject": "Dinner Sunday?",
         "body": { "s256": "aBcD…", "excerpt": "Hi Mom, are you free…", "media_type": "text/plain" }
       },
       "display": {
         "summary": "Send an email as you",
         "detail": "## Action\nSend an email\n\n## To\nmom@example.com\n\n## Details\nSubject: Dinner Sunday?\n\n## Content\nHi Mom, are you free…"
       }
     }
-/
structure Call (f : Formats) where
  operation : Operation
  parameters : f.Json

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 7.1:
  7.1.  Fields

     *vocabulary* (REQUIRED).  The vocabulary URI identifying how
     operations are expressed.  MUST match one of the vocabularies the
     resource advertises in r3_vocabularies.

     *operations* (REQUIRED).  An array of operations covered by this R3
     document, using the vocabulary-specific structure defined in
     Section 4.3.1 through Section 4.3.7.  This is the same format used in
     the agent's r3_operations request and in the auth token's r3_granted
     and r3_per_call claims.

     *account* (OPTIONAL).  Present when the authorization endpoint
     request carried an account parameter
     ([I-D.hardt-oauth-aauth-protocol], Account Binding), carrying that
     same value.  It identifies which account at the resource this
     authorization covers.

     When account is present, the display section SHOULD name the account
     in terms the person recognises.  The value itself is an identifier in
     the resource's namespace and may be opaque — a numeric company id, a
     workspace key — so a consent screen rendering it verbatim tells the
     person nothing about which of their accounts is being authorized.
     The resource holds the human-readable name and display is where it
     belongs; a PS renders display and is not expected to interpret
     account.

     *display* (RECOMMENDED).  Human-readable descriptions of the
     consequences of granting this access.  The resource describes what
     _it_ does, not what the agent intends:

     *  summary (REQUIRED if display present).  A short plain-language
        description suitable for a consent screen.
     *  implications (OPTIONAL).  Side effects of granting this access:
        emails sent, records modified, costs incurred.
     *  data_accessed (OPTIONAL).  What data becomes visible to the
        caller.
     *  irreversible (OPTIONAL).  Plain-language description of actions
        that cannot be undone.

draft-hardt-aauth-r3-00 10.1:
  10.1.  Proposal Document

     In addition to the R3 document fields Section 7, a per-call proposal
     carries:

     *operations* (REQUIRED).  The single r3_per_call operation being
     invoked, in the resource's vocabulary.

     *parameters* (REQUIRED).  The concrete parameters of the call,
     machine-readable, for the issuer to evaluate and the resource to
     bind.  A large or sensitive value MAY be represented by a digest
     object in place of the inline value:

     *  s256 (REQUIRED).  BASE64URL(SHA-256(value-bytes)) of the parameter
        value as it will be presented at call time.
     *  excerpt (OPTIONAL).  A short, human-readable excerpt of the value
        for display.
     *  media_type (OPTIONAL).  The media type of the value.

     *result* (OPTIONAL).  What the resource holds, present only when the
     resource has already run the operation and is seeking approval to
     release the result to the agent Section 10.4.  Its absence means the
     call has not run and the approval is for execution.

     Its members are resource-defined.  They describe the result in terms
     the issuer can evaluate and the PS can act on — how many records came
     back, which categories of data they hold — and they are what a later
     request from the same agent is judged against Section 10.4.  The
     result itself is not carried, and the prose a person reads belongs in
     display, as it does for any other proposal.

     *display* (RECOMMENDED).  Per-call human context for the user's
     approval decision.  In addition to the structured fields defined in
     Section 7, a proposal's display MAY include a detail Markdown string.
     The following sections are RECOMMENDED as a convention (not normative
     requirements): ## Action, ## To / ## Recipient, ## Details, ##
     Content (excerpt), ## Irreversible.

     {
       "vocabulary": "urn:aauth:vocabulary:mcp",
       "operations": [ { "tool": "send_email" } ],
       "parameters": {
         "to": "mom@example.com",
         "subject": "Dinner Sunday?",
         "body": { "s256": "aBcD…", "excerpt": "Hi Mom, are you free…", "media_type": "text/plain" }
       },
       "display": {
         "summary": "Send an email as you",
         "detail": "## Action\nSend an email\n\n## To\nmom@example.com\n\n## Details\nSubject: Dinner Sunday?\n\n## Content\nHi Mom, are you free…"
       }
     }
-/
inductive Description (f : Formats) where
  | class (operations : OperationSet)
  | proposal (call : Call f)
  | release (call : Call f) (summary : f.Json)


end AAuth

module

public import AAuth.Machines

@[expose] public section

namespace AAuth

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 5.3.2:
  5.3.2.  Agent Token Usage

     Agents present agent tokens via the Signature-Key header
     ([I-D.hardt-httpbis-signature-key]) under the jwt scheme:

     Signature-Key: sig=jwt;
         jwt="eyJhbGciOiJFZDI1NTE5IiwidHlwIjoiYWEtYWdlbnQrand0Iiwia2lkIjoiYXAta2V5LTEifQ..."
-/
/-- The signing adapter signs the supplied request and supplies its signature input.
    The issue encoder provides the physical bytes used in the HTTP content digest. -/
structure AgentConfig (f : Formats) where
  key : Key
  credential : Jwt f
  sign : Time → Jwt f → Request f → Option (SignatureInput f)
  encodeIssue : Issue f → f.Bytes

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 5.3.2:
  5.3.2.  Agent Token Usage

     Agents present agent tokens via the Signature-Key header
     ([I-D.hardt-httpbis-signature-key]) under the jwt scheme:

     Signature-Key: sig=jwt;
         jwt="eyJhbGciOiJFZDI1NTE5IiwidHlwIjoiYWEtYWdlbnQrand0Iiwia2lkIjoiYXAta2V5LTEifQ..."

draft-hardt-oauth-aauth-protocol-11 6:
  6.  Resource Access

     An agent calls a resource with a signed request.  The resource serves
     it, or answers with an AAuth-Requirement header naming what it needs
     first Section 11.6.  This section defines the four requirements a
     resource can raise, in the order they ask more of the agent, followed
     by the session token, the authorization endpoint, and the resource
     token.

     +==============+========+=====================+====================+
     | Requirement  | Status | The resource needs  | The agent          |
     +==============+========+=====================+====================+
     | agent-token  | 401    | the agent's         | presents its agent |
     |              |        | identity            | token Section 6.1  |
     +--------------+--------+---------------------+--------------------+
     | interaction  | 202    | the person, at the  | directs the person |
     |              |        | resource's own page | there and polls    |
     |              |        |                     | Section 6.2        |
     +--------------+--------+---------------------+--------------------+
     | person-token | 401    | the person's        | obtains a person   |
     |              |        | identity            | token from its PS  |
     |              |        |                     | Section 6.4        |
     +--------------+--------+---------------------+--------------------+
     | auth-token   | 401 or | consent or policy   | takes the enclosed |
     |              | 202    | for a scope         | resource token to  |
     |              |        |                     | its PS Section 6.5 |
     +--------------+--------+---------------------+--------------------+

                                   Table 2

     The first two involve no person server: the resource decides on the
     agent's identity, or runs its own consent and issues a session token
     Section 6.3.  The last two need the agent's PS.  An agent with no PS
     cannot obtain a person token, so agent-token and interaction are the
     whole of what is available to it.

     A resource MAY handle authorization itself for any request,
     regardless of whether the agent has a PS, and MAY apply different
     requirements to different endpoints.
-/
inductive AgentOperation (f : Formats) where
  | authorize (scope : Option f.Scope) (account : Option Name)
  | authorizeOperations (operations : OperationSet) (scope : Option f.Scope) (account : Option Name)
  | invoke (call : Call f)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.3:
  11.3.3.  Signing (Agent)

     The agent creates an HTTP Message Signature ([RFC9421]) on each
     request, including the Signature-Key, Signature-Input, and Signature
     headers.
-/
/-- Transport routes requests by role and delivers responses from that role's endpoint. -/
inductive AgentOutbound (f : Formats) where
  | resource (request : Request f)
  | person (request : Request f)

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

draft-hardt-oauth-aauth-protocol-11 7.2.1:
  7.2.1.  Auth Token Request

     The agent MUST make a signed POST to the PS's auth_token_endpoint
     with an HTTP Sig Section 11.3, presenting its agent token via the
     Signature-Key header under the jwt scheme.

     *Request parameters:*

     *  resource_token (REQUIRED): The resource token.

     *  presented_token (REQUIRED): The token the agent presented to the
        resource that issued resource_token, whose jti the resource
        token's presented_jti names Section 6.7.1: the person token on the
        first challenge of a grant, or the auth token on a step-up or per-
        call challenge.  The PS verifies it against the resource token
        Section 6.7.2 and, in four-party, passes it to the AS
        Section 9.1.1.  Its exp bounds the auth token issued
        Section 9.4.1.
     *  upstream_token (OPTIONAL): The person token or auth token the
        calling agent presented to the requester, used in call chaining
        Section 10.1.1.  The PS MUST verify it per Section 9.4.5.
     *  subagent_token (OPTIONAL): A sub-agent's agent token, present when
        a parent agent requests authorization on behalf of one of its sub-
        agents Section 10.2.  The signing agent (the parent) MUST be named
        by the subagent_token's parent_agent.
     *  justification (OPTIONAL): A Markdown string declaring why access
        is being requested.  The PS SHOULD present it to the user during
        consent, MUST present it as agent-asserted content Section 7.4,
        and MUST sanitize it before rendering.  The PS MAY log it.  It is
        also the text the user's clarification questions are asked about
        Section 7.5.  This document does not yet define a section
        structure for the value Section 3.
     *  login_hint (OPTIONAL): Hint about who to authorize, per
        [OpenID.Core] Section 3.1.2.1.  When the resource token carries a
        login_hint Section 6.7.1 the agent sends that value unchanged.
     *  tenant (OPTIONAL): Tenant identifier, per OpenID Connect
        Enterprise Extensions 1.0 [OpenID.Enterprise].
     *  domain_hint (OPTIONAL): Domain hint, per OpenID Connect Enterprise
        Extensions 1.0 [OpenID.Enterprise].
     *  prompt (OPTIONAL): Space-delimited, case-sensitive list of values
        specifying whether the PS prompts the user for reauthentication
        and consent, per [OpenID.Core] Section 3.1.2.1.  Defined values:
        none, login, consent, select_account.
     *  platform (OPTIONAL): Identifier for the runtime platform the agent
        runs on.  The value MUST be from the AAuth Platform Value Registry
        Section 15.10.  Describes where the agent runs, not what security
        measures apply there.  For display at the consent screen and the
        connected-agents dashboard.  Agent-attested.
     *  device (OPTIONAL): Short human-readable string identifying the
        device or browser, for display so users can distinguish entries in
        their connected-agents dashboard (e.g., Chrome on macOS, Pixel 8
        (App)).  Opaque to receivers.  MUST consist of UTF-8 printable
        characters only and MUST NOT exceed 64 characters.  Agents MUST
        NOT include personally identifying information beyond what the
        user has chosen.  Agent-attested.
     *  capabilities (OPTIONAL): An array of capability values
        Section 11.7 the agent can handle for this request, the body
        equivalent of the AAuth-Capabilities header, which is not used on

        PS endpoints.  Within a mission, if omitted, the PS uses the
        values captured at approval Section 8.2; if present, it refreshes
        them for this request.

     *Example request:*

     POST /token HTTP/1.1
     Host: ps.example
     Content-Type: application/json
     Prefer: wait=45
     Signature-Key: sig=jwt;jwt="eyJhbGc..."

     {
       "resource_token": "eyJhbGc...",
       "presented_token": "eyJhbGc...",
       "justification": "Find available meeting times"
     }
-/
/-- One in-flight exchange, including any held resource request or Person Server poll. -/
structure AgentExchange (f : Formats) where
  original : Request f
  presented : Jwt f
  operation : AgentOperation f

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

draft-hardt-oauth-aauth-protocol-11 6.7.3:
  6.7.3.  Resource Challenge Verification

     When an agent receives requirement=auth-token:

     1.  Extract the resource-token parameter.
     2.  Decode and verify the resource token JWT.
     3.  Verify iss matches the resource the agent sent the request to.
     4.  Verify agent_jkt matches the JWK Thumbprint of the agent's
         signing key.
     5.  Verify ps matches the agent's own person server, sub the value in
         the token the agent presented, and presented_jti that token's
         jti.
     6.  Verify exp is in the future.
     7.  Send the resource token, with the token the agent presented as
         presented_token, to the agent's PS's auth token endpoint.
-/
structure AgentChallenge (f : Formats) where
  exchange : AgentExchange f
  challenge : ResourceClaims f
  held : Option (Pending × Nat)
  personLocation : Option Name := none

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 5.3.2:
  5.3.2.  Agent Token Usage

     Agents present agent tokens via the Signature-Key header
     ([I-D.hardt-httpbis-signature-key]) under the jwt scheme:

     Signature-Key: sig=jwt;
         jwt="eyJhbGciOiJFZDI1NTE5IiwidHlwIjoiYWEtYWdlbnQrand0Iiwia2lkIjoiYXAta2V5LTEifQ..."

draft-hardt-oauth-aauth-protocol-11 7.2.1:
  7.2.1.  Auth Token Request

     The agent MUST make a signed POST to the PS's auth_token_endpoint
     with an HTTP Sig Section 11.3, presenting its agent token via the
     Signature-Key header under the jwt scheme.

     *Request parameters:*

     *  resource_token (REQUIRED): The resource token.

     *  presented_token (REQUIRED): The token the agent presented to the
        resource that issued resource_token, whose jti the resource
        token's presented_jti names Section 6.7.1: the person token on the
        first challenge of a grant, or the auth token on a step-up or per-
        call challenge.  The PS verifies it against the resource token
        Section 6.7.2 and, in four-party, passes it to the AS
        Section 9.1.1.  Its exp bounds the auth token issued
        Section 9.4.1.
     *  upstream_token (OPTIONAL): The person token or auth token the
        calling agent presented to the requester, used in call chaining
        Section 10.1.1.  The PS MUST verify it per Section 9.4.5.
     *  subagent_token (OPTIONAL): A sub-agent's agent token, present when
        a parent agent requests authorization on behalf of one of its sub-
        agents Section 10.2.  The signing agent (the parent) MUST be named
        by the subagent_token's parent_agent.
     *  justification (OPTIONAL): A Markdown string declaring why access
        is being requested.  The PS SHOULD present it to the user during
        consent, MUST present it as agent-asserted content Section 7.4,
        and MUST sanitize it before rendering.  The PS MAY log it.  It is
        also the text the user's clarification questions are asked about
        Section 7.5.  This document does not yet define a section
        structure for the value Section 3.
     *  login_hint (OPTIONAL): Hint about who to authorize, per
        [OpenID.Core] Section 3.1.2.1.  When the resource token carries a
        login_hint Section 6.7.1 the agent sends that value unchanged.
     *  tenant (OPTIONAL): Tenant identifier, per OpenID Connect
        Enterprise Extensions 1.0 [OpenID.Enterprise].
     *  domain_hint (OPTIONAL): Domain hint, per OpenID Connect Enterprise
        Extensions 1.0 [OpenID.Enterprise].
     *  prompt (OPTIONAL): Space-delimited, case-sensitive list of values
        specifying whether the PS prompts the user for reauthentication
        and consent, per [OpenID.Core] Section 3.1.2.1.  Defined values:
        none, login, consent, select_account.
     *  platform (OPTIONAL): Identifier for the runtime platform the agent
        runs on.  The value MUST be from the AAuth Platform Value Registry
        Section 15.10.  Describes where the agent runs, not what security
        measures apply there.  For display at the consent screen and the
        connected-agents dashboard.  Agent-attested.
     *  device (OPTIONAL): Short human-readable string identifying the
        device or browser, for display so users can distinguish entries in
        their connected-agents dashboard (e.g., Chrome on macOS, Pixel 8
        (App)).  Opaque to receivers.  MUST consist of UTF-8 printable
        characters only and MUST NOT exceed 64 characters.  Agents MUST
        NOT include personally identifying information beyond what the
        user has chosen.  Agent-attested.
     *  capabilities (OPTIONAL): An array of capability values
        Section 11.7 the agent can handle for this request, the body
        equivalent of the AAuth-Capabilities header, which is not used on

        PS endpoints.  Within a mission, if omitted, the PS uses the
        values captured at approval Section 8.2; if present, it refreshes
        them for this request.

     *Example request:*

     POST /token HTTP/1.1
     Host: ps.example
     Content-Type: application/json
     Prefer: wait=45
     Signature-Key: sig=jwt;jwt="eyJhbGc..."

     {
       "resource_token": "eyJhbGc...",
       "presented_token": "eyJhbGc...",
       "justification": "Find available meeting times"
     }
-/
inductive AgentState (f : Formats) where
  | idle
  | awaitResource (exchange : AgentExchange f)
  | awaitPerson (challenge : AgentChallenge f)
  | waitPerson (challenge : AgentChallenge f) (pending : Pending) (notBefore : Nat)
  | waitResource (pending : Pending) (auth : Jwt f) (notBefore : Nat)
  | awaitCompletion
  | authorized (token : Jwt f)
  | complete (result : Result)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.3:
  11.3.3.  Signing (Agent)

     The agent creates an HTTP Message Signature ([RFC9421]) on each
     request, including the Signature-Key, Signature-Input, and Signature
     headers.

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
def signAgentRequest (cfg : AgentConfig f) (now : Time) (token : Jwt f) (req : Request f) :
    Except Error (Request f) := do
  let some signature := cfg.sign now token req | throw .invalidSignature
  return { req with signature := some { signature with key := .jwt token } }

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
-/
def agentStart (p : Profile) (api : Interface f) (cfg : AgentConfig f) (now : Time)
    (state : AgentState f) (target : Target) (presented : Jwt f) (operation : AgentOperation f)
    (query : Option Name := none) (rawBody : Option f.Bytes := none) :
    Except Error (AgentState f × AgentOutbound f) := do
  match state with
  | .idle | .authorized _ | .complete _ => pure ()
  | _ => throw .invalidInput
  if target.authority ≠ p.resource then throw .wrongAudience
  let prior ← validatePresented api now p.resource cfg.key presented
  if prior.bound.identity.ps ≠ p.personServer then throw .unsupportedIssuer
  if let .auth c := prior then
    if let some grant := c.grant then
      if ¬ grantBound p grant then throw .capacity
  if let .authorizeOperations ops .. := operation then
    if ¬ setBound p ops then throw .capacity
  let body := match operation with
    | .authorize scope account => Body.authorize scope account
    | .authorizeOperations operations scope account => Body.authorizeOperations operations scope account
    | .invoke call => Body.invoke call
  let original : Request f := ⟨.post, target, query, rawBody, none, body⟩
  let req ← signAgentRequest cfg now presented original
  return (.awaitResource ⟨original, presented, operation⟩, .resource req)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 6.7.3:
  6.7.3.  Resource Challenge Verification

     When an agent receives requirement=auth-token:

     1.  Extract the resource-token parameter.
     2.  Decode and verify the resource token JWT.
     3.  Verify iss matches the resource the agent sent the request to.
     4.  Verify agent_jkt matches the JWK Thumbprint of the agent's
         signing key.
     5.  Verify ps matches the agent's own person server, sub the value in
         the token the agent presented, and presented_jti that token's
         jti.
     6.  Verify exp is in the future.
     7.  Send the resource token, with the token the agent presented as
         presented_token, to the agent's PS's auth token endpoint.
-/
/-- Protocol §6.7.3. Verify the challenge against the original authenticated request. -/
def verifyResourceChallenge (p : Profile) (api : Interface f) (cfg : AgentConfig f) (now : Time)
    (presented token : Jwt f) : Except Error (ResourceClaims f) := do
  let prior ← validatePresented api now p.resource cfg.key presented
  let .resource c := token.claims | throw .invalidResourceToken
  validateJwt api now .resource .resource token
  if c.common.iss ≠ p.resource ∨ c.aud ≠ p.personServer ∨
      c.agentJkt ≠ api.thumbprint cfg.key ∨ c.identity.ps ≠ p.personServer ∨
      c.identity ≠ prior.bound.identity ∨ c.presentedJti ≠ prior.common.jti then
    throw .invalidResourceToken
  return c

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 9.4.4:
  9.4.4.  Auth Token Response Verification

     When an agent receives an auth token:

     1.  SHOULD verify the auth token JWT signature using the issuer's
         JWKS (the AS in four-party, or the PS in three-party).  The agent
         trusts its PS, so signature verification is not required but is
         RECOMMENDED to detect errors early.
     2.  Verify iss matches the resource token's aud claim.
     3.  Verify aud matches the resource the agent intends to access.
     4.  Verify cnf.jwk matches the agent's own signing key.
     5.  Verify sub matches the value in the token it presented to that
         resource.
-/
/-- Protocol §9.4.4 and the R3 reference binding for a returned grant. -/
def verifyAuthResponse (p : Profile) (api : Interface f) (cfg : AgentConfig f) (now : Time)
    (attempt : AgentChallenge f) (token : Jwt f) : Except Error Unit := do
  let .auth auth := token.claims | throw .invalidJwt
  validateJwt api now .auth .person token
  validateBinding api p.resource cfg.key auth.bound
  let c := attempt.challenge
  if auth.common.iss ≠ c.aud ∨ auth.bound.identity ≠ c.identity ∨
      auth.account ≠ c.account then throw .invalidJwt
  if (auth.grant.map Grant.reference) ≠ c.r3 then throw .invalidDocument
  if let some grant := auth.grant then
    if ¬ grantBound p grant then throw .invalidInput
  if let .invoke call := attempt.exchange.operation then
    let some grant := auth.grant | throw .missingGrant
    match attempt.exchange.presented.claims with
    | .person _ =>
      if ¬ approvedOperation grant call.operation ∧ ¬ perCallOperation grant call.operation then
        throw .missingGrant
    | _ => if ¬ approvedOperation grant call.operation then throw .missingGrant
    if auth.common.exp.toNat > attempt.exchange.presented.claims.common.exp.toNat then
      throw .invalidJwt
  return ()


end AAuth

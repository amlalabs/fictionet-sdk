module

public import AAuth.Machines.Part7

@[expose] public section

namespace AAuth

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
def pollApproval (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (pending : Name) : Except Error (PersonServer f p × PersonReply f) :=
  pollApprovalScanning p api ps s req pending

/- States no RFC rule: the same machine step with its work counted, or a helper of a step; the draft text is quoted on the step it serves. -/
def issueContextScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (issue : Issue f) :
    m (AgentClaims × ResourceClaims f × Presented f) := do
  if req.method ≠ .post ∨ req.target ≠ p.authEndpoint ∨ req.rawBody.isNone then
    throw .invalidInput
  let agent ← validatePersonServerAgentScanning p api ps s.now req .mandatory
  let (c, presented) ← fromExcept (presentedForIssue p api s.now agent issue)
  Scan.visits fun _ => ps.revoked.rows.length
  if isRevoked ps.revoked s.now c.common.ref then throw .revokedResourceToken
  if c.loginHint ≠ issue.loginHint then throw .invalidResourceToken
  if let some scope := c.scope then
    if api.authorizeScope issue scope = .deny then throw .denied
  return (agent, c, presented)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.12.2:
  11.12.2.  Who Revokes What

      +==========+===============+=====================================+
      | Token    | Revoked by    | At                                  |
      +==========+===============+=====================================+
      | Agent    | the agent     | the PS only.  A resource that       |
      | token    | provider that | accepts an agent token directly has |
      |          | issued it     | no revocation path; that access is  |
      |          |               | bounded by the agent token's        |
      |          |               | lifetime, which is why it SHOULD    |
      |          |               | NOT exceed 24 hours Section 5.3.    |
      +----------+---------------+-------------------------------------+
      | Person   | the PS that   | the resource named in its aud, and  |
      | token    | issued it     | each AS the PS presented it to      |
      |          |               | Section 9.1.1                       |
      +----------+---------------+-------------------------------------+
      | Auth     | the PS        | the resource it was issued for.  A  |
      | token    | (three-party) | PS that federated to an AS revokes  |
      |          | or AS (four-  | the person token at the AS instead, |
      |          | party) that   | and the AS revokes what it issued.  |
      |          | issued it     |                                     |
      +----------+---------------+-------------------------------------+
      | Resource | the resource  | the party named in its aud, and in  |
      | token    | that issued   | four-party the ps as well           |
      |          | it            |                                     |
      +----------+---------------+-------------------------------------+

                                   Table 18

draft-hardt-oauth-aauth-protocol-11 11.12.4:
  11.12.4.  Revocation Cascade

     *  *PS revokes an auth token it issued* (three-party): The PS calls
        the resource's revocation endpoint.
     *  *AS revokes an auth token it issued*: The AS calls the resource's
        revocation endpoint.
     *  *PS terminates access it federated* (four-party): The PS revokes
        the person token it presented with the token request
        Section 9.1.1, and the AS cascades to the auth tokens it issued
        against that person token.
     *  *PS revokes a person token it issued*: The PS calls the revocation
        endpoint of the resource named in the token's aud, and of every AS
        it presented that person token to.  The resource MUST refuse
        subsequent requests presenting the person token and MUST NOT issue
        a resource token naming it.  The AS MUST NOT issue further auth
        tokens against it, and MUST revoke the auth tokens it already
        issued against it by calling the revocation endpoint of the
        resource each names in aud.  The PS MUST NOT present a revoked
        person token to an AS, and rejects a token request whose
        presented_token is one with revoked_presented_token
        Section 11.9.3.  Where the revoked person token, or an auth token
        issued against it, was later presented as an upstream_token
        Section 10.1.1, the PS SHOULD revoke the person tokens it issued
        from it in the same cascade, at their resources and at the ASes it
        presented them to.
     *  *Resource revokes a resource token it issued*: The resource calls
        the revocation endpoint of the party named in the token's aud, and
        in four-party that of the ps as well.  The recipient MUST NOT
        issue an auth token against that resource token, rejects a token
        request naming it with revoked_resource_token Section 11.9.3, and
        SHOULD terminate a pending request it started for it, which the
        agent reads as revoked Section 11.9.4.  The recipient records the
        (iss, jti) whether or not it has seen the token, and MAY discard
        the entry once the current time is past the exp the revocation
        named plus clock skew.
     *  *PS revokes a mission*: The PS marks the mission as revoked.  All
        subsequent token requests referencing that mission's s256 are
        denied.  The PS SHOULD revoke outstanding auth tokens issued under
        the mission.

     *  *Agent provider revokes an agent token it issued*: The agent
        provider calls the PS's revocation endpoint.  The PS MUST deny
        subsequent requests presenting that agent token, and SHOULD revoke
        the person tokens and auth tokens it issued for that agent, and
        terminate what it federated by the four-party path above.  The
        cascade is by agent identity: the PS revokes every person token
        and auth token it issued to that agent's sub, whichever agent
        token the agent presented when it asked.  The revocation does not
        alter the agent-person binding Section 13.14.  An agent token the
        same provider issues later is verified on its own terms.  The PS
        answers the agent provider with an empty 200 once its cascade is
        terminal.
     *  *Agent provider stops issuing agent tokens*: Existing agent tokens
        expire naturally.

     *Records.* The parties that cascade retain what they issued.  A PS
     records, for each agent token it accepts, that token's (iss, jti) and
     the sub it carried, until the agent token's exp plus clock skew.  A
     PS records each person token it issues Section 7.1, and for each auth
     token it issued or federated against that person token, the jti, the
     resource it was for, and the exp.  An AS records the same for each
     auth token it issues, along with the presented_jti it was issued
     against.  A person token issued with an upstream_token is recorded
     with the upstream token's (iss, jti), so a revocation of the earlier
     person token walks the chain from the PS's own records; an AS records
     nothing of the chain.  An entry MAY be discarded once the current
     time is past the token's exp plus clock skew.

draft-hardt-aauth-r3-00 7.3:
  7.3.  Resource Token Extensions

     R3 extends the resource token defined in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) (a JWT with typ: aa-resource+jwt)
     with two additional payload claims.  When a resource includes R3
     information, it MUST include both.

     The base claims are those of Resource Token Structure in AAuth
     Protocol ([I-D.hardt-oauth-aauth-protocol]) and are not restated
     here.  Note that aud is the PS URL in three-party access and the AS
     URL in four-party access, and that on a per-call challenge
     presented_jti names the auth token the request carried.

     R3 extension claims: - *r3_uri* (REQUIRED for R3): The URI where the
     AS and the PS fetch the R3 document, with a signed request
     Section 11.1. - *r3_s256* (REQUIRED for R3): The SHA-256 hash of the
     R3 document at r3_uri, base64url-encoded without padding.

     {
       "typ": "aa-resource+jwt",
       "alg": "Ed25519",
       "kid": "resource-key-1"
     }

     {
       "iss": "https://calendar.example.com",
       "dwk": "aauth-resource.json",
       "aud": "https://as.example.com",
       "jti": "rt-8f3a2b",
       "ps": "https://ps.example",
       "sub": "8f14e45fceea167a5a36dedd4bea2543",
       "presented_jti": "pt-3ab910",
       "agent_jkt": "NzbLsXh8uDCcd-6MNwXF4W_7noWXFZAfHkxZsRGC9Xs",
       "r3_uri": "https://calendar.example.com/r3/a1b2c3d4",
       "r3_s256": "aBcDeFgHiJkLmNoPqRsTuVwXyZ0123456789abcd",
       "iat": 1741824000,
       "exp": 1741824300
     }

     Resource tokens MAY include both scope (as defined in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol])) and R3 claims.  When both are
     present, the auth token's issuer MUST enforce both independently.
-/
def issueContext (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (issue : Issue f) :
    Except Error (AgentClaims × ResourceClaims f × Presented f) :=
  issueContextScanning p api ps s req issue

/- States no RFC rule: the same machine step with its work counted, or a helper of a step; the draft text is quoted on the step it serves. -/
def personIssueScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (issue : Issue f) : m (PersonServer f p × PersonReply f) := do
  let (agent, c, presented) ← issueContextScanning p api ps s req issue
  let originalExpiry := presented.common.exp
  let some reference := c.r3 | return (ps, ← fromExcept (issueAuth p api s agent c originalExpiry none))
  let some doc := api.loadDocument reference | throw .invalidDocument
  let grant ← makeGrantScanning p api reference doc
  match doc.description with
  | .class _ =>
    if api.consent issue doc = .deny then throw .denied
    return (ps, ← fromExcept (issueAuth p api s agent c originalExpiry (some grant)))
  | .proposal proposed =>
    if api.consent issue doc = .deny then throw .denied
    let .auth auth := presented | throw .invalidPresentedToken
    let some original := auth.grant | throw .invalidPresentedToken
    Scan.visits fun _ => 2 * (p.limits.operations + 1) + p.limits.operations
    if ¬ grantBound p original ∨ ¬ perCallOperation original proposed.operation ∨
        !acceptScope api auth.scope proposed.operation then throw .invalidPresentedToken
    Scan.visits fun _ => ps.approvals.rows.length
    if (ps.approvals.find (fun row => row.pending == s.pending)).isSome then throw .capacity
    let deadline := expiresAt s.now p.limits.pendingTTL
    Scan.visits fun _ => ps.approvals.rows.length
    let approvals ← fromExcept (ps.approvals.add
      { challenge := c, presentedExpiry := originalExpiry
        proposal := ⟨doc.reference, doc.bytes, proposed⟩
        owner := agent.key, ownerSubject := agent.sub, ownerToken := agent.common.ref
        pending := s.pending, deadline })
    return ({ps with approvals}, .pending ⟨p.personServer, s.pending, p.limits.retryAfter⟩)
  | .release .. => throw .invalidDocument

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.1:
  7.1.  Person Token Endpoint

     The first thing an agent needs from its PS is a person token for a
     resource Section 7.1.1.  Every PS MUST publish a
     person_token_endpoint in its metadata and MUST issue person tokens
     from it.

     The agent MUST make a signed POST with an HTTP Sig Section 11.3,
     presenting its agent token via the Signature-Key header under the jwt
     scheme.

     *Request parameters:*

     *  resource (REQUIRED): The HTTPS URL of the resource the person
        token is for, conforming to the server identifier requirements
        Section 11.1.1.  Becomes the aud of the issued token.  The PS MUST
        validate it against those requirements.
     *  mission_s256 (OPTIONAL): The mission the agent is operating under
        Section 8.  The PS MUST verify the mission exists, is active, and
        belongs to this agent, and MUST reject the request otherwise.
        When present, the PS includes it in the issued token.  Not sent
        with upstream_token, which carries the mission itself.
     *  subagent_token (OPTIONAL): A sub-agent's agent token, present when
        a parent agent obtains a person token on behalf of one of its sub-
        agents Section 10.2.  The signing agent MUST be named by the
        subagent_token's parent_agent.  The issued token's cnf is the sub-
        agent's key.
     *  upstream_token (OPTIONAL): The person token or auth token the
        calling agent presented to the requester, present when a resource
        acting as an agent needs a person token for a downstream resource
        Section 10.1.1.  The PS MUST verify it per Section 9.4.5.

     The request also takes the OPTIONAL parameters of the auth token
     request Section 7.2, with the same definitions: capabilities,
     login_hint, tenant, domain_hint, prompt, justification, platform, and
     device.  This is where a PS first decides which person the agent acts
     for and whether it has to reach them, so these matter here first.
     capabilities tells the PS whether the agent can drive an interaction;
     without it, a PS that must reach the person answers user_unreachable
     Section 11.9.3.  Within a mission the PS uses the capabilities
     captured at approval Section 8.2 when capabilities is omitted.

     POST /person HTTP/1.1
     Host: ps.example
     Content-Type: application/json
     Signature-Key: sig=jwt;jwt="eyJhbGc..."

     {
       "resource": "https://resource.example",
       "mission_s256": "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk",
       "capabilities": ["interaction"]
     }

     *Response* (200):

     {
       "person_token": "eyJhbGc...",
       "expires_in": 3600
     }

     The PS MAY require user interaction before issuing and return a 202
     Accepted deferred response with requirement=interaction
     Section 11.6.3.  Because a resource MAY serve requests on identity
     alone, the question put to the person is whether this agent may act
     at the resource as them, not merely whether it may name them.  A PS
     SHOULD fetch the resource's metadata Section 11.2.4 before issuing
     for a resource the person has not used, and present its name,
     description, and access_mode.

     Errors use the token endpoint error codes Section 11.9.3;
     invalid_request covers a missing or malformed resource or
     mission_s256.

     *Which person.* Without upstream_token the PS issues for the person
     bound to the requesting agent Section 13.14.  With it, the PS issues
     for the person the upstream token was issued for.  The upstream token
     MUST name this PS (as iss in a person token, as ps in an auth token),
     and its sub is the directed identifier this PS minted for that person
     at the upstream token's aud Section 14.1.  The PS resolves the person
     from its own record for that resource and sub; a PS that holds no

     such record MUST reject the request.  When the upstream token carries
     mission_s256, the PS evaluates the request against that mission
     Section 10.1.1 and copies mission_s256 into the person token it
     issues, so the mission's expires_at and termination reach the chain.
     The intermediary does not send mission_s256 of its own.

     *Retention.* A PS MUST record, for each person token it issues, the
     jti, the aud, and the exp, and, once it has presented the token to an
     access server Section 9.1.1, which one, and MUST keep the record
     until the token's exp plus clock skew.  The record serves revocation
     Section 11.12, not verification.  A PS SHOULD rate-limit the number
     of distinct resource values it accepts from one agent, since each
     obliges it to derive and retain a directed sub.

     *Caching.* An agent SHOULD cache a person token for a resource until
     it expires rather than requesting one per call.  A person token is
     scoped to one resource and, when it carries mission_s256, to one
     mission, so an agent holds one per combination.  Rotating the signing
     key invalidates all of them, since each binds the key through cnf;
     the agent SHOULD re-request lazily, on next use of each resource.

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
def personIssue (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (issue : Issue f) : Except Error (PersonServer f p × PersonReply f) :=
  personIssueScanning p api ps s req issue

/- States no RFC rule: the same machine step with its work counted, or a helper of a step; the draft text is quoted on the step it serves. -/
def personActionScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) : m (PersonServer f p × PersonReply f) := do
  if req.target.authority ≠ p.personServer then throw .invalidInput
  match req.body with
  | .revoke notice =>
    let updated ← receivePersonServerRevocationScanning p api ps s.now req notice
    return (updated, .revoked)
  | .issue issue => personIssueScanning p api ps s req issue
  | .personPoll pending => pollApprovalScanning p api ps s req pending
  | _ => throw .invalidInput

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

draft-hardt-oauth-aauth-protocol-11 11.10:
  11.10.  Scopes

     Scopes define what an agent is authorized to do at a resource.  AAuth
     uses two categories of scope values:

     *  *Resource scopes*: Resource-specific authorization grants (e.g.,
        data.read, data.write, data.delete).  Each resource defines its
        own scope values and publishes human-readable descriptions in its
        metadata (scope_descriptions).  Resources that already define
        OAuth scopes SHOULD use the same scope values in AAuth.
     *  *Identity scopes*: Requests for user identity claims following
        [OpenID.Core] (e.g., openid, profile, email, address, phone).
        When identity scopes are present, the auth token includes the
        corresponding identity claims.  Enterprise extensions include the
        tenant claim from [OpenID.Enterprise] and the groups and roles
        claims from [RFC9068] (originally defined by SCIM [RFC7643]).

     A resource token MUST only include resource scopes that the resource
     has defined in its scope_descriptions metadata, and identity scopes
     that the PS has declared in its scopes_supported metadata.

     Scopes appear in three places:

     1.  *Authorization endpoint request* (scope): The scope the agent is
         requesting from the resource.
     2.  *Resource token* (scope): The scope the resource is willing to
         grant.
     3.  *Auth token* (scope): The scope actually granted.  MUST NOT be
         broader than the resource token's scope.

     The PS evaluates requested scopes against mission context (if
     present) and user consent.  The AS evaluates scopes against resource
     policy.  Either party may narrow the granted scope.

draft-hardt-oauth-aauth-protocol-11 11.11:
  11.11.  Account Binding

     A resource may hold more than one account for the same person: an
     AAuth-to-OAuth proxy where a user has connected several accounts, a
     SaaS product where someone belongs to several workspaces.  Scope says
     what the agent may do; account says which account it may do it to.

     The OPTIONAL account parameter of the authorization endpoint request
     Section 6.6 binds an authorization to one account.  Its value is a
     string from the resource's own account namespace, such as an email
     address, a workspace identifier, or a tenant id.  This specification
     gives it no structure and no meaning; only the resource interprets
     it.

     When the request carried account, the resource echoes it as the
     account claim of the resource token, the PS or AS copies it into the
     auth token, and the resource enforces per-account access from the
     token it receives.  Different accounts yield different auth tokens.
     account is not login_hint Appendix C.2.6.

draft-hardt-aauth-r3-00 10.4:
  10.4.  Approving Release Rather Than Execution

     For an operation with no side effects, nothing irreversible has
     happened when the resource runs it.  What needs authorization is not
     the execution but the release of the result to the agent.  A resource
     holding the invocation under the 202 deferred delivery is already
     choosing when the call runs; holding it after execution rather than
     before is invisible on the wire, and the agent's flow is unchanged.
     The access_mode remains per-call.  This is a different thing for the
     resource to put in the proposal, not a different mode.

     Two things follow from executing first.

     The proposal can describe the actual result rather than infer
     consequence from the parameters.  The resource already knows what the
     agent cannot — whether the table holds ten records or ten million —
     and executing generalizes that from what the target is to what this
     call returns.  How many rows came back, which categories of field are
     present, and whether the result contains material the resource
     considers sensitive are not derivable from the query text.  The
     person is told what will actually be disclosed.

     There is no drift.  The result is fixed at the moment of execution,
     so the approval covers bytes that already exist.  Under 401 the
     comparison in step 3 of the flow Section 10.2 has nothing to compare,
     and the parameter-substitution concern that step exists to address
     does not arise.

     When the resource has executed the operation before seeking approval,
     display MUST state that the operation has run and that what is being
     approved is release of its result.  Approving execution and approving
     disclosure of a computed result are different decisions, and a person
     who approves believing they are gating execution has been misled
     about what their approval controls.

     A resource MUST NOT execute before approval where the execution is
     itself the audited, metered, or billed event.  Where running the
     operation is what an access-logging regime records, what a rate limit
     or meter counts, or what triggers a call to another party, the
     execution has consequences of its own and the approval MUST precede
     it.  The test is whether anything outside the result changes when the
     call runs.

     The resource decides what of the result it puts in the proposal and
     what it releases.  It may have its own reason to withhold or redact —
     the result contains personal data, or material the resource has
     determined this person or this agent should not receive — and the
     per-call proposal is where it says so, through what it puts in result

     and display and what it then releases.  The PS and the AS see only
     what the resource chose to put in the proposal.  This is the privacy
     control already stated for parameter digests Section 10.3, applied on
     the output side, and it is why the release decision belongs to the
     resource rather than being derivable by the issuer from the
     parameters.

     {
       "vocabulary": "urn:aauth:vocabulary:openapi",
       "operations": [ { "operationId": "runQuery" } ],
       "parameters": { "query": "SELECT * FROM employees WHERE department = 'Engineering'" },
       "result": {
         "records": 214,
         "contains": ["national_id", "compensation", "home_address"]
       },
       "display": {
         "summary": "Release the result of a query over employee records",
         "data_accessed": "214 employee records, including national identifiers, compensation, and home addresses",
         "detail": "## Action\nThis query has already run. What you are approving is release of its result to the agent.\n\n## Details\n214 rows. The query selected every column, so the result carries national identifiers, compensation, and home addresses, none of which the query text names."
       }
     }

     What result says also outlives the release decision.  A person
     approving release learns what the agent is about to hold, and so does
     the PS: an agent granted a result carrying national identifiers is an
     agent that now holds them, and the PS evaluates its next token
     request in that knowledge.  A PS MAY approve release into a mission
     and refuse the agent's subsequent request to send the same data to
     another resource.  The PS is the only party positioned to make that
     judgment — it sees every request the agent makes across resources,
     where each resource sees only its own — and result is what gives it
     something to judge.  This document defines no vocabulary for the
     members a resource states and requires no PS to act on them.  The
     decision is governance, made against the mission
     ([I-D.hardt-oauth-aauth-protocol]), not enforcement at the resource.

     A call whose execution is metered or billed is not a candidate for
     release gating: the rule above requires approval to precede it.
     Where a resource meters something other than execution and the person
     declines release, whether that call draws down a budget is the
     resource's metering policy, as it is for a failed call (AAuth Budgets
     [I-D.hardt-aauth-budgets], Failed Calls); whatever it meters, its
     record and counters MUST reflect.
-/
def personAction (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) : Except Error (PersonServer f p × PersonReply f) :=
  personActionScanning p api ps s req


end AAuth

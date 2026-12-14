module

public import AAuth.Agent.Part1

@[expose] public section

namespace AAuth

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

draft-hardt-oauth-aauth-protocol-11 11.8:
  11.8.  Deferred Responses

     Any AAuth endpoint MAY return a 202 Accepted response ([RFC9110])
     when it cannot immediately resolve a request.  Agents MUST handle 202
     responses regardless of the nature of the original request.

draft-hardt-oauth-aauth-protocol-11 11.8.2:
  11.8.2.  Pending Response

     When the server cannot resolve the request within the wait period:

     HTTP/1.1 202 Accepted
     Location: /pending/f7a3b9c
     Retry-After: 0
     Cache-Control: no-store
     Content-Type: application/json

     {
       "status": "pending"
     }

     Headers:

     *  Location (REQUIRED): The pending URL.  MUST be on the same origin
        as the responding server.
     *  Retry-After (REQUIRED): Seconds the agent SHOULD wait before
        polling. 0 means retry immediately.
     *  Cache-Control: no-store (REQUIRED).
     *  AAuth-Requirement (OPTIONAL): Present when user interaction or
        approval is required Section 11.6.

     Body fields:

     *  status (REQUIRED): "pending" while the request is waiting.
        "interacting" when the user has arrived at the interaction
        endpoint.  Agents MUST treat unrecognized status values as
        "pending" and continue polling.

     Additional body fields may be present depending on the AAuth-
     Requirement value, for example clarification and timeout with
     requirement=clarification, or required_claims with
     requirement=claims.

draft-hardt-oauth-aauth-protocol-11 13.2:
  13.2.  Pending URL Security

     *  Pending URLs MUST be unguessable and SHOULD have limited lifetime
     *  Pending URLs are on the same origin as the server that issued them
        Section 11.8
     *  Servers MUST verify the agent's identity on every poll
     *  Once a terminal response is returned, the pending URL MUST return
        410 Gone, except where a flow requires a repeated presentation of
        the same token to be answered from a retained result — deferred
        auth-token delivery Section 6.5.1 and per-call grants
        ([I-D.hardt-aauth-r3]) — in which case the URL answers from the
        record until its retention ends, and returns 410 Gone after

draft-hardt-aauth-r3-00 10.2:
  10.2.  Flow

     1.  *Per-call challenge.* The agent invokes an r3_per_call operation.
         The resource builds the proposal, persists it keyed by its
         r3_s256, and returns AAuth-Requirement with a resource token
         whose r3_uri/r3_s256 reference the proposal — either as a 401 the
         agent retries, or as a 202 Accepted deferred delivery that holds
         the invocation ([I-D.hardt-oauth-aauth-protocol], Deferred
         Delivery).  A resource that can hold the invocation SHOULD use
         202: the parameters never leave its hands, so the verification in
         step 3 disappears and the agent never reconstructs the call.  The
         token carries only the reference, not the parameters.
     2.  *Approval.* The agent sends the resource token to its PS as for
         any challenge, with the auth token it presented on the call as
         presented_token ([I-D.hardt-oauth-aauth-protocol], Auth Token
         Request).  The issuer fetches the proposal and evaluates
         parameters per policy; the PS renders display for user consent.
         On approval, the per-call auth token the issuer returns echoes
         the proposal's r3_uri/r3_s256 and lists the now-approved
         operation in r3_granted.  It expires no later than the auth token
         presented on the call ([I-D.hardt-oauth-aauth-protocol], Auth
         Token Structure).
     3.  *Enforced completion.* Under 202, the resource executes the held
         call when a valid per-call auth token arrives at the pending URL;
         there are no parameters to verify, because the agent never re-
         sends the call.  Under 401, the agent retries the actual call
         with the per-call auth token, and the resource recovers the
         proposal from its store via r3_s256 and MUST verify that the
         agent's actual parameters match the approved proposal: inline
         parameter values MUST be compared structurally (JSON value
         equality — member order and insignificant whitespace do not
         affect the result), and for any parameter represented as a digest
         the resource MUST verify that BASE64URL(SHA-256(presented-value))
         equals the stored s256, so the agent MUST present those values

         byte-identically.  If anything differs, the resource MUST reject
         the call.  An approval to email one recipient cannot be replayed
         against another.
     4.  *Single use.* The grant is consumed by the call it approved, on
         either delivery.  A resource MUST NOT execute more than one
         invocation under one per-call auth token: under 202, completion
         consumes the pending record; under 401, the resource MUST mark
         the stored proposal consumed when it executes the call.  A
         repeated presentation of the same per-call auth token is answered
         from the retained result, keyed by the auth token's jti, per the
         Deferred Delivery rules of AAuth Protocol
         ([I-D.hardt-oauth-aauth-protocol]).  Under 202, the pending URL
         answers from that record, not with 410 Gone, until the retention
         ends ([I-D.hardt-oauth-aauth-protocol], Pending URL Security).

     A per-call approval can take longer than the auth token the agent
     presented on the call has left to live, and the per-call auth token
     cannot outlive it (step 2).  If that auth token expires before the
     person approves, the PS answers expired_presented_token
     ([I-D.hardt-oauth-aauth-protocol], Token Endpoint Error Codes).  The
     agent then refreshes top down ([I-D.hardt-oauth-aauth-protocol],
     Expiry and the Refresh Margin) and resubmits the call, which the
     resource challenges again against the agent's new auth token.  The PS
     SHOULD apply the approval it already recorded rather than ask the
     person again ([I-D.hardt-oauth-aauth-protocol], Resource Token
     Structure).  Under 202 delivery, the held invocation is re-requested:
     the agent sends the call again rather than polling the original
     pending URL.
-/
def agentResourceReply (p : Profile) (api : Interface f) (cfg : AgentConfig f) (now : Time)
    (state : AgentState f) (reply : ResourceReply f) :
    Except Error (AgentState f × Option (AgentOutbound f)) := do
  match state, reply with
  | .awaitResource exchange, .challenge token held =>
    let challenge ← verifyResourceChallenge p api cfg now exchange.presented token
    match exchange.operation, held with
    | .invoke _, some pending =>
      if pending.origin ≠ exchange.original.target.authority then throw .wrongAudience
    | _, none => pure ()
    | _, _ => throw .invalidInput
    let issue : Issue f :=
      { challenge := token, presented := exchange.presented, loginHint := challenge.loginHint }
    let request : Request f := ⟨.post, p.authEndpoint, none, some (cfg.encodeIssue issue), none, .issue issue⟩
    let req ← signAgentRequest cfg now cfg.credential request
    let held := held.map fun pending => (pending, now.toNat + pending.retryAfter)
    return (.awaitPerson ⟨exchange, challenge, held, none⟩, some (.person req))
  | .awaitResource _, .result result | .awaitCompletion, .result result =>
    return (.complete result, none)
  | .awaitResource _, .failed error | .awaitCompletion, .failed error => throw error
  | _, _ => throw .invalidInput

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.8:
  11.8.  Deferred Responses

     Any AAuth endpoint MAY return a 202 Accepted response ([RFC9110])
     when it cannot immediately resolve a request.  Agents MUST handle 202
     responses regardless of the nature of the original request.

draft-hardt-oauth-aauth-protocol-11 11.8.2:
  11.8.2.  Pending Response

     When the server cannot resolve the request within the wait period:

     HTTP/1.1 202 Accepted
     Location: /pending/f7a3b9c
     Retry-After: 0
     Cache-Control: no-store
     Content-Type: application/json

     {
       "status": "pending"
     }

     Headers:

     *  Location (REQUIRED): The pending URL.  MUST be on the same origin
        as the responding server.
     *  Retry-After (REQUIRED): Seconds the agent SHOULD wait before
        polling. 0 means retry immediately.
     *  Cache-Control: no-store (REQUIRED).
     *  AAuth-Requirement (OPTIONAL): Present when user interaction or
        approval is required Section 11.6.

     Body fields:

     *  status (REQUIRED): "pending" while the request is waiting.
        "interacting" when the user has arrived at the interaction
        endpoint.  Agents MUST treat unrecognized status values as
        "pending" and continue polling.

     Additional body fields may be present depending on the AAuth-
     Requirement value, for example clarification and timeout with
     requirement=clarification, or required_claims with
     requirement=claims.

draft-hardt-oauth-aauth-protocol-11 13.2:
  13.2.  Pending URL Security

     *  Pending URLs MUST be unguessable and SHOULD have limited lifetime
     *  Pending URLs are on the same origin as the server that issued them
        Section 11.8
     *  Servers MUST verify the agent's identity on every poll
     *  Once a terminal response is returned, the pending URL MUST return
        410 Gone, except where a flow requires a repeated presentation of
        the same token to be answered from a retained result — deferred
        auth-token delivery Section 6.5.1 and per-call grants
        ([I-D.hardt-aauth-r3]) — in which case the URL answers from the
        record until its retention ends, and returns 410 Gone after
-/
def agentPersonReply (p : Profile) (api : Interface f) (cfg : AgentConfig f) (now : Time)
    (state : AgentState f) (reply : PersonReply f) :
    Except Error (AgentState f × Option (AgentOutbound f)) := do
  let .awaitPerson attempt := state | throw .invalidInput
  match reply with
  | .issued token _ _ =>
    verifyAuthResponse p api cfg now attempt token
    if let some (pending, notBefore) := attempt.held then
      return (.waitResource pending token notBefore, none)
    match attempt.exchange.operation with
    | .authorize .. | .authorizeOperations .. => return (.authorized token, none)
    | .invoke .. =>
      let req ← signAgentRequest cfg now token attempt.exchange.original
      match attempt.exchange.presented.claims with
      | .person _ =>
        return (.awaitResource {attempt.exchange with presented := token}, some (.resource req))
      | _ => return (.awaitCompletion, some (.resource req))
  | .pending pending =>
    if pending.origin ≠ p.authEndpoint.authority then throw .wrongAudience
    if let some prior := attempt.personLocation then
      if pending.location ≠ prior then throw .invalidInput
    let attempt := { attempt with personLocation := some pending.location }
    return (.waitPerson attempt pending (now.toNat + pending.retryAfter), none)
  | .failed error => throw error
  | .revoked => throw .invalidInput

/- RFC text (verbatim):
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

draft-hardt-oauth-aauth-protocol-11 11.8.3:
  11.8.3.  Polling with GET

     After receiving a 202, the agent switches to GET for all subsequent
     requests to the Location URL and does not resend the original request
     body. *Exception*: during clarification chat, the agent uses POST to
     deliver a clarification response Section 7.5.2.

     The agent MUST respect Retry-After values.  If a Retry-After header
     is not present, the default polling interval is 5 seconds.  If the
     server responds with 429 Too Many Requests, the agent MUST increase
     its polling interval by 5 seconds (linear backoff, following
     [RFC8628], Section 3.5).  The Prefer: wait=N header ([RFC7240]) MAY
     be included on polling requests.

draft-hardt-oauth-aauth-protocol-11 11.8.4:
  11.8.4.  Deferred Response State Machine

     The following state machine applies to any AAuth endpoint that
     returns 202 Accepted.  A non-202 response terminates polling.

  Initial request (with Prefer: wait=N)
      |
      +-- 200 --> done — process response body
      +-- 202 --> note Location URL, check requirement/code
      +-- 400 --> invalid request — check error field, fix and retry
      +-- 401 --> invalid signature — check credentials;
      |           obtain auth token if resource challenge
      +-- 402 --> payment required (settle payment, poll Location)
      +-- 500 --> server error — start over
      +-- 502 --> as_unreachable — fresh resource token, retry after backoff
      +-- 503 --> back off per Retry-After, retry
                 |
                 GET Location (with Prefer: wait=N)
                 |
                 +-- 200 --> done — process response body
                 +-- 202 --> continue polling (check status/clarification)
                 |           status=interacting → stop prompting user
                 +-- 403 --> denied or abandoned — surface to user
                 +-- 408 --> expired — MAY initiate a fresh request
                 +-- 410 --> gone — MUST NOT retry
                 +-- 429 --> slow down — increase interval by 5s
                 +-- 500 --> server error — start over
                 +-- 502 --> as_unreachable — fresh resource token, retry after backoff
                 +-- 503 --> temporarily unavailable
                             back off per Retry-After
-/
def agentPoll (cfg : AgentConfig f) (now : Time) (state : AgentState f) :
    Except Error (AgentState f × Option (AgentOutbound f)) := do
  match state with
  | .waitPerson attempt pending notBefore =>
    if now.toNat < notBefore then return (state, none)
    let request : Request f := ⟨.get, ⟨pending.origin, pending.location⟩, none, none, none,
      .personPoll pending.location⟩
    let req ← signAgentRequest cfg now cfg.credential request
    return (.awaitPerson attempt, some (.person req))
  | .waitResource pending token notBefore =>
    if now.toNat < notBefore then return (state, none)
    if token.claims.common.exp.toNat ≤ now.toNat then throw .expiredJwt
    let request : Request f := ⟨.get, ⟨pending.origin, pending.location⟩, none, none, none,
      .resourcePoll pending.location⟩
    let req ← signAgentRequest cfg now token request
    return (.awaitCompletion, some (.resource req))
  | _ => throw .invalidInput

end AAuth

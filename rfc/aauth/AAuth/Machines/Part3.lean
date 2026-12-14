module

public import AAuth.Machines.Part2

@[expose] public section

namespace AAuth

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 6.6:
  6.6.  Authorization Endpoint

     A resource MAY publish an authorization_endpoint in its metadata
     Section 11.2.4.  It lets an agent request access for a scope before
     calling the resource, instead of waiting for a challenge.  The agent
     MUST present a person token Section 7.1.1 via the Signature-Key
     header, and the resource MUST verify it Section 7.1.4.  A request
     without one is answered per Section 6.4.

     *Request parameters:*

     *  scope (REQUIRED): A space-separated string of scope values the
        agent is requesting Section 11.10.
     *  account (OPTIONAL): A string identifying which account at the
        resource the authorization is for, drawn from the resource's own
        account namespace Section 11.11.

     POST /authorize HTTP/1.1
     Host: resource.example
     Content-Type: application/json
     Signature-Key: sig=jwt;jwt="eyJhbGc..."

     {
       "scope": "data.read data.write"
     }

     The resource answers in one of two ways: it handles authorization
     itself, or it issues a resource token.

draft-hardt-oauth-aauth-protocol-11 6.6.2:
  6.6.2.  Response with Resource Token

     The resource returns a resource token Section 6.7.1, with aud set to
     its AS or to the PS that issued the person token, and mission_s256
     copied from the person token when it carried one:

     {
       "resource_token": "eyJhbGc..."
     }

     The agent sends the resource token to its PS's auth token endpoint
     Section 7.2.

draft-hardt-oauth-aauth-protocol-11 6.6.3:
  6.6.3.  Authorization Endpoint Error Responses

      +=================+========+======================================+
      | Error           | Status | Meaning                              |
      +=================+========+======================================+
      | invalid_request | 400    | Missing or invalid parameters        |
      +-----------------+--------+--------------------------------------+
      | invalid_scope   | 400    | Requested scope not recognized by    |
      |                 |        | the resource                         |
      +-----------------+--------+--------------------------------------+
      | invalid_account | 400    | The account named is not held by the |
      |                 |        | person the person token identifies   |
      +-----------------+--------+--------------------------------------+
      | server_error    | 500    | Internal error                       |
      +-----------------+--------+--------------------------------------+

                                    Table 3

     Errors use the error response format Section 11.9.2.  A person token
     that fails verification is answered with 401 and Signature-Error
     Section 11.3.4, not with a code from this table.

draft-hardt-oauth-aauth-protocol-11 6.7:
  6.7.  Resource Token

     A resource token is what a resource hands the agent to carry to the
     agent's PS.  It binds the resource's identity, the person's identity,
     the agent's signing key, and the requested scope, so that the PS or
     AS issuing the auth token knows exactly what was asked, by whom, for
     whom.

     A resource MUST verify a person token Section 7.1.4 or an auth token
     Section 9.4.3 on the request before it issues a resource token: the
     token's ps, sub, and presented_jti are copied from the token the
     request carried.  On the authorization endpoint that is the person
     token; on any other endpoint it is whichever the request carried.  A
     resource that has verified neither MUST challenge with
     requirement=person-token Section 6.4 instead.

     The resource sets aud to the party that will redeem the token:

     *  aud = the AS URL when the resource has its own access server
        (four-party)
     *  aud = the iss of the person token the resource verified when it
        has none (three-party)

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
def makeChallenge (p : Profile) (api : Interface f) (s : Stamp) (presented : Presented f)
    (r3 : Option R3Ref) (scope : Option f.Scope) (account : Option Name) : Jwt f :=
  let b := presented.bound
  let claims : ResourceClaims f :=
    { common := stamped s .resource .resource p.resource (expiresAt s.now 300)
      aud := b.identity.ps
      identity := b.identity
      presentedJti := presented.common.jti
      agentJkt := api.thumbprint b.key
      scope
      account
      loginHint := none
      r3 }
  ⟨.resource claims, api.signedResource claims⟩

/- States no RFC rule: the same machine step with its work counted, or a helper of a step; the draft text is quoted on the step it serves. -/
def validateResourceCredentialScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (r : Resource f p)
    (now : Time) (req : Request f) (token : Jwt f) : m (Presented f) := do
  let key ← match token.claims with
    | .person c => pure c.bound.key
    | .auth c => pure c.bound.key
    | _ => throw .personTokenRequired
  let presented ← fromExcept (validatePresented api now p.resource key token)
  if presented.bound.identity.ps ≠ p.personServer then throw .unsupportedIssuer
  Scan.visits fun _ => r.revoked.rows.length
  fromExcept (checkRevoked r now presented.common.ref)
  Scan.visits fun _ => httpRequestVisitBound p.limits.components
  fromExcept (validateHttp p api now req key p.additional .optional)
  return presented

/- RFC text (verbatim):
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

draft-hardt-oauth-aauth-protocol-11 6.4:
  6.4.  Person Token Required

     A resource that needs to know which person the agent acts for, and
     has not verified a person token on the request, answers with 401 and
     requirement=person-token:

     HTTP/1.1 401 Unauthorized
     AAuth-Requirement: requirement=person-token

     The header carries no parameters.  The agent obtains a person token
     for this resource from its PS Section 7.1 and retries, presenting it
     via the Signature-Key header in place of its agent token
     Section 7.1.3.  A resource MUST answer a request to its authorization
     endpoint that carries no person token this way Section 6.6, and MAY
     use it on any other endpoint where it requires the person's identity
     before serving a request.

     An agent with no person server cannot satisfy this requirement and
     surfaces it as an error Section 11.6.2.

draft-hardt-oauth-aauth-protocol-11 6.7:
  6.7.  Resource Token

     A resource token is what a resource hands the agent to carry to the
     agent's PS.  It binds the resource's identity, the person's identity,
     the agent's signing key, and the requested scope, so that the PS or
     AS issuing the auth token knows exactly what was asked, by whom, for
     whom.

     A resource MUST verify a person token Section 7.1.4 or an auth token
     Section 9.4.3 on the request before it issues a resource token: the
     token's ps, sub, and presented_jti are copied from the token the
     request carried.  On the authorization endpoint that is the person
     token; on any other endpoint it is whichever the request carried.  A
     resource that has verified neither MUST challenge with
     requirement=person-token Section 6.4 instead.

     The resource sets aud to the party that will redeem the token:

     *  aud = the AS URL when the resource has its own access server
        (four-party)
     *  aud = the iss of the person token the resource verified when it
        has none (three-party)

draft-hardt-oauth-aauth-protocol-11 11.12.5:
  11.12.5.  Presenting a Revoked Token

     A recipient MUST say that a revoked token was revoked, not that it is
     malformed or expired.  Where it says so depends on how the token was
     carried:

     *  *Agent, person, or auth token in the Signature-Key header*: 401
        with Signature-Error: error=revoked_jwt
        ([I-D.hardt-httpbis-signature-key]).  A resource refusing a
        revoked auth token SHOULD also include AAuth-Requirement:
        requirement=person-token Section 6.4.  It MUST NOT answer with
        requirement=auth-token and a resource token, since the PS or AS
        would reject a resource token naming a revoked token with
        revoked_presented_token.  For a revoked agent token no requirement
        repairs it; the agent obtains a fresh one from its provider.

     *  *A token carried as a request parameter*: the signature verified,
        so this is not a 401.  The recipient returns
        revoked_<parameter>_token in the response body Section 11.9.3.  A
        pending request already started against a withdrawn resource
        token, or whose upstream token or agent's agent token is revoked
        while it waits, terminates with revoked Section 11.9.4, with
        detail saying which.

     Verifying a token does not ask the issuer about that token, so a
     resource learns of a revocation only when one reaches its revocation
     endpoint.  A party that no revocation reaches is bounded by token
     lifetime alone: at most one hour for an auth token or a person token,
     five minutes for a resource token, and 24 hours for an agent token
     presented directly to a resource.  Deployments requiring immediate
     termination should issue shorter-lived tokens rather than rely on
     revocation reaching every holder.

draft-hardt-oauth-aauth-protocol-11 11.9.4:
  11.9.4.  Polling Error Codes

        +==============+========+=====================================+
        | Error        | Status | Meaning                             |
        +==============+========+=====================================+
        | denied       | 403    | User or approver explicitly denied  |
        |              |        | the request                         |
        +--------------+--------+-------------------------------------+
        | abandoned    | 403    | Interaction code was used but user  |
        |              |        | did not complete                    |
        +--------------+--------+-------------------------------------+
        | expired      | 408    | Timed out                           |
        +--------------+--------+-------------------------------------+
        | revoked      | 403    | A token the pending request depends |
        |              |        | on was revoked Section 11.12: the   |
        |              |        | resource token it was started for,  |
        |              |        | the upstream token of a chained     |
        |              |        | request Section 10.1.1, or the      |
        |              |        | agent token of the agent that       |
        |              |        | started it. detail SHOULD say which |
        +--------------+--------+-------------------------------------+
        | invalid_code | 410    | Interaction code not recognized or  |
        |              |        | already consumed                    |
        +--------------+--------+-------------------------------------+
        | slow_down    | 429    | Polling too frequently; increase    |
        |              |        | interval by 5 seconds               |
        +--------------+--------+-------------------------------------+
        | server_error | 500    | Internal error                      |
        +--------------+--------+-------------------------------------+

                                    Table 17

     Example:

     HTTP/1.1 403 Forbidden
     Content-Type: application/problem+json

     {
       "error": "denied",
       "detail": "The user declined the request."
     }
-/
def validateResourceCredential (p : Profile) (api : Interface f) (r : Resource f p)
    (now : Time) (req : Request f) (token : Jwt f) : Except Error (Presented f) :=
  validateResourceCredentialScanning p api r now req token

/- States no RFC rule: the same machine step with its work counted, or a helper of a step; the draft text is quoted on the step it serves. -/
def rememberSubjectScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (r : Resource f p) (identity : Identity) : m (Resource f p) := do
  let subject := identity.subject
  Scan.visits fun _ => r.subjects.rows.length
  if (r.subjects.find (· == subject)).isSome then return r
  Scan.visits fun _ => r.subjects.rows.length
  let subjects ← fromExcept (r.subjects.add subject)
  return {r with subjects}

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 4.2.4:
  4.2.4.  PS Authorization Access (Three-Party)

     The resource has no access server.  It accepts identity and consent
     asserted by whichever PS issued the person token it verified, and
     applies its own policy to the claims in the auth token the PS returns
     Section 13.7.  Any PS can assert to any resource without bilateral
     setup.

     Agent                                 Resource       PS
       |                                      |            |
       | HTTP Sig w/ person_token             |            |
       | POST authorization_endpoint          |            |
       |------------------------------------->|            |
       |                                      |            |
       | resource_token (aud = PS URL)        |            |
       |<-------------------------------------|            |
       |                                      |            |
       | HTTP Sig w/ agent_token              |            |
       | POST auth_token_endpoint             |            |
       | w/ resource_token                    |            |
       | + presented_token                    |            |
       |-------------------------------------------------->|
       |                                      |            |
       | auth_token                           |            |
       |<--------------------------------------------------|
       |                                      |            |
       | HTTP Sig w/ auth_token               |            |
       | GET /api/documents                   |            |
       |------------------------------------->|            |
       |                                      |            |
       | 200 OK                               |            |
       |<-------------------------------------|            |

                Figure 5: PS Authorization Access (Three-Party)

     1.  Presenting its person token, the agent requests access at the
         resource's authorization endpoint, or calls the resource and
         receives a 401 challenge carrying a resource token Section 6.
     2.  The agent sends the resource token to its PS, which returns an
         auth token Section 7.2.
     3.  The agent presents the auth token to the resource.

draft-hardt-oauth-aauth-protocol-11 13.7:
  13.7.  Trust Posture in PS Authorization Access

     In three-party mode, the resource has no AS of its own — it accepts
     identity claims and consent from whichever PS issued the person token
     it verified.  This is a deliberate trust posture: the resource
     externalizes identity claim issuance while retaining policy
     enforcement.  Resources MUST apply their own policy on the resulting
     claims rather than treating the PS-issued auth token as a bearer
     authorization.  Resources that need policy decisions made externally
     (per-resource scope enforcement, organizational gating, billing)
     should deploy an AS and use four-party mode.

     Because identity assertion does not require pre-registration, the
     resource follows the same protocol flow whether it is meeting the
     user for the first time or recognizing a returning one.  The auth
     token's (iss, sub) pair is a stable identifier per user per PS — the
     resource looks up the tuple and creates a new user record on a miss,
     matches an existing one on a hit.  As in many OIDC deployments,
     registration and login are the same flow; the resource's own logic
     distinguishes the two outcomes.  In multi-tenant deployments the auth
     token MAY also carry a tenant claim ([OpenID.Enterprise]); (iss,
     tenant, sub) identifies a user within an organization, and (iss,
     tenant) identifies the organization itself — useful for grouping
     users from the same employer or account.

     The PS MUST protect its signing keys with appropriate rigor —
     compromise of a PS's signing key allows forgery of identity claims
     for every resource that accepts that PS.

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
def rememberSubject (r : Resource f p) (identity : Identity) : Except Error (Resource f p) :=
  rememberSubjectScanning r identity

/- RFC text (verbatim):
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
-/
def acceptScope (api : Interface f) (scope : Option f.Scope) (op : Operation) : Bool :=
  match scope with
  | none => true
  | some value => (api.scopeOK value op).decide

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 8:
  8.  R3 Processing

     The PS and the issuer of the auth token fetch R3 documents, for
     different purposes:

     *  *The PS* fetches R3 to present the display section to the user
        during consent — summary, implications, data accessed,
        irreversibility.  The PS uses this information to determine
        whether the request fits the mission scope and to obtain informed
        user consent. display is resource-asserted content, which the PS
        visually distinguishes from the agent's justification
        ([I-D.hardt-oauth-aauth-protocol], Consent Presentation).
     *  *The issuer* fetches R3 to evaluate operations for policy
        decisions and to populate r3_granted and r3_per_call in the auth
        token.

     The issuer is the AS in four-party access and the PS in three-party
     access ([I-D.hardt-oauth-aauth-protocol], PS Authorization Access
     (Three-Party)), where the PS fetches for both purposes.  Each
     verifies r3_s256 against the fetched document independently, and
     because R3 documents are content-addressed, each can cache
     aggressively by hash.

draft-hardt-aauth-r3-00 8.1:
  8.1.  Issuer Processing

     When the issuer of the auth token receives a resource token
     containing r3_uri and r3_s256, it MUST:

     1.  Verify the resource token, and the presented_token sent with it,
         per ([I-D.hardt-oauth-aauth-protocol], Resource Token
         Verification).
     2.  Fetch the R3 document at r3_uri.  The issuer MAY use a cached
         copy if the cache entry was stored with the same r3_s256 value.
     3.  Compute the SHA-256 hash of the bytes received and compare it to
         r3_s256.  If the hashes do not match, the issuer MUST reject the
         resource token.
     4.  Record r3_uri and r3_s256 in its audit log alongside the token
         issuance event, the timestamp, ps and sub from the resource
         token, agent_jkt from the resource token, and the agent
         identifier.
     5.  Use the operations section for policy evaluation.
     6.  Include r3_uri, r3_s256, r3_granted, and (if applicable)
         r3_per_call in the issued auth token.

     The agent identifier in step 4 does not come from the resource token.
     No token a resource issues carries one
     ([I-D.hardt-oauth-aauth-protocol], Why No Agent Identifier Reaches a
     Resource): the resource token binds to the agent's key through
     agent_jkt and names the person through ps and sub.  The issuer takes
     the agent identifier from the sub of an agent token.  In three-party
     access that is the agent token that signed the token request
     ([I-D.hardt-oauth-aauth-protocol], Auth Token Request).  In four-
     party access it is the agent_token the PS is REQUIRED to send

     alongside the resource token ([I-D.hardt-oauth-aauth-protocol], PS-
     to-AS Token Request); the PS is the only caller of an AS token
     endpoint ([I-D.hardt-oauth-aauth-protocol], PS-AS Federation), so the
     AS always has one.  Where the request also carries a subagent_token,
     that token's sub is the agent the auth token is bound to and is the
     identifier the issuer records; the other agent token's sub is its
     parent, and an issuer that distinguishes them SHOULD record both.

draft-hardt-aauth-r3-00 8.3:
  8.3.  Caching

     The issuer is not required to retain R3 documents beyond their
     immediate use in token issuance.  Its audit log records r3_uri and
     r3_s256, which is enough to re-fetch and verify the document later.

draft-hardt-aauth-r3-00 11.3:
  11.3.  Audit Log Integrity

     The issuer MUST write audit log entries atomically with token
     issuance.  An auth token issued without a corresponding audit log
     entry creates an undetectable gap in the observability record.
     Implementations SHOULD use transactional writes or equivalent
     mechanisms.
-/
def checkDocument (api : Interface f) (reference : R3Ref)
    (document : Document f) : Except Error Unit := do
  if document.reference ≠ reference ∨ !(api.documentOK document).decide then throw .invalidDocument
  return ()

/- States no RFC rule: the same machine step with its work counted, or a helper of a step; the draft text is quoted on the step it serves. -/
def addProposalScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (call : Call f) (delivery : Delivery) :
    m (Resource f p × ResourceReply f) := do
  let some document := api.createProposal call | throw .invalidDocument
  fromExcept (checkDocument api document.reference document)
  let .proposal stored := document.description | throw .invalidDocument
  if call.operation ≠ stored.operation ∨ !(api.parametersOK call stored).decide then
    throw .invalidDocument
  if (p.classReference.map (fun ref =>
      ref.digest == document.reference.digest || ref.uri == document.reference.uri)).getD false then
    throw .invalidDocument
  Scan.visits fun _ => r.jobs.rows.length
  if (r.jobs.find fun job => job.document.reference.digest == document.reference.digest ||
      job.document.reference.uri == document.reference.uri ||
      (delivery == .hold202 && job.delivery == .hold202 && job.pending == s.pending)).isSome then
    throw .capacity
  let deadline := min a.common.exp (expiresAt s.now p.limits.pendingTTL)
  let proposal := ⟨document.reference, document.bytes, stored⟩
  let job : Job f := ⟨proposal, call, delivery, s.pending, deadline, a.common.exp, a.common.ref,
    a.bound.identity, a.bound.key, a.account, .waiting⟩
  Scan.visits fun _ => r.jobs.rows.length
  let jobs ← fromExcept (r.jobs.add job)
  let pending := match delivery with
    | .retry401 => none
    | .hold202 => some (⟨p.resource, s.pending, p.limits.retryAfter⟩ : Pending)
  return ({r with jobs}, .challenge
    (makeChallenge p api s (.auth a) (some document.reference) a.scope a.account) pending)


end AAuth

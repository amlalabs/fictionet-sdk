module

public import AAuth.Machines.Part3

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
def addProposal (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (call : Call f) (delivery : Delivery) :
    Except Error (Resource f p × ResourceReply f) :=
  addProposalScanning p api r s a call delivery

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
def checkCompletion (api : Interface f) (a : AuthClaims f) (g : Grant) (job : Job f)
    (retry : Option (Call f)) : Except Error Unit :=
  if g.reference ≠ job.document.reference ∨ a.bound.identity ≠ job.identity ∨
      a.bound.key ≠ job.signingKey ∨ a.account ≠ job.account ∨
      job.parentExpiry.toNat < a.common.exp.toNat then .error .invalidDocument
  else if ¬ approvedOperation g job.call.operation ∨
      !acceptScope api a.scope job.call.operation then .error .missingGrant
  else match retry with
    | none => .ok ()
    | some actual =>
      if actual.operation ≠ job.document.call.operation ∨
          !(api.parametersOK actual job.document.call).decide then
        .error .badParameters
      else .ok ()

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 9.1:
  9.1.  Resource Enforcement

     The resource matches each incoming API call against the auth token
     claims:

     1.  *Match in r3_granted*: serve the request.
     2.  *Match in r3_per_call*: build a per-call proposal Section 10 and
         return AAuth-Requirement with a resource token referencing it.
         The issuer evaluates the specific call against the proposed
         parameters.
     3.  *No match*: reject the request.

     No token introspection or R3 document fetch is needed at enforcement
     time.  The resource uses the vocabulary it already understands.

     When r3_operations was not used (the agent received the resource
     token in a challenge rather than from the authorization endpoint),
     the issuer populates r3_granted and r3_per_call based on the
     operations defined in the R3 document and its own policy.  The issuer
     decides which operations to grant outright and which to make per-
     call.
-/
def usedGrant (rows : Table (Job f) n) (key : TokenRef) : Bool :=
  (rows.find fun row =>
    match row.status with
    | .waiting | .expired => false
    | .completed token _ _ _ _ => token == key).isSome

/- States no RFC rule: the same machine step with its work counted, or a helper of a step; the draft text is quoted on the step it serves. -/
def consumeScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (envelope : f.Jose) (job : Job f) (retry : Option (Call f)) :
    m (Resource f p × ResourceReply f) := do
  let key := a.common.ref
  match job.status with
  | .waiting =>
    if !isLive s.now job.deadline then
      Scan.visits fun _ => r.jobs.rows.length
      let jobs := r.jobs.change (fun row => row.document.reference == job.document.reference)
        {job with status := .expired}
      return ({r with jobs}, .failed .pendingExpired)
    else
      Scan.visits fun _ => r.jobs.rows.length
      if usedGrant r.jobs key then throw .gone
      let result := api.execute (retry.getD job.call)
      let configured := expiresAt s.now p.limits.resultTTL
      let hold := match job.delivery with
        | .retry401 => configured
        | .hold202 => max a.common.exp configured
      let completed := { job with status := .completed key envelope a.common.exp hold result }
      Scan.visits fun _ => r.jobs.rows.length
      let jobs := r.jobs.change (fun row => row.document.reference == job.document.reference) completed
      return ({r with jobs}, .result (.executed result))
  | .expired => throw .gone
  | .completed used original _ retention result =>
    letI := api.joseEq
    if key ≠ used ∨ envelope ≠ original ∨
        retention.toNat < s.now.toNat then
      throw .gone
    else return (r, .result (.retained result))

/- RFC text (verbatim):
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
def consume (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (envelope : f.Jose) (job : Job f) (retry : Option (Call f)) :
    Except Error (Resource f p × ResourceReply f) :=
  consumeScanning p api r s a envelope job retry

/- States no RFC rule: the same machine step with its work counted, or a helper of a step; the draft text is quoted on the step it serves. -/
def completeScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (envelope : f.Jose) (g : Grant) (job : Job f) (retry : Option (Call f)) :
    m (Resource f p × ResourceReply f) := do
  Scan.visits fun _ => g.granted.operations.length
  fromExcept (checkCompletion api a g job retry)
  Scan.visits fun _ => r.revoked.rows.length
  fromExcept (checkRevoked r s.now job.base)
  consumeScanning p api r s a envelope job retry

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
def complete (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (envelope : f.Jose) (g : Grant) (job : Job f) (retry : Option (Call f)) :
    Except Error (Resource f p × ResourceReply f) :=
  completeScanning p api r s a envelope g job retry

/- States no RFC rule: the same machine step with its work counted, or a helper of a step; the draft text is quoted on the step it serves. -/
def checkRequestedOperationsScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (ops : OperationSet) : m Unit := do
  Scan.visits fun _ => p.limits.operations + 1
  if ¬ setBound p ops then throw .capacity
  let some reference := p.classReference | throw .invalidDocument
  let some doc := api.loadDocument reference | throw .invalidDocument
  fromExcept (checkDocument api reference doc)
  let .class source := doc.description | throw .invalidDocument
  Scan.visits fun _ => p.limits.operations + 1
  if ¬ setBound p source then throw .capacity
  Scan.visits fun _ => 2 * narrowingVisitBound p.limits.operations
  if !narrows ops source || !narrows source ops then throw .missingGrant

/- States no RFC rule: the same machine step with its work counted, or a helper of a step; the draft text is quoted on the step it serves. -/
def authorizeResourceScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) (requested : Option OperationSet) (scope : Option f.Scope)
    (account : Option Name) : m (Resource f p × ResourceReply f) := do
  if req.method ≠ .post ∨ req.target ≠ p.authorizationEndpoint then throw .invalidInput
  let token ← fromExcept (jwtKey req)
  let .person person ← validateResourceCredentialScanning p api r s.now req token
    | throw .personTokenRequired
  if let some ops := requested then
    checkRequestedOperationsScanning p api ops
  if scope.isNone ∧ p.classReference.isNone then throw .invalidInput
  let r ← rememberSubjectScanning r person.bound.identity
  return (r, .challenge (makeChallenge p api s (.person person) p.classReference scope account) none)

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

draft-hardt-aauth-r3-00 6.1:
  6.1.  Request

     The agent sends r3_operations in the authorization endpoint request,
     presenting a person token in Signature-Key as the protocol requires
     there ([I-D.hardt-oauth-aauth-protocol], Authorization Endpoint):

     POST /authorize HTTP/1.1
     Host: calendar.example.com
     Content-Type: application/json
     Signature-Input: sig=("@method" "@authority" "@path" "signature-key");created=1741824000
     Signature: sig=:...signature bytes...:
     Signature-Key: sig=jwt;jwt="eyJhbGciOiJFZDI1NTE5IiwidHlwIjoiYWEtcGVyc29uK2p3dCJ9..."

     {
       "r3_operations": {
         "vocabulary": "urn:aauth:vocabulary:openapi",
         "operations": [
           { "operationId": "createEvent" },
           { "operationId": "updateEvent" }
         ]
       }
     }

     *r3_operations* (OPTIONAL).  An object containing:

     *  *vocabulary* (REQUIRED).  A URI identifying the vocabulary.  MUST
        be supported by the resource as advertised in r3_vocabularies.
     *  *operations* (REQUIRED).  An array of operation requests.
        Structure is vocabulary-specific; see Section 4.3.1 through
        Section 4.3.7.

     An agent MAY send r3_operations in place of scope at the
     authorization endpoint, as R3 claims may replace scope in the
     resource token ([I-D.hardt-oauth-aauth-protocol], Resource Token
     Structure).

     When r3_operations is present, the resource maps the declared
     operations to an appropriate R3 document and includes r3_uri and
     r3_s256 in the resource token.  When r3_operations is absent, the
     resource MAY still include R3 claims in the resource token based on
     its own policy.

draft-hardt-aauth-r3-00 6.3:
  6.3.  Operations Spanning Multiple Definitions

     A resource MAY organize its authorization definitions into multiple
     R3 documents internally — for example, one document per scope or
     operation group.  A single resource token carries exactly one r3_uri/
     r3_s256 pair, and the resulting auth token therefore pins exactly one
     R3 document.

     When an agent's r3_operations request includes operations that the
     resource maps to more than one of its internal definitions, the
     resource MUST compose a single R3 document that covers all of the
     requested operations and reference that composed document in the
     resource token:

     *  *operations* is the union of the requested operations, expressed
        in the request's vocabulary.
     *  *display* describes the combined access.  The resource MAY merge
        the display sections of the underlying definitions (for example,
        concatenating implications and unioning data_accessed) or author a
        purpose-built summary for the combination.

     The composed document is served at a fresh content-addressed r3_uri
     exactly like any other R3 document (see Section 7.2): the resource
     builds it on the fly and persists the serialized bytes so the hash
     remains stable across the AS and PS fetches.  Because R3 documents
     are content-addressed, an identical combination of operations reduces
     to the same hash and MAY be cached and reused across requests.

     This composition is opaque to the agent.  The agent sees one r3_uri/
     r3_s256 in the resource token regardless of how many internal
     definitions the requested operations were drawn from, and the auth
     token's r3_granted and r3_per_call claims express the granted
     operations against that single composed document.
-/
def authorizeResource (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) (requested : Option OperationSet) (scope : Option f.Scope)
    (account : Option Name) : Except Error (Resource f p × ResourceReply f) :=
  authorizeResourceScanning p api r s req requested scope account


end AAuth

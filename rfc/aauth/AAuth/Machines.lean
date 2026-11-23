module

public import AAuth.Scan

@[expose] public section

namespace AAuth

/- States no RFC rule: the bounded record store the machines keep. -/
structure Table (α : Type) (capacity : Nat) where
  rows : List α
  bounded : rows.length ≤ capacity

/- States no RFC rule: the empty record store. -/
def Table.empty : Table α n := ⟨[], Nat.zero_le n⟩
/- States no RFC rule: looks up a record. -/
def Table.find (t : Table α n) (p : α → Bool) : Option α := t.rows.find? p

/- States no RFC rule: adds a record. -/
def Table.add (t : Table α n) (row : α) : Except Error (Table α n) :=
  if room : t.rows.length < n then .ok ⟨row :: t.rows, Nat.succ_le_of_lt room⟩
  else .error .capacity

/- States no RFC rule: drops records. -/
def Table.keep (t : Table α n) (p : α → Bool) : Table α n :=
  ⟨t.rows.filter p, Nat.le_trans (List.length_filter_le _ _) t.bounded⟩

/- States no RFC rule: updates a record. -/
def Table.change (t : Table α n) (p : α → Bool) (row : α) : Table α n :=
  ⟨t.rows.map (fun old => if p old then row else old), by simpa using t.bounded⟩

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.12.1:
     The issuer is not a request parameter.  The recipient takes it from
     the identity it verified on the signature: a caller revokes only its
     own tokens.  Recipients maintaining revocation state MUST key it by
     (iss, jti), where iss is the verified identity of the caller.  A
     recipient MAY discard an entry once the current time is past exp plus
     its clock skew tolerance, and MAY reject a revocation whose exp is
     further in the future than the longest lifetime it accepts for any
     token.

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
-/
structure Revoked where
  token : TokenRef
  untilTime : Nat

/- States no RFC rule: the work in progress of a resource step. -/
inductive WorkState (f : Formats) where
  | waiting
  | expired
  | completed (token : TokenRef) (envelope : f.Jose) (exp : Time) (retainThrough : Time) (result : Name)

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
structure Job (f : Formats) where
  document : Proposal f
  call : Call f
  delivery : Delivery
  pending : Name
  deadline : Time
  parentExpiry : Time
  base : TokenRef
  identity : Identity
  signingKey : Key
  account : Option Name
  status : WorkState f := .waiting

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
-/
structure Resource (f : Formats) (p : Profile) where
  jobs : Table (Job f) p.limits.entries := .empty
  revoked : Table Revoked p.limits.entries := .empty
  subjects : Table Subject p.limits.entries := .empty

/- RFC text (verbatim):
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
-/
inductive Withdrawal where
  | agentToken | resourceToken

/- RFC text (verbatim):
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
-/
def Withdrawal.error : Withdrawal → Error
  | .agentToken => .revokedAgentToken
  | .resourceToken => .revokedResourceToken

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
-/
structure Approval (f : Formats) where
  challenge : ResourceClaims f
  presentedExpiry : Time
  proposal : Proposal f
  owner : Key
  ownerSubject : Name
  ownerToken : TokenRef
  pending : Name
  deadline : Time
  status : Option Decision := none
  withdrawal : Option Withdrawal := none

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
def Approval.operation (approval : Approval f) : Operation := approval.proposal.call.operation

/- RFC text (verbatim):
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
/-- A signed withdrawal stays with the pending exchange until it is retired,
    even if the token's entry in the revocation table can be discarded. -/
def Approval.withdraw (row : Approval f) (cause : Withdrawal) (token : TokenRef) : Approval f :=
  let dependency := match cause with
    | .agentToken => row.ownerToken
    | .resourceToken => row.challenge.common.ref
  if dependency = token ∧ row.withdrawal.isNone then {row with withdrawal := some cause} else row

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
-/
structure PersonServer (f : Formats) (p : Profile) where
  approvals : Table (Approval f) p.limits.entries := .empty
  revoked : Table Revoked p.limits.entries := .empty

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
structure Pending where
  origin : Name
  location : Name
  retryAfter : Nat
  deriving DecidableEq, Repr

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
-/
inductive Result where
  | executed (value : Name)
  | retained (value : Name)
  deriving DecidableEq, Repr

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
inductive ResourceReply (f : Formats) where
  | challenge (token : Jwt f) (held : Option Pending)
  | result (reply : Result)
  | document (document : Document f)
  | revoked
  | failed (reason : Error)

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
structure Audit where
  reference : R3Ref
  time : Time
  person : Name
  subject : Name
  agentJkt : Name
  agent : Name
  deriving DecidableEq, Repr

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
-/
inductive PersonReply (f : Formats) where
  | issued (token : Jwt f) (expiresIn : Nat) (audit : Option Audit)
  | pending (poll : Pending)
  | revoked
  | failed (reason : Error)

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
def isLive (now exp : Time) : Bool := decide (now.toNat < exp.toNat)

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
-/
def Job.retainedAt (now : Time) (job : Job f) : Bool :=
  match job.status with
  | .waiting | .expired => isLive now job.parentExpiry
  | .completed _ _ _ retention _ =>
    isLive now job.parentExpiry || decide (now.toNat ≤ retention.toNat)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.12.1:
     The issuer is not a request parameter.  The recipient takes it from
     the identity it verified on the signature: a caller revokes only its
     own tokens.  Recipients maintaining revocation state MUST key it by
     (iss, jti), where iss is the verified identity of the caller.  A
     recipient MAY discard an entry once the current time is past exp plus
     its clock skew tolerance, and MAY reject a revocation whose exp is
     further in the future than the longest lifetime it accepts for any
     token.
-/
def Revoked.retainedAt (now : Time) (row : Revoked) : Bool := decide (now.toNat ≤ row.untilTime)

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
-/
def Resource.tick (r : Resource f p) (now : Time) : Resource f p :=
  { r with jobs := r.jobs.keep (Job.retainedAt now), revoked := r.revoked.keep (Revoked.retainedAt now) }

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

draft-hardt-oauth-aauth-protocol-11 11.12.1:
     The issuer is not a request parameter.  The recipient takes it from
     the identity it verified on the signature: a caller revokes only its
     own tokens.  Recipients maintaining revocation state MUST key it by
     (iss, jti), where iss is the verified identity of the caller.  A
     recipient MAY discard an entry once the current time is past exp plus
     its clock skew tolerance, and MAY reject a revocation whose exp is
     further in the future than the longest lifetime it accepts for any
     token.
-/
def PersonServer.tick (ps : PersonServer f p) (now : Time) : PersonServer f p :=
  { approvals := ps.approvals.keep fun approval => isLive now approval.deadline
    revoked := ps.revoked.keep (Revoked.retainedAt now) }

/- RFC text (verbatim):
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
-/
def isRevoked (rows : Table Revoked n) (now : Time) (token : TokenRef) : Bool :=
  (rows.find fun row => row.token == token && decide (now.toNat ≤ row.untilTime)).isSome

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
-/
def checkRevoked (r : Resource f p) (now : Time) (token : TokenRef) : Except Error Unit :=
  if isRevoked r.revoked now token then .error .revokedJwt else .ok ()

/- States no RFC rule: the same machine step with its work counted, or a helper of a step; the draft text is quoted on the step it serves. -/
def recordRevocationScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (rows : Table Revoked p.limits.entries)
    (now : Time) (req : Request f) (notice : Revocation) (target : Target)
    (issuer : Name) (metadata : Metadata) : m (Table Revoked p.limits.entries) := do
  if req.method ≠ .post ∨ req.target ≠ target ∨ req.rawBody.isNone then
    throw .invalidInput
  Scan.visits fun _ => httpRequestVisitBound p.limits.components
  let caller ← fromExcept (checkServer p api now req metadata .mandatory)
  if caller ≠ issuer then throw .unsupportedIssuer
  let token : TokenRef := ⟨caller, notice.jti⟩
  let matchToken := fun row : Revoked => row.token == token
  let bound := notice.exp.toNat + p.revokeSkew
  Scan.visits fun _ => rows.rows.length
  if (rows.find matchToken).isSome then return rows
  Scan.visits fun _ => rows.rows.length
  fromExcept (rows.add ⟨token, bound⟩)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.12:
  11.12.  Token Revocation

     A PS and an AS SHOULD provide a revocation endpoint, and so SHOULD a
     resource that accepts person tokens.  A resource that accepts only
     agent tokens receives no revocations.  Revocation endpoints are
     advertised in server metadata as revocation_endpoint.  A server
     without one honors a revoked token until its exp.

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

draft-hardt-oauth-aauth-protocol-11 11.12.3:
  11.12.3.  Revocation Response

     The recipient records the revocation before it calls anyone, then
     makes every downstream revocation it is going to make
     Section 11.12.4, and answers 200 OK once each has a terminal outcome.
     A 200 says the cascade is finished, not that it was started.  Whether
     the recipient holds a record of the token does not enter into it: a
     recipient that verifies tokens statelessly still answers 200 OK,
     having recorded the pair.  There is no "not found" response
     Appendix C.2.7.  A recipient with nothing downstream, such as a
     resource, or a PS or AS receiving a resource token revocation,
     answers at once.

     A downstream revocation is terminal when it was recorded there, or
     when it ended in one of two ways:

     *  revocation_unsupported: the downstream party publishes no
        revocation_endpoint, or answered unsupported_iss.  That party
        honors the tokens until their exp.

     *  revocation_unavailable: the downstream party did not respond,
        timed out, or returned a 5xx or a malformed response.  The caller
        MAY revoke again later.

     *Body.* An AS reports to the PS: its 200 carries a downstream array
     with one entry per resource it revoked at, each with recipient (the
     resource identifier) and error (one of the two values above when the
     revocation there did not succeed, absent when it did).  A PS does not
     report to the agent provider: its 200 to an AP carries an empty body
     Appendix C.2.8.  A recipient with nothing downstream answers with an
     empty body.  A PS MAY report the outcome of a revocation the person
     initiated to that person, per recipient.

     HTTP/1.1 200 OK
     Content-Type: application/json

     {
       "downstream": [
         {
           "recipient": "https://resource.example",
           "error": "revocation_unavailable"
         }
       ]
     }

     A 200 MAY carry no body, and then carries no Content-Type.  A non-
     empty body MUST be application/json and MUST be a JSON object, whose
     downstream member is OPTIONAL.  A caller reads an absent body as the
     revocation recorded with nothing reported, and a non-empty body it
     cannot parse as revocation_unavailable.

     *Deferred completion.* If the cascade takes longer than the recipient
     will hold the connection, or a downstream recipient itself answered
     202, the recipient returns a 202 Accepted deferred response
     Section 11.8 and the caller polls the pending URL for the terminal
     response.  The caller MAY say how long it will wait with Prefer: wait
     ([RFC7240]).  Absent Prefer: wait, the recipient SHOULD hold at least
     long enough for one round trip to each downstream party it will call,
     on the order of 20 seconds for a PS or an AS.  A recipient MAY hold
     for less than the caller asked for and answer 202 at its own cap.

     The poller is a server: it polls the pending URL with a signed GET,
     signing under the same identity that made the revocation, and sends
     no body.  The recipient MUST verify that identity and MUST answer 404
     to a poll from any other.  Retry-After and Prefer: wait apply as on
     any other pending URL.  The terminal response is what the synchronous
     path would have returned, or an error from the table below.  No
     AAuth-Requirement is used.  A recipient with nothing downstream MUST
     NOT answer 202.

     *Idempotence.* A recipient answering a repeated revocation for the
     same (iss, jti) records nothing new, re-attempts each downstream
     revocation that did not succeed, and reports the current outcome.  A
     PS that received revocation_unavailable MAY therefore revoke the
     person token at the AS again later.

     *Errors* use the format in Section 11.9.2:

      +=================+========+=====================================+
      | Error           | Status | Meaning                             |
      +=================+========+=====================================+
      | invalid_request | 400    | Malformed JSON, or a missing or     |
      |                 |        | malformed jti or exp                |
      +-----------------+--------+-------------------------------------+
      | unsupported_iss | 403    | The recipient does not accept       |
      |                 |        | revocations from this caller        |
      +-----------------+--------+-------------------------------------+
      | rate_limited    | 429    | The caller has sent more            |
      |                 |        | revocations than the recipient will |
      |                 |        | accept from it for now.  Retry-     |
      |                 |        | After is REQUIRED.  Distinct from   |
      |                 |        | polling slow_down Section 11.9.4    |
      +-----------------+--------+-------------------------------------+
      | server_error    | 500    | Internal error                      |
      +-----------------+--------+-------------------------------------+

                                   Table 19

     A request whose signature does not verify is answered with 401 and
     the Signature-Error header Section 11.9.

     *What a recipient will accept.* A recipient MAY restrict revocations
     to issuers it holds tokens from, or has a record of exchanging tokens
     with, and answer unsupported_iss to the rest.  A recipient that
     accepts any verified issuer SHOULD bound what one issuer can hold, in
     entries and in rate, and answer rate_limited beyond either.
-/
def recordRevocation (p : Profile) (api : Interface f) (rows : Table Revoked p.limits.entries)
    (now : Time) (req : Request f) (notice : Revocation) (target : Target)
    (issuer : Name) (metadata : Metadata) : Except Error (Table Revoked p.limits.entries) :=
  recordRevocationScanning p api rows now req notice target issuer metadata

/- States no RFC rule: the same machine step with its work counted, or a helper of a step; the draft text is quoted on the step it serves. -/
def receiveRevocationScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) (notice : Revocation) : m (Resource f p) := do
  let revoked ← recordRevocationScanning p api r.revoked s.now req notice p.revokeEndpoint
    p.personServer .person
  return { r with revoked }

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.12:
  11.12.  Token Revocation

     A PS and an AS SHOULD provide a revocation endpoint, and so SHOULD a
     resource that accepts person tokens.  A resource that accepts only
     agent tokens receives no revocations.  Revocation endpoints are
     advertised in server metadata as revocation_endpoint.  A server
     without one honors a revoked token until its exp.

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
def receiveRevocation (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) (notice : Revocation) : Except Error (Resource f p) :=
  receiveRevocationScanning p api r s req notice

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

/- States no RFC rule: the same machine step with its work counted, or a helper of a step; the draft text is quoted on the step it serves. -/
def resourceActionScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) : m (Resource f p × ResourceReply f) := do
  if req.target.authority ≠ p.resource then throw .invalidInput
  match req.body with
  | .revoke notice =>
    let updated ← receiveRevocationScanning p api r s req notice
    return (updated, .revoked)
  | .fetch uri =>
    if req.method ≠ .get ∨ req.target.path ≠ uri ∨ req.rawBody.isSome then throw .invalidInput
    Scan.visits fun _ => httpRequestVisitBound p.limits.components
    let issuer ← fromExcept (checkServer p api s.now req .person .optional)
    if issuer ≠ p.personServer then throw .unsupportedIssuer
    Scan.visits fun _ => r.jobs.rows.length
    if let some job := r.jobs.find (fun row => row.document.reference.uri == uri) then
      return (r, .document job.document.toDocument)
    let some reference := p.classReference | throw .gone
    if reference.uri ≠ uri then throw .gone
    let some doc := api.loadDocument reference | throw .gone
    fromExcept (checkDocument api reference doc)
    return (r, .document doc)
  | .authorize scope account =>
    authorizeResourceScanning p api r s req none scope account
  | .authorizeOperations ops scope account =>
    authorizeResourceScanning p api r s req (some ops) scope account
  | .invoke call =>
    let token ← fromExcept (jwtKey req)
    let presented ← validateResourceCredentialScanning p api r s.now req token
    let .auth a := presented | do
      let some reference := p.classReference | throw .missingGrant
      let r ← rememberSubjectScanning r presented.bound.identity
      return (r, .challenge (makeChallenge p api s presented (some reference) none none) none)
    let r ← rememberSubjectScanning r a.bound.identity
    if !acceptScope api a.scope call.operation then throw .missingGrant
    match a.grant with
    | none =>
      if a.scope.isNone ∨ p.classReference.isSome then throw .missingGrant
      return (r, .result (.executed (api.execute call)))
    | some g =>
      Scan.visits fun _ => 2 * (p.limits.operations + 1)
      if ¬ grantBound p g then throw .capacity
      if p.classReference = some g.reference then
        Scan.visits fun _ => p.limits.operations
        if approvedOperation g call.operation then return (r, .result (.executed (api.execute call)))
        Scan.visits fun _ => p.limits.operations
        if ¬ perCallOperation g call.operation then throw .missingGrant
        addProposalScanning p api r s a call (api.chooseDelivery call)
      else
        Scan.visits fun _ => r.jobs.rows.length
        let some job := r.jobs.find fun row => row.document.reference.digest == g.reference.digest
          | throw .gone
        if job.delivery ≠ .retry401 then throw .gone
        completeScanning p api r s a token.jose g job (some call)
  | .resourcePoll pending =>
    if req.method ≠ .get ∨ req.rawBody.isSome ∨ req.target.path ≠ pending then throw .invalidInput
    let token ← fromExcept (jwtKey req)
    let .auth a ← validateResourceCredentialScanning p api r s.now req token | throw .missingGrant
    let r ← rememberSubjectScanning r a.bound.identity
    let some g := a.grant | throw .missingGrant
    Scan.visits fun _ => 2 * (p.limits.operations + 1)
    if ¬ grantBound p g then throw .capacity
    Scan.visits fun _ => r.jobs.rows.length
    let some job := r.jobs.find fun row => row.delivery == .hold202 && row.pending == pending
      | throw .gone
    completeScanning p api r s a token.jose g job none
  | _ => throw .invalidInput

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
def resourceAction (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) : Except Error (Resource f p × ResourceReply f) :=
  resourceActionScanning p api r s req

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
-/
def Resource.step (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (request : Request f) : Resource f p × ResourceReply f :=
  let live := r.tick s.now
  match resourceAction p api live s request with
  | .ok reply => reply
  | .error error => (live, .failed error)

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 7.2:
  7.2.  Content Addressing

     The R3 hash (r3_s256) is computed as the SHA-256 hash of the bytes of
     the R3 document as served by the resource, base64url-encoded without
     padding.

     The resource's serialization is the document.  There is no
     canonicalization step — verifiers hash the bytes received over the
     wire, not a normalized form.  Resources MUST serialize the R3
     document once and serve those exact bytes verbatim on every request
     for the same r3_uri.  Re-serialization between hash computation and
     serving (e.g. middleware that parses and re-stringifies JSON, CDN
     minification, response framework helpers that reorder keys) will
     produce different bytes and break hash verification.  Resources that
     build R3 documents on the fly SHOULD persist the serialized bytes
     (e.g. in a key-value store keyed by r3_uri or r3_s256) rather than
     re-build the document per request.

     The r3_s256 hash is the document's identity, not the URI.  The AS
     caches documents by hash.  If a resource updates the document at the
     same URI, existing auth tokens still reference the previous hash
     (which the AS has cached).  New resource tokens reference the new
     hash.  This enables:

     *  *Infinite caching by the AS.* A document that verifies against its
        hash need never be re-fetched.
     *  *Permanent audit records.* An auth token carrying r3_s256
        identifies the exact authorization semantics that were approved,
        regardless of subsequent changes at the same URI.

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
-/
/-- The PS signs a bodyless GET for the reference on the configured resource. -/
def documentFetchRequest (p : Profile) (now : Time)
    (sign : Time → Request f → Option (SignatureInput f)) (reference : R3Ref) : Request f :=
  let request : Request f :=
    ⟨.get, ⟨p.resource, reference.uri⟩, none, none, none, .fetch reference.uri⟩
  { request with signature := sign now request }

/- RFC text (verbatim):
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
/-- A synchronous, typed document transport. The PS supplies a signer and the
    document reaches it only through the checked resource fetch endpoint. -/
def Interface.withResourceFetch (api : Interface f) (p : Profile) (r : Resource f p)
    (now : Time) (sign : Time → Request f → Option (SignatureInput f)) : Interface f :=
  { api with loadDocument := fun reference =>
      match (r.step p api ⟨now, 0, 0, 0⟩ (documentFetchRequest p now sign reference)).2 with
      | .document document => some document
      | _ => none }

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

draft-hardt-oauth-aauth-protocol-11 5.3.3:
  5.3.3.  Agent Token Verification

     Verify the agent token per Section 11.5.2, with typ aa-agent+jwt and
     dwk aauth-agent.json, then:

     1.  Verify cnf.jwk matches the key used to sign the HTTP request.
     2.  If ps is present, verify it is a valid HTTPS URL conforming to
         the Server Identifier requirements.
     3.  If parent_agent is present, verify it is a valid agent identifier
         — the parent agent.  Its presence marks this as a sub-agent's
         token Section 10.2; the PS additionally enforces the single-level
         rule Section 10.2 when such a token signs a request.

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
def checkAgentCredential (p : Profile) (api : Interface f) (now : Time)
    (req : Request f) (bodyCoverage : BodyCoverage) : Except Error AgentClaims := do
  let token ← jwtKey req
  let .agent a := token.claims | throw .invalidJwt
  validateJwt api now .agent .agent token
  if a.common.iss ≠ p.agentProvider then throw .unsupportedIssuer
  -- §5.2: `sub` is an agent identifier `aauth:local@domain` in the AP's domain.
  if !(api.agentOK a.common.iss a.sub).decide then throw .invalidJwt
  if let some person := a.ps then
    if !(api.issuerOK person).decide then throw .invalidJwt
  validateHttp p api now req a.key [] bodyCoverage
  return a

/- States no RFC rule: the same machine step with its work counted, or a helper of a step; the draft text is quoted on the step it serves. -/
def validatePersonServerAgentScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (ps : PersonServer f p)
    (now : Time) (req : Request f) (bodyCoverage : BodyCoverage) : m AgentClaims := do
  Scan.visits fun _ => httpRequestVisitBound p.limits.components
  let agent ← fromExcept (checkAgentCredential p api now req bodyCoverage)
  Scan.visits fun _ => ps.revoked.rows.length
  if isRevoked ps.revoked now agent.common.ref then throw .revokedJwt
  return agent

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
def validatePersonServerAgent (p : Profile) (api : Interface f) (ps : PersonServer f p)
    (now : Time) (req : Request f) (bodyCoverage : BodyCoverage) : Except Error AgentClaims :=
  validatePersonServerAgentScanning p api ps now req bodyCoverage

/- States no RFC rule: the same machine step with its work counted, or a helper of a step; the draft text is quoted on the step it serves. -/
def receivePersonServerRevocationScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (ps : PersonServer f p)
    (now : Time) (req : Request f) (notice : Revocation) : m (PersonServer f p) := do
  let some endpoint := p.personRevokeEndpoint | throw .invalidInput
  let some input := req.signature | throw .invalidSignature
  let .server _ metadata _ := input.key | throw .unsupportedScheme
  let (issuer, cause) ← match metadata with
    | .agent => pure (p.agentProvider, Withdrawal.agentToken)
    | .resource => pure (p.resource, Withdrawal.resourceToken)
    | _ => throw .unsupportedIssuer
  let revoked ← recordRevocationScanning p api ps.revoked now req notice endpoint issuer metadata
  Scan.visits fun _ => ps.approvals.rows.length
  let approvals : Table (Approval f) p.limits.entries :=
    ⟨ps.approvals.rows.map (fun row => row.withdraw cause ⟨issuer, notice.jti⟩),
      by simpa using ps.approvals.bounded⟩
  return { approvals, revoked }

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.12:
  11.12.  Token Revocation

     A PS and an AS SHOULD provide a revocation endpoint, and so SHOULD a
     resource that accepts person tokens.  A resource that accepts only
     agent tokens receives no revocations.  Revocation endpoints are
     advertised in server metadata as revocation_endpoint.  A server
     without one honors a revoked token until its exp.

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
def receivePersonServerRevocation (p : Profile) (api : Interface f) (ps : PersonServer f p)
    (now : Time) (req : Request f) (notice : Revocation) : Except Error (PersonServer f p) :=
  receivePersonServerRevocationScanning p api ps now req notice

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
def presentedForIssue (p : Profile) (api : Interface f) (now : Time) (agent : AgentClaims)
    (envelope : Issue f) : Except Error (ResourceClaims f × Presented f) := do
  let .resource c := envelope.challenge.claims | throw .invalidResourceToken
  match validateJwt api now .resource .resource envelope.challenge with
  | .error .expiredJwt => throw .expiredResourceToken
  | .error _ => throw .invalidResourceToken
  | .ok () => pure ()
  if c.aud ≠ p.personServer ∨ c.identity.ps ≠ p.personServer ∨
      c.common.iss ≠ p.resource ∨ c.agentJkt ≠ api.thumbprint agent.key then
    throw .invalidResourceToken
  let presented ← match validatePresented api now c.common.iss agent.key envelope.presented with
    | .ok result => pure result
    | .error .expiredJwt => throw .expiredPresentedToken
    | .error _ => throw .invalidPresentedToken
  if c.presentedJti ≠ presented.common.jti ∨ c.identity ≠ presented.bound.identity then
    throw .invalidResourceToken
  if c.scope.isNone ∧ c.r3.isNone then throw .invalidResourceToken
  return (c, presented)

/- States no RFC rule: the same machine step with its work counted, or a helper of a step; the draft text is quoted on the step it serves. -/
def makeGrantScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (reference : R3Ref) (d : Document f) : m Grant := do
  fromExcept (checkDocument api reference d)
  match d.description with
  | .class source =>
    Scan.visits fun _ => p.limits.operations + 1
    if ¬ setBound p source then throw .capacity
    let g := {api.classGrant source with reference}
    Scan.visits fun _ => 2 * (p.limits.operations + 1)
    if ¬ grantBound p g then throw .capacity
    Scan.visits fun _ => 2 * narrowingVisitBound p.limits.operations
    if !narrows g.granted source ||
        !(g.perCall.map (fun ops => narrows ops source)).getD true then throw .missingGrant
    return g
  | .proposal call =>
    let g : Grant := ⟨reference, ⟨call.operation.vocabulary, [call.operation.id]⟩, none⟩
    Scan.visits fun _ => 1
    if ¬ grantBound p g then throw .capacity
    return g
  | .release .. => throw .invalidDocument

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
def makeGrant (p : Profile) (api : Interface f) (reference : R3Ref)
    (d : Document f) : Except Error Grant :=
  makeGrantScanning p api reference d

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 9:
  9.  Auth Token Extensions

     R3 extends the auth token defined in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) (a JWT with typ: aa-auth+jwt) with
     claims for audit provenance and vocabulary-based grants.  The
     resource can enforce authorization directly from these claims.

     The base claims are those of Auth Token Structure in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) and are not restated here.  The
     issuer is the AS in four-party access and the PS in three-party
     access Section 8.  An auth token carries no agent identifier; cnf
     binds it to one key, and the resource enforces against sub and the R3
     claims below.

     R3 extension claims: - *r3_uri* (REQUIRED for R3): The URI of the R3
     document that was in effect at approval time. - *r3_s256* (REQUIRED
     for R3): The SHA-256 hash of that R3 document. - *r3_granted*
     (REQUIRED for R3): Operations the issuer fully authorized.  The
     resource serves these immediately. - *r3_per_call* (OPTIONAL):
     Operations authorized in principle but requiring per-call approval
     based on the specific parameters the agent provides.

     {
       "typ": "aa-auth+jwt",
       "alg": "Ed25519",
       "kid": "as-key-1"
     }

     {
       "iss": "https://as.example.com",
       "dwk": "aauth-access.json",
       "aud": "https://calendar.example.com",
       "jti": "at-9d4c1e",
       "ps": "https://ps.example",
       "sub": "8f14e45fceea167a5a36dedd4bea2543",
       "cnf": { "jwk": { "kty": "OKP", "crv": "Ed25519",
                         "x": "NzbLsXh8uDCcd...", "alg": "Ed25519" } },
       "r3_uri": "https://calendar.example.com/r3/a1b2c3d4",
       "r3_s256": "aBcDeFgHiJkLmNoPqRsTuVwXyZ0123456789abcd",
       "r3_granted": {
         "vocabulary": "urn:aauth:vocabulary:mcp",
         "operations": [
           { "tool": "list_calendar_events" },
           { "tool": "modify_calendar_event" }
         ]
       },
       "r3_per_call": {
         "vocabulary": "urn:aauth:vocabulary:mcp",
         "operations": [
           { "tool": "create_calendar_event" }
         ]
       },
       "iat": 1741824000,
       "exp": 1741824900
     }

     *r3_uri* and *r3_s256* provide audit provenance: a permanent,
     verifiable record of which R3 document was in effect at approval
     time.  The issuer can verify the R3 document by fetching r3_uri and
     checking r3_s256.

     *r3_granted* and *r3_per_call* use the same vocabulary-specific
     operation format as the R3 document's operations field and the
     agent's r3_operations request:

     *  *vocabulary* (REQUIRED).  The vocabulary URI.
     *  *operations* (REQUIRED).  An array of operations using the
        vocabulary-specific structure.  The issuer MAY narrow the grant to
        fewer operations than defined in the R3 document.

     The distinction: r3_granted operations are fully authorized and the
     resource serves them. r3_per_call operations require the resource to
     challenge when the agent actually calls.  On the challenge the
     resource builds a *per-call proposal* Section 10 — a content-
     addressed document carrying the specific parameters of the call — and
     the issuer evaluates those concrete parameters before issuing a per-
     call auth token.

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
def grantExpiry (s : Stamp) (agent : AgentClaims) (presentedExpiry : Time) : Time :=
  min (expiresAt s.now 3600) (min agent.common.exp presentedExpiry)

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
def issueAuth (p : Profile) (api : Interface f) (s : Stamp) (agent : AgentClaims)
    (c : ResourceClaims f) (presentedExpiry : Time) (grant : Option Grant) :
    Except Error (PersonReply f) := do
  let exp := grantExpiry s agent presentedExpiry
  if !isLive s.now exp then throw .expiredPresentedToken
  let claims : AuthClaims f :=
    { common := stamped s .auth .person p.personServer exp
      bound := ⟨c.common.iss, agent.key, c.identity⟩
      scope := c.scope
      account := c.account
      grant }
  let audit := c.r3.map fun r =>
    (⟨r, s.now, c.identity.ps, c.identity.sub, c.agentJkt, agent.sub⟩ : Audit)
  return .issued ⟨.auth claims, api.signedAuth claims⟩ (exp.toNat - s.now.toNat) audit

/- States no RFC rule: the same machine step with its work counted, or a helper of a step; the draft text is quoted on the step it serves. -/
def pollApprovalScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (pending : Name) : m (PersonServer f p × PersonReply f) := do
  if req.method ≠ .get ∨ req.rawBody.isSome ∨ req.target.path ≠ pending then throw .invalidInput
  let agent ← validatePersonServerAgentScanning p api ps s.now req .optional
  Scan.visits fun _ => ps.approvals.rows.length
  let some approval := ps.approvals.find (fun row => row.pending == pending) | throw .gone
  if approval.owner ≠ agent.key ∨ approval.ownerSubject ≠ agent.sub then throw .wrongKey
  Scan.visits fun _ => ps.approvals.rows.length
  let remaining := {ps with approvals := ps.approvals.keep fun row => row.pending != pending}
  if let some withdrawal := approval.withdrawal then
    return (remaining, .failed withdrawal.error)
  Scan.visits fun _ => ps.revoked.rows.length
  if isRevoked ps.revoked s.now approval.challenge.common.ref then
    return (remaining, .failed .revokedResourceToken)
  if !isLive s.now approval.presentedExpiry then
    return (remaining, .failed .expiredPresentedToken)
  let some decision := approval.status |
    return (ps, .pending ⟨p.personServer, pending, p.limits.retryAfter⟩)
  match decision with
  | .deny => return (remaining, .failed .denied)
  | .approve =>
    let challenge := approval.challenge
    if !isLive s.now challenge.common.exp then
      return (remaining, .failed .expiredResourceToken)
    let some reference := challenge.r3 | throw .invalidResourceToken
    let op := approval.operation
    let grant : Grant := ⟨reference, ⟨op.vocabulary, [op.id]⟩, none⟩
    return (remaining, ← fromExcept
      (issueAuth p api s agent challenge approval.presentedExpiry (some grant)))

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
-/
def PersonServer.step (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (request : Request f) : PersonServer f p × PersonReply f :=
  let live := ps.tick s.now
  match personAction p api live s request with
  | .ok reply => reply
  | .error error => (live, .failed error)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.2.3:
  7.2.3.  Resource-Initiated Interaction

     When the resource token carries an interaction claim Section 6.7.1,
     the resource needs its own user-facing flow, typically an OAuth
     authorization at a third-party service, before the PS can issue an
     auth token.  The PS resolves the resource's interaction before
     presenting its own consent: if the user declines at the resource, PS
     consent is moot.

     1.  The PS returns 202 to the agent with its own interaction URL, as
         for any consent interaction.
     2.  The user arrives at the PS's interaction page.  The PS shows an
         interstitial explaining that the resource requires additional
         permissions.
     3.  The PS redirects the user to the resource's interaction endpoint
         using the standard callback pattern, where ps_callback_url is a
         PS-generated, per-flow URL:
         {interaction.url}?code={interaction.code}&callback={ps_callback_url}
     4.  The resource completes its own flow.  The resource MUST redirect
         the user to the callback URL when its flow completes,
         successfully or with an error per Section 7.3.1.
     5.  If the callback carries an error parameter, the PS abandons the
         authorization and returns the mapped polling error to the agent.
         Otherwise it continues with its own consent step.
     6.  On user approval, the PS issues the auth token and resolves the
         agent's pending request.

     A resource's interaction endpoint MUST support the
     ?code=...&callback=... pattern whether the redirect comes from an
     agent or from a PS; it need not distinguish the two.  The
     interaction.url MUST be an HTTPS URL; the PS MUST validate this
     before redirecting and MUST apply its egress admission policy to it.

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

draft-hardt-oauth-aauth-protocol-11 7.4:
  7.4.  Consent Presentation

     A consent surface carries content from two sources, and the person
     deciding needs to know which is which.

     *Resource-asserted* content comes from the party that will carry out
     the access: the name, description, logo_uri, and scope_descriptions
     in the resource's metadata Section 11.2.4, any claim in the resource
     token Section 6, and the display section of an R3 document
     ([I-D.hardt-aauth-r3]).

     *Agent-asserted* content comes from the party asking for the access:
     the justification, platform, and device parameters of the token
     request Section 7.2, and the agent's clarification responses
     Section 7.5.  The agent chooses the words and gains from being
     believed.

     A PS MUST visually distinguish resource-asserted content from agent-
     asserted content when rendering a consent surface, and MUST attribute
     agent-asserted content to the agent.  A PS MUST NOT base an
     authorization decision solely on agent-asserted content where
     resource-asserted content covering the same operation is available.

     Neither requirement suppresses the justification: it is presented, as
     the agent's claim.  Where the Supervisor Section 4.3 is a supervision
     server rather than a person reading a screen, the PS MUST convey the
     same distinction in whatever form that context takes.

draft-hardt-oauth-aauth-protocol-11 11.6.3:
  11.6.3.  Interaction Required

     When a server requires user action, such as authentication, consent,
     or payment approval, it returns a 202 Accepted response:

     HTTP/1.1 202 Accepted
     AAuth-Requirement:
         requirement=interaction;
         url="https://example.com/interact";
         code="A1B2-C3D4"
     Location: /pending/f7a3b9c
     Retry-After: 0

     The AAuth-Requirement header MUST include the following parameters:

     *  url (String): The interaction URL where the user completes the
        required action.  MUST use the https scheme and MUST NOT contain
        query or fragment components.
     *  code (String): An interaction code that links the agent's pending
        request to the user's session at the interaction URL.  Generated
        and compared per Section 11.6.3.1.

     The response MUST also include:

     *  Location: A URL the agent polls (with GET) for a terminal
        response.
     *  Retry-After: Recommended polling interval in seconds.

draft-hardt-oauth-aauth-protocol-11 11.6.4:
  11.6.4.  Approval Pending

     When a server is obtaining approval from another party without
     requiring the agent to direct a user, for example via push
     notification, email, or administrator review:

     HTTP/1.1 202 Accepted
     AAuth-Requirement: requirement=approval
     Location: /pending/f7a3b9c
     Retry-After: 30

     The response MUST include Location and Retry-After.  The agent polls
     the Location URL with GET requests until a terminal response is
     received.  No user action is required at the agent side.  The same
     terminal response codes apply as for interaction.

draft-hardt-oauth-aauth-protocol-11 13.13:
  13.13.  PS Approval Endpoint Authentication

     When the PS approval/consent endpoint is reachable beyond a single-
     user local deployment, the PS MUST authenticate the approving party
     before acting on a consent or denial decision.  Acceptable mechanisms
     include an operator session cookie, a signed request from an
     authenticated operator, or an equivalent out-of-band channel.

     An unauthenticated approval endpoint allows a remote party to consent
     on the user's behalf — a privilege escalation that breaks the agent-
     person binding invariant Section 13.14.  A locally-trusted PS
     (loopback only, no external network reachability) is exempt from this
     requirement provided it enforces OS-level access controls on the
     loopback interface.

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
/-- Trusted local consent action, keyed to the PS pending record. First decision wins. -/
def PersonServer.decide (ps : PersonServer f p) (now : Time) (pending : Name)
    (decision : Decision) : PersonServer f p :=
  let live := ps.tick now
  match live.approvals.find (fun row => row.pending == pending) with
  | some a =>
    if a.status.isSome then live
    else {live with approvals :=
      live.approvals.change (fun row => row.pending == pending) {a with status := some decision}}
  | none => live

/-- The ordinary transition is the interpretation with erased scan charges. -/
theorem credential_unmetered (p : Profile) (api : Interface f) (r : Resource f p)
    (now : Time) (req : Request f) (token : Jwt f) :
    validateResourceCredentialScanning p api r now req token =
      validateResourceCredential p api r now req token := rfl

theorem subject_unmetered (r : Resource f p) (identity : Identity) :
    rememberSubjectScanning r identity = rememberSubject r identity := rfl

theorem consume_unmetered (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (envelope : f.Jose) (job : Job f) (retry : Option (Call f)) :
    consumeScanning p api r s a envelope job retry = consume p api r s a envelope job retry := rfl

theorem complete_unmetered (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (envelope : f.Jose) (g : Grant) (job : Job f) (retry : Option (Call f)) :
    completeScanning p api r s a envelope g job retry = complete p api r s a envelope g job retry := rfl

theorem agent_credential_unmetered (p : Profile) (api : Interface f) (ps : PersonServer f p)
    (now : Time) (req : Request f) (bodyCoverage : BodyCoverage) :
    validatePersonServerAgentScanning p api ps now req bodyCoverage =
      validatePersonServerAgent p api ps now req bodyCoverage := rfl

theorem revocation_unmetered (p : Profile) (api : Interface f) (rows : Table Revoked p.limits.entries)
    (now : Time) (req : Request f) (notice : Revocation) (target : Target)
    (issuer : Name) (metadata : Metadata) :
    recordRevocationScanning p api rows now req notice target issuer metadata =
      recordRevocation p api rows now req notice target issuer metadata := rfl

theorem person_revocation_unmetered (p : Profile) (api : Interface f) (ps : PersonServer f p)
    (now : Time) (req : Request f) (notice : Revocation) :
    receivePersonServerRevocationScanning p api ps now req notice =
      receivePersonServerRevocation p api ps now req notice := rfl

theorem grant_unmetered (p : Profile) (api : Interface f) (reference : R3Ref) (d : Document f) :
    makeGrantScanning p api reference d = makeGrant p api reference d := rfl

theorem context_unmetered (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (issue : Issue f) :
    issueContextScanning p api ps s req issue = issueContext p api ps s req issue := rfl

theorem issue_unmetered (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (issue : Issue f) :
    personIssueScanning p api ps s req issue = personIssue p api ps s req issue := rfl

theorem poll_unmetered (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (pending : Name) :
    pollApprovalScanning p api ps s req pending = pollApproval p api ps s req pending := rfl

end AAuth

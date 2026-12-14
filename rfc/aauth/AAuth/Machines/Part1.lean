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


end AAuth

module

public import AAuth.Machines.Part1

@[expose] public section

namespace AAuth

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


end AAuth

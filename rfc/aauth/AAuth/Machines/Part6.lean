module

public import AAuth.Machines.Part5

@[expose] public section

namespace AAuth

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


end AAuth

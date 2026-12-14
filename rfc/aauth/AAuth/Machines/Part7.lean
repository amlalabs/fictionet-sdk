module

public import AAuth.Machines.Part6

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


end AAuth

module

public import AAuth.Machines.Part8

@[expose] public section

namespace AAuth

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

module

public import AAuth.Identifiers

@[expose] public section

/-! draft-hardt-oauth-aauth-protocol-11: the exchanges outside the modeled
three-party PS exchange: the resource-managed session
token (§§6.2, 6.3), clarification chat (§7.5), the permission and audit
endpoints (§§7.7, 7.8), missions (§8), access server federation (§9),
delegation (§10), metadata documents (§11.2) and JWKS caching (§11.4). Each
rule is a predicate over the messages or records a party sends or keeps. -/

namespace AAuth.Branches

open Identifiers

/-! ## Session tokens (§6.3) -/

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 6.3:
  6.3.  AAuth-Access Response Header

     The AAuth-Access response header carries a *session token* from a
     resource to an agent.  The token is opaque to the agent: the resource
     wraps its own authorization state, which MAY be an existing OAuth
     access token or other credential.  It is the one AAuth credential a
     resource issues for its own consumption.  The agent returns it in the
     Authorization header on subsequent requests:

     GET /api/data HTTP/1.1
     Host: resource.example
     Authorization: AAuth wrapped-session-token-value
     Signature-Input: sig=("@method" "@authority" "@path" \
         "authorization" "signature-key");created=1730217600
     Signature: sig=:...signature bytes...:
     Signature-Key: sig=jwt;jwt="eyJhbGc..."

     The agent MUST include authorization in the covered components of its
     HTTP signature.  The token MUST NOT be usable as a standalone bearer
     token: the resource wraps its state so that the value is meaningless
     without a valid signature from the agent.

     A resource MAY return a new AAuth-Access header on any response,
     replacing the current session token.  When the agent receives a new
     value, it MUST use it on subsequent requests.  This is the refresh
     mechanism; there is no separate refresh flow.

     The AAuth-Access value, and the credential carried in Authorization:
     AAuth, is a token68 ([RFC9110], Section 11.2).  Recipients MUST
     reject empty values, values containing embedded whitespace or control
     characters, and responses carrying more than one credential.
-/
/-- §6.3: "Recipients MUST reject empty values, values containing embedded
whitespace or control characters, and responses carrying more than one
credential." -/
def AccessHeaderAcceptable (values : List (List Char)) : Prop :=
  ∃ v, values = [v] ∧ v ≠ [] ∧ ∀ c ∈ v, c.toNat > 32 ∧ c.toNat ≠ 127

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 6.3:
  6.3.  AAuth-Access Response Header

     The AAuth-Access response header carries a *session token* from a
     resource to an agent.  The token is opaque to the agent: the resource
     wraps its own authorization state, which MAY be an existing OAuth
     access token or other credential.  It is the one AAuth credential a
     resource issues for its own consumption.  The agent returns it in the
     Authorization header on subsequent requests:

     GET /api/data HTTP/1.1
     Host: resource.example
     Authorization: AAuth wrapped-session-token-value
     Signature-Input: sig=("@method" "@authority" "@path" \
         "authorization" "signature-key");created=1730217600
     Signature: sig=:...signature bytes...:
     Signature-Key: sig=jwt;jwt="eyJhbGc..."

     The agent MUST include authorization in the covered components of its
     HTTP signature.  The token MUST NOT be usable as a standalone bearer
     token: the resource wraps its state so that the value is meaningless
     without a valid signature from the agent.

     A resource MAY return a new AAuth-Access header on any response,
     replacing the current session token.  When the agent receives a new
     value, it MUST use it on subsequent requests.  This is the refresh
     mechanism; there is no separate refresh flow.

     The AAuth-Access value, and the credential carried in Authorization:
     AAuth, is a token68 ([RFC9110], Section 11.2).  Recipients MUST
     reject empty values, values containing embedded whitespace or control
     characters, and responses carrying more than one credential.
-/
/-- §6.3: "The agent MUST include authorization in the covered components of
its HTTP signature" when it presents the session token, and "When the agent
receives a new value, it MUST use it on subsequent requests." -/
def SessionUseOk (covered : List (List Char)) (latest used : List Char) : Prop :=
  "authorization".toList ∈ covered ∧ used = latest

/-! ## Clarification chat (§7.5) -/

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.5.2:
  7.5.2.  Agent Response to Clarification

     The agent MUST respond to a clarification with one of:

     1.  *Clarification response*: POST an action of
         clarification_response to the pending URL.
     2.  *Updated request*: POST an action of updated_request with a new
         resource_token to the pending URL.
     3.  *Cancel request*: DELETE the pending URL.

     A POST body MUST include an action member.  A server MUST reject a
     POST with a missing or unrecognized action with 400 Bad Request.
-/
/-- The agent's answers to a clarification (§7.5.2). -/
inductive ClarificationAction where
  | clarificationResponse
  | updatedRequest
  | cancel
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.5.2:
  7.5.2.  Agent Response to Clarification

     The agent MUST respond to a clarification with one of:

     1.  *Clarification response*: POST an action of
         clarification_response to the pending URL.
     2.  *Updated request*: POST an action of updated_request with a new
         resource_token to the pending URL.
     3.  *Cancel request*: DELETE the pending URL.

     A POST body MUST include an action member.  A server MUST reject a
     POST with a missing or unrecognized action with 400 Bad Request.
-/
def ClarificationAction.ofText : List Char → Option ClarificationAction
  | ['c','l','a','r','i','f','i','c','a','t','i','o','n','_','r','e','s','p','o','n','s','e'] =>
    some .clarificationResponse
  | ['u','p','d','a','t','e','d','_','r','e','q','u','e','s','t'] => some .updatedRequest
  | _ => none

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.5.1:
  7.5.1.  Clarification Required

     A server MUST use requirement=clarification with a 202 Accepted
     response when it needs the recipient to answer a question before
     proceeding.  The body MUST include a clarification field containing
     the question and MAY include timeout and options.

     HTTP/1.1 202 Accepted
     Location: /pending/abc123
     Retry-After: 0
     Cache-Control: no-store
     AAuth-Requirement: requirement=clarification
     Content-Type: application/json

     {
       "status": "pending",
       "clarification": "Why do you need write access to my calendar?",
       "timeout": 120
     }

     Body fields:

     *  clarification (REQUIRED): A Markdown string containing the
        question.
     *  timeout (OPTIONAL): Seconds until the server times out the
        request.  The recipient MUST respond before this deadline.
     *  options (OPTIONAL): An array of string values when the question
        has discrete choices.

     The recipient MUST respond with one of the actions in Section 7.5.2.
     This requirement is used by PSes (delivering user questions to
     agents) and by ASes (requesting clarification from PSes).
-/
/-- §7.5.1: "A server MUST use requirement=clarification with a 202 Accepted
response when it needs the recipient to answer a question before
proceeding. The body MUST include a clarification field". -/
def ClarificationRequestOk (status : Nat) (requirement : Option (List Char))
    (clarification : Option (List Char)) : Prop :=
  status = 202 ∧ requirement = some "clarification".toList ∧ clarification.isSome

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.5.2:
  7.5.2.  Agent Response to Clarification

     The agent MUST respond to a clarification with one of:

     1.  *Clarification response*: POST an action of
         clarification_response to the pending URL.
     2.  *Updated request*: POST an action of updated_request with a new
         resource_token to the pending URL.
     3.  *Cancel request*: DELETE the pending URL.

     A POST body MUST include an action member.  A server MUST reject a
     POST with a missing or unrecognized action with 400 Bad Request.
-/
/-- §7.5.2: "A POST body MUST include an action member. A server MUST reject
a POST with a missing or unrecognized action with 400 Bad Request." The
response status for a POST's `action` member. -/
def ClarificationPostOk (action : Option (List Char)) (status : Nat) : Prop :=
  (match action with
    | none => True
    | some a => (ClarificationAction.ofText a).isNone) → status = 400

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.5.2.2:
  7.5.2.2.  Updated Request

     The agent MAY obtain a new resource token from the resource, for
     example with reduced scope, and POST it to the pending URL together
     with the presented_token it used at the resource to obtain it:

     {
       "action": "updated_request",
       "resource_token": "eyJ...",
       "presented_token": "eyJ...",
       "justification": "I've reduced my request to read-only access."
     }

     presented_token is REQUIRED.  The PS verifies the pair per
     Section 6.7.2, including step 3, before replacing the pending
     request, with the errors of that section.  The new resource token
     MUST have the same iss, ps, sub, agent_jkt, mission_s256, and tenant
     as the original; its presented_jti MAY differ, and MUST equal the jti
     of the presented_token sent with it.  The PS presents the updated
     request to the user.  A PS answering an AS clarification with
     updated_request sends the same body to the AS pending URL, and the AS
     verifies the pair the same way Section 9.1.1.  A justification is
     OPTIONAL but RECOMMENDED.
-/
/-- The bound members of a resource token (§7.5.2.2). -/
structure Binding where
  iss : Nat
  ps : Nat
  sub : Nat
  agentJkt : Nat
  missionS256 : Option Nat
  tenant : Option Nat
  deriving DecidableEq

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.5.2.2:
  7.5.2.2.  Updated Request

     The agent MAY obtain a new resource token from the resource, for
     example with reduced scope, and POST it to the pending URL together
     with the presented_token it used at the resource to obtain it:

     {
       "action": "updated_request",
       "resource_token": "eyJ...",
       "presented_token": "eyJ...",
       "justification": "I've reduced my request to read-only access."
     }

     presented_token is REQUIRED.  The PS verifies the pair per
     Section 6.7.2, including step 3, before replacing the pending
     request, with the errors of that section.  The new resource token
     MUST have the same iss, ps, sub, agent_jkt, mission_s256, and tenant
     as the original; its presented_jti MAY differ, and MUST equal the jti
     of the presented_token sent with it.  The PS presents the updated
     request to the user.  A PS answering an AS clarification with
     updated_request sends the same body to the AS pending URL, and the AS
     verifies the pair the same way Section 9.1.1.  A justification is
     OPTIONAL but RECOMMENDED.
-/
/-- §7.5.2.2: "The new resource token MUST have the same iss, ps, sub,
agent_jkt, mission_s256, and tenant as the original; its presented_jti MAY
differ, and MUST equal the jti of the presented_token sent with it." -/
def UpdatedRequestOk (original updated : Binding) (presentedJti sentJti : Nat) : Prop :=
  original = updated ∧ presentedJti = sentJti

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.5.3:
  7.5.3.  Clarification Limits

     PSes MUST enforce a maximum number of clarification rounds; five is
     RECOMMENDED.  Clarification responses are untrusted input and MUST be
     sanitized before display Section 13.3.
-/
/-- §7.5.3: "PSes MUST enforce a maximum number of clarification rounds; five
is RECOMMENDED." -/
def clarificationRoundsRecommended : Nat := 5

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.5.3:
  7.5.3.  Clarification Limits

     PSes MUST enforce a maximum number of clarification rounds; five is
     RECOMMENDED.  Clarification responses are untrusted input and MUST be
     sanitized before display Section 13.3.
-/
def ClarificationRoundsOk (limit rounds : Nat) : Prop := rounds ≤ limit

/-! ## Permission and audit endpoints (§§7.7, 7.8) -/

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.7.2:
  7.7.2.  Permission Response

     If the PS can decide immediately, it returns 200 OK:

     HTTP/1.1 200 OK
     Content-Type: application/json

     {
       "permission": "granted"
     }

     The permission field is one of:

     *  granted: The agent MAY proceed with the action.
     *  denied: The agent MUST NOT proceed.  The response MAY include a
        reason field with a Markdown string.

     If the PS requires user input, it returns a deferred response
     Section 11.8 and the agent polls until a final response.  If the
     mission is no longer active, the PS returns a mission status error
     Section 8.8.  The PS SHOULD record all permission requests and
     responses; within a mission it records them in the mission log.
-/
/-- §7.7.2: the PS grants or denies; on a denial "The agent MUST NOT
proceed." -/
inductive Permission where
  | granted
  | denied
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.7.2:
  7.7.2.  Permission Response

     If the PS can decide immediately, it returns 200 OK:

     HTTP/1.1 200 OK
     Content-Type: application/json

     {
       "permission": "granted"
     }

     The permission field is one of:

     *  granted: The agent MAY proceed with the action.
     *  denied: The agent MUST NOT proceed.  The response MAY include a
        reason field with a Markdown string.

     If the PS requires user input, it returns a deferred response
     Section 11.8 and the agent polls until a final response.  If the
     mission is no longer active, the PS returns a mission status error
     Section 8.8.  The PS SHOULD record all permission requests and
     responses; within a mission it records them in the mission log.
-/
def ProceedOk (answer : Permission) (proceeded : Bool) : Prop :=
  answer = .denied → proceeded = false

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.6.1:
  7.6.1.  Interaction Request

     The agent MUST make a signed POST to the PS's interaction_endpoint
     with an HTTP Sig Section 11.3, presenting its agent token via the
     Signature-Key header.

     *Request parameters:*

     *  type (REQUIRED): One of interaction, payment, or question.
     *  description (OPTIONAL): A Markdown string providing context for
        the user.
     *  url (OPTIONAL): The interaction URL to relay to the user
        (interaction and payment types).
     *  code (OPTIONAL): The interaction code associated with the URL.
     *  max_wait (OPTIONAL): Maximum seconds the PS SHOULD hold the
        relay's deferred response before resolving it (interaction and
        payment types).  When the interaction URL is resource-hosted, the
        PS resolves once the user has engaged or this window elapses,
        whichever comes first Section 7.6.2.  Absent max_wait, the PS
        resolves when the user has engaged or it can make no further
        progress.
     *  question (OPTIONAL): A Markdown string containing a question for
        the user (question type).
     *  mission_s256 (OPTIONAL): The mission this request belongs to.

     POST /interaction HTTP/1.1
     Host: ps.example
     Content-Type: application/json
     Signature-Key: sig=jwt;jwt="eyJhbGc..."

     {
       "type": "interaction",
       "description": "The booking service needs you to confirm payment",
       "url": "https://booking.example/confirm",
       "code": "X7K2-M9P4",
       "mission_s256": "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk"
     }

draft-hardt-oauth-aauth-protocol-11 7.7.1:
  7.7.1.  Permission Request

     The agent MUST make a signed POST to the PS's permission_endpoint
     with an HTTP Sig Section 11.3, presenting its agent token via the
     Signature-Key header.

     *Request parameters:*

     *  action (REQUIRED): A string identifying the action the agent wants
        to perform (e.g., a tool name).
     *  description (OPTIONAL): A Markdown string describing what the
        action will do and why.

     *  parameters (OPTIONAL): A JSON object containing the parameters the
        agent intends to pass to the action.
     *  mission_s256 (OPTIONAL): The mission this request belongs to.
        When present, the PS evaluates the request against the mission and
        its log.

     POST /permission HTTP/1.1
     Host: ps.example
     Content-Type: application/json
     Signature-Key: sig=jwt;jwt="eyJhbGc..."

     {
       "action": "SendEmail",
       "description": "Send the proposed itinerary to the user",
       "parameters": {
         "to": "user@example.com",
         "subject": "Japan trip itinerary"
       },
       "mission_s256": "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk"
     }

draft-hardt-oauth-aauth-protocol-11 7.8.1:
  7.8.1.  Audit Request

     The agent MUST make a signed POST to the PS's audit_endpoint with an
     HTTP Sig Section 11.3, presenting its agent token via the Signature-
     Key header.

     *Request parameters:*

     *  mission_s256 (REQUIRED): The mission this record belongs to.
     *  action (REQUIRED): A string identifying the action that was
        performed.
     *  description (OPTIONAL): A Markdown string describing what was done
        and the outcome.
     *  parameters (OPTIONAL): A JSON object containing the parameters
        that were used.
     *  result (OPTIONAL): A JSON object containing the result or outcome
        of the action.

     POST /audit HTTP/1.1
     Host: ps.example
     Content-Type: application/json
     Signature-Key: sig=jwt;jwt="eyJhbGc..."

     {
       "mission_s256": "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk",
       "action": "WebSearch",
       "description": "Searched for flights to Tokyo in May",
       "parameters": {
         "query": "flights to Tokyo May 2026"
       },
       "result": {
         "status": "completed",
         "summary": "Found 12 flight options"
       }
     }
-/
/-- §§7.6.1, 7.7.1, 7.8.1: the agent "MUST make a signed POST" to the
endpoint "presenting its agent token via the Signature-Key header", with the
REQUIRED parameters (`action` for a permission request; `mission_s256` and
`action` for an audit record). -/
def EndpointRequestOk (signedWithAgentToken : Prop) (required present : List (List Char)) : Prop :=
  signedWithAgentToken ∧ ∀ r ∈ required, r ∈ present

/-! ## Missions (§8) -/

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 8.6:
  8.6.  Mission Management

     A mission has one of two states:

     *  *active*: The mission is in progress.  The agent can make requests
        against it.
     *  *terminated*: The mission is permanently ended.  The PS MUST
        reject requests with mission_terminated.

     A terminated mission MUST NOT return to active.  A caller that needs
     to continue the work proposes a new mission.

     The PS records why a mission terminated, alongside the mission rather
     than inside the immutable blob.  This document defines the following
     reasons; the list is open, and a recipient that does not recognize a
     reason MUST retain the terminated state and treat the reason as an
     opaque audit value.

      +================+===============================================+
      | Reason         | Meaning                                       |
      +================+===============================================+
      | completed      | The person accepted the agent's completion    |
      |                | proposal Section 8.5                          |
      +----------------+-----------------------------------------------+
      | revoked        | The person, the owning agent, or an           |
      |                | authorized administrator withdrew the mission |
      +----------------+-----------------------------------------------+
      | expired        | The mission reached its expires_at            |
      |                | Section 8.2                                   |
      +----------------+-----------------------------------------------+
      | superseded     | The mission was replaced by another approved  |
      |                | mission                                       |
      +----------------+-----------------------------------------------+
      | administrative | An authorized administrator ended the mission |
      |                | under local policy                            |
      +----------------+-----------------------------------------------+

                                   Table 9

     A termination reason MUST NOT be exposed as a mission state or used
     to permit a later transition.

     Reading a mission's status, terminating one, and querying delegation
     are operations for parties other than the owning agent, and belong at
     the mission_control_endpoint Section 11.2.2.  They will be defined in
     a companion specification, along with the administrative principals
     that invoke them.
-/
/-- A mission's state at the PS (§8.6). -/
inductive MissionState where
  | active
  | terminated (reason : List Char)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 8.2.1:
  8.2.1.  Mission Identifier

     s256 identifies the mission everywhere it appears — as the
     mission_s256 claim of person, resource, and auth tokens, and as the
     mission_s256 parameter of PS requests.  The PS that approved the
     mission is named beside it: by the iss of a person token, the ps
     claim of a resource or auth token, and the PS a request is made to.
     The pair is the mission's identity; the blob carries no approver
     member, since the approver is always the PS.

     It is a hash rather than an opaque identifier so that it is provable.
     An opaque identifier would name the mission but leave the PS free to
     attach it to any text afterwards.  A digest binds every token
     carrying mission_s256 to one specific mission, so the mission in the
     PS's log and the mission those tokens authorized are demonstrably the
     same.  Verification is available to the agent at approval and to
     anyone holding the blob later.

     The PS MUST compute s256 over the exact bytes it persists as the
     mission blob, MUST return those same bytes as mission, and MUST serve
     them wherever it later exposes the mission for audit.

     The approved description MAY differ from the proposal — the PS or
     user may refine, constrain, or expand the mission during review.  The
     approved tools MAY be a subset of the proposed tools.  The agent uses
     s256 as mission_s256 when requesting further person tokens
     Section 7.1.
-/
/-- §8.2.1: "The PS MUST compute s256 over the exact bytes it persists as the
mission blob, MUST return those same bytes as mission, and MUST serve them
wherever it later exposes the mission for audit." -/
def MissionIdentifierOk (hash : List UInt8 → List Char) (persisted returned served : List UInt8)
    (s256 : List Char) : Prop :=
  s256 = hash persisted ∧ returned = persisted ∧ served = persisted

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 8.2:
  8.2.  Mission Approval

     When the PS approves the mission, it returns the approved mission —
     the *mission blob* — together with the mission's s256 and a person
     token for each approved resource:

     HTTP/1.1 200 OK
     Content-Type: application/json

     {
       "s256": "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk",
       "mission": "eyJhZ2VudCI6ImFhdXRoOmFzc2lzdGFudEBhZ2VudC5leGFtcGxlIiwiYXBwcm92...",
       "capabilities": [
         "interaction",
         "payment"
       ],
       "person_tokens": {
         "https://flights.example": "eyJhbGc...",
         "https://hotels.example": "eyJhbGc..."
       }
     }

     The mission member decodes to the mission blob:

     {
       "agent": "aauth:assistant@agent.example",
       "approved_at": "2026-04-07T14:30:00Z",
       "expires_at": "2026-05-07T14:30:00Z",
       "description": "# Plan Japan Vacation\n\n
         Plan and book a trip to Japan next month
         for 2 adults. Budget around $5k.
         Propose an itinerary before booking.",
       "approved_tools": [
         {
           "name": "WebSearch",
           "description": "Search the web"
         },
         {
           "name": "Read",
           "description": "Read files and web pages"
         }
       ],
       "approved_resources": [
         "https://flights.example",
         "https://hotels.example"
       ]
     }

     Response members:

     *  s256 (REQUIRED): The mission identifier — the unpadded base64url
        encoding of the SHA-256 digest of the bytes mission decodes to.

     *  mission (REQUIRED): The mission blob, base64url-encoded without
        padding.  An agent SHOULD verify s256 against the decoded bytes
        before first use of the mission, and MAY skip verification where
        it trusts the PS unconditionally.
     *  capabilities (OPTIONAL): Array of capability strings (e.g.,
        interaction, payment) that the PS can provide on behalf of the
        person for this session.  The PS determines these based on whether
        it can currently reach the person — for example, via push
        notification, email, or an active session.  The agent unions them
        with its own when constructing the AAuth-Capabilities request
        header Section 11.7.  They describe this moment rather than a term
        of the mission, and are neither part of the blob nor covered by
        the digest.
     *  person_tokens (OPTIONAL): An object mapping resource identifiers
        to person tokens Section 7.1.1, each carrying mission_s256 set to
        s256.  Present when the proposal named resources.  A PS MAY omit a
        resource it declines to issue for; the agent MAY request one for
        it later and be refused individually.  Each token carries its own
        exp, so no separate expiry is returned.

     The mission blob MUST include:

     *  agent: The agent identifier (aauth:local@domain).
     *  approved_at: ISO 8601 timestamp of when the mission was approved.
        Ensures the s256 is globally unique.
     *  description: Markdown string describing the approved mission
        scope.

     The mission blob MAY include:

     *  expires_at: ISO 8601 timestamp after which the PS treats the
        mission as terminated.  When absent, the mission runs until it is
        completed or revoked.  Every PS decision path that acts on a
        mission MUST compare the current time to expires_at and MUST treat
        a mission past it as terminated Section 8.8.  The PS caps the
        person tokens and auth tokens it issues at expires_at
        Section 7.1.2 and Section 9.4.1, and the presented token carries
        that bound to an AS Section 9.1.1; a resource token's lifetime is
        independent of it Section 6.7.1.
     *  approved_tools: Array of tool objects (each with name and
        description) that the agent may use without per-call permission at
        the PS's permission endpoint Section 7.7.  Nothing in the protocol
        enforces this list; see Appendix C.1.10.
     *  approved_resources: Array of resource identifiers the person
        approved for this mission, drawn from the resources the proposal
        named.  It records which resources were pre-approved, so an audit
        of the mission shows what the person agreed to before the agent
        began.  It is not a limit: the agent MAY obtain person tokens for

        other resources during the mission, subject to the PS's policy,
        and those accesses appear in the mission log rather than in the
        blob.

     The member lists above are a floor, not a closed set.  A PS MAY
     include additional members, and a companion specification MAY define
     them; a reader MUST ignore members it does not recognize
     Section 11.7.  Because s256 covers the bytes the PS persists, a blob
     carrying an additional member has a different identifier from one
     without — which is correct, since they are different missions.
     Member names in the mission blob are governed by this specification;
     a companion specification defining one SHOULD coordinate the name to
     avoid collision.
-/
/-- §8.2: "Every PS decision path that acts on a mission MUST compare the
current time to expires_at and MUST treat a mission past it as terminated
Section 8.8." -/
def effectiveState (now expiresAt : Nat) (state : MissionState) : MissionState :=
  if expiresAt < now then
    match state with
    | .active => .terminated "expired".toList
    | t => t
  else state

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 8.6:
  8.6.  Mission Management

     A mission has one of two states:

     *  *active*: The mission is in progress.  The agent can make requests
        against it.
     *  *terminated*: The mission is permanently ended.  The PS MUST
        reject requests with mission_terminated.

     A terminated mission MUST NOT return to active.  A caller that needs
     to continue the work proposes a new mission.

     The PS records why a mission terminated, alongside the mission rather
     than inside the immutable blob.  This document defines the following
     reasons; the list is open, and a recipient that does not recognize a
     reason MUST retain the terminated state and treat the reason as an
     opaque audit value.

      +================+===============================================+
      | Reason         | Meaning                                       |
      +================+===============================================+
      | completed      | The person accepted the agent's completion    |
      |                | proposal Section 8.5                          |
      +----------------+-----------------------------------------------+
      | revoked        | The person, the owning agent, or an           |
      |                | authorized administrator withdrew the mission |
      +----------------+-----------------------------------------------+
      | expired        | The mission reached its expires_at            |
      |                | Section 8.2                                   |
      +----------------+-----------------------------------------------+
      | superseded     | The mission was replaced by another approved  |
      |                | mission                                       |
      +----------------+-----------------------------------------------+
      | administrative | An authorized administrator ended the mission |
      |                | under local policy                            |
      +----------------+-----------------------------------------------+

                                   Table 9

     A termination reason MUST NOT be exposed as a mission state or used
     to permit a later transition.

     Reading a mission's status, terminating one, and querying delegation
     are operations for parties other than the owning agent, and belong at
     the mission_control_endpoint Section 11.2.2.  They will be defined in
     a companion specification, along with the administrative principals
     that invoke them.
-/
/-- §8.6: "A terminated mission MUST NOT return to active." Successive states,
oldest first. -/
def StatesOk : List MissionState → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => (a ≠ .active → b ≠ .active) ∧ StatesOk (b :: rest)


end AAuth.Branches

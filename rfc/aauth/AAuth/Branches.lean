module

public import AAuth.Identifiers

@[expose] public section

/-! draft-hardt-oauth-aauth-protocol-11: the exchanges outside the modeled
three-party PS exchange (audit finding U18): the resource-managed session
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

draft-hardt-oauth-aauth-protocol-11 8.8:
  8.8.  Mission Status Errors

     When an agent makes a request to any PS endpoint with a mission_s256
     parameter referencing a mission that is no longer active, the PS MUST
     return an error:

     HTTP/1.1 403 Forbidden
     Content-Type: application/problem+json

     {
       "error": "mission_terminated",
       "mission_status": "terminated",
       "termination_reason": "expired"
     }

       +====================+============+=============================+
       | Error              | Mission    | Meaning                     |
       |                    | Status     |                             |
       +====================+============+=============================+
       | mission_terminated | terminated | The mission is permanently  |
       |                    |            | ended.  The agent MUST stop |
       |                    |            | acting on this mission.     |
       +--------------------+------------+-----------------------------+

                                    Table 11

     termination_reason is OPTIONAL and carries a value from Section 8.6.
     It is one error rather than one per reason because the reason set is
     open: an agent keys its behaviour on mission_terminated and reads the
     reason for context — expired invites proposing a new mission, revoked
     does not.
-/
/-- §§8.6, 8.8: requests on a mission that is not active are rejected with
`mission_terminated`; "The agent MUST stop acting on this mission." -/
def MissionRequestOk (state : MissionState) (accepted : Bool) : Prop :=
  state ≠ .active → accepted = false

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 8.4:
  8.4.  Mission Update

     Work changes.  When what the agent is doing no longer matches the
     description the person approved, it records the change rather than
     proceeding silently:

     POST /mission/dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk HTTP/1.1
     Host: ps.example
     Content-Type: application/json
     Signature-Key: sig=jwt;jwt="eyJhbGc..."

     {
       "action": "update",
       "description": "# Hotel unavailable\n\n
         The hotel in the itinerary has no availability.
         Proposing a comparable property two blocks away
         at a similar rate."
     }

     *  action (REQUIRED): update.
     *  description (REQUIRED): A Markdown string describing what changed.

     The PS MAY accept the update on its own, or return a 202 Accepted
     deferred response while the person reviews it.  On acceptance it
     appends the update to the mission log and returns its s256 — the
     unpadded base64url SHA-256 digest of the update's bytes as the PS
     persists them — so the sequence of accepted updates is verifiable,
     not merely stored:

     {
       "s256": "Q2h1Y2sgSW50ZWdyaXR5IENoZWNr..."
     }

     An update does not change the mission.  The blob is immutable,
     mission_s256 is unchanged, and every token carrying it remains valid
     — which is the point: the agent keeps working while the record
     catches up.

     What the update changes is the context the PS evaluates against.
     From acceptance onward, the mission's meaning is the approved blob
     *plus its accepted updates*, and a party auditing the mission MUST
     read both.  The blob alone records what the person approved at the
     outset, not what they approved in total.

     An update may narrow or broaden the work.  Both require the person's
     acceptance when the PS decides the change warrants it, and the PS
     applies the same judgment to an update that it applied to the
     proposal.  When the work has changed enough that the original
     description no longer describes it, that is a new mission rather than
     an update, and the old one is terminated as superseded Section 8.6.
-/
/-- §8.4: "From acceptance onward, the mission's meaning is the approved blob
plus its accepted updates, and a party auditing the mission MUST read both." -/
def AuditReadsOk (approved : List UInt8) (accepted read : List (List UInt8)) : Prop :=
  approved ∈ read ∧ ∀ u ∈ accepted, u ∈ read

/-! ## Access server federation (§9) -/

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 9.1.1:
  9.1.1.  PS-to-AS Token Request

     The PS MUST make a signed POST to the AS's auth_token_endpoint.  The
     PS authenticates via an HTTP Sig Section 11.3.

     *Request parameters:*

     *  resource_token (REQUIRED): The resource token issued by the
        resource.
     *  agent_token (REQUIRED): The agent's agent token.  For a parent-
        mediated sub-agent authorization, this is the parent (top-level)
        agent's token.
     *  presented_token (REQUIRED): The token named by the resource
        token's presented_jti, passed through from the agent's token
        request Section 7.2.  A person token carries the identity the
        resource saw — sub, tenant, and mission_s256 when present — under
        the PS's signature; an auth token carries it under the signature
        of the server that issued it, which on a step-up in four-party is
        this AS.  Its exp bounds the auth token the AS issues
        Section 9.4.1.  A PS MUST NOT present an expired token; it rejects
        the agent's token request with expired_presented_token
        Section 11.9.3, and the agent obtains a fresh person token and a
        fresh resource token.
     *  subagent_token (OPTIONAL): A sub-agent's agent token, present when
        the PS federates a parent-mediated sub-agent authorization
        Section 10.2.  When present, the AS binds the issued auth token to
        the sub-agent, verifying resource_token's agent_jkt against the
        subagent_token's cnf.jwk.
     *  upstream_token (OPTIONAL): The upstream_token of the agent's token
        request, passed through Section 10.1.1.  The AS MUST verify it per
        Section 9.4.5. agent_token is then the intermediary's agent token.

     The resource token carries the person's identity as ps and sub
     Section 6.7.1, and the presented token carries the same identity
     under its issuer's signature, so the AS needs no separate identity
     parameter and requirement=claims Section 9.2 is reserved for claims
     beyond it.

     The AS MUST verify presented_token against the resource token per
     step 3 of Section 6.7.2, which is the same check the PS made.  A
     person token's iss and an auth token's ps MUST be the PS that signed
     this request.  The errors are those of that step:
     invalid_presented_token, expired_presented_token, and
     invalid_resource_token for a mismatch.

     agent_token remains REQUIRED even though the resource never sees an
     agent identifier.  A resource deploys an AS because it wants policy
     evaluated, and an agent token MAY carry claims bearing on that
     decision — software attestation, platform integrity, secure enclave
     status, workload identity Section 5.3.1.  The resource enforces; the
     AS evaluates; posture goes to the evaluator.

     *Example request:*

     POST /token HTTP/1.1
     Host: as.resource.example
     Content-Type: application/json
     Signature-Key: sig=jwks_uri;id="https://ps.example";
         dwk="aauth-person.json";kid="key-1"

     {
       "resource_token": "eyJhbGc...",
       "agent_token": "eyJhbGc...",
       "presented_token": "eyJhbGc..."
     }
-/
/-- §9.1.1: the PS-to-AS token request carries `resource_token`,
`agent_token` and `presented_token` (all REQUIRED), as a signed POST, and "A
PS MUST NOT present an expired token". -/
structure AsTokenRequest where
  resourceToken : Bool
  agentToken : Bool
  presentedToken : Bool
  presentedExp : Nat

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 9.1.1:
  9.1.1.  PS-to-AS Token Request

     The PS MUST make a signed POST to the AS's auth_token_endpoint.  The
     PS authenticates via an HTTP Sig Section 11.3.

     *Request parameters:*

     *  resource_token (REQUIRED): The resource token issued by the
        resource.
     *  agent_token (REQUIRED): The agent's agent token.  For a parent-
        mediated sub-agent authorization, this is the parent (top-level)
        agent's token.
     *  presented_token (REQUIRED): The token named by the resource
        token's presented_jti, passed through from the agent's token
        request Section 7.2.  A person token carries the identity the
        resource saw — sub, tenant, and mission_s256 when present — under
        the PS's signature; an auth token carries it under the signature
        of the server that issued it, which on a step-up in four-party is
        this AS.  Its exp bounds the auth token the AS issues
        Section 9.4.1.  A PS MUST NOT present an expired token; it rejects
        the agent's token request with expired_presented_token
        Section 11.9.3, and the agent obtains a fresh person token and a
        fresh resource token.
     *  subagent_token (OPTIONAL): A sub-agent's agent token, present when
        the PS federates a parent-mediated sub-agent authorization
        Section 10.2.  When present, the AS binds the issued auth token to
        the sub-agent, verifying resource_token's agent_jkt against the
        subagent_token's cnf.jwk.
     *  upstream_token (OPTIONAL): The upstream_token of the agent's token
        request, passed through Section 10.1.1.  The AS MUST verify it per
        Section 9.4.5. agent_token is then the intermediary's agent token.

     The resource token carries the person's identity as ps and sub
     Section 6.7.1, and the presented token carries the same identity
     under its issuer's signature, so the AS needs no separate identity
     parameter and requirement=claims Section 9.2 is reserved for claims
     beyond it.

     The AS MUST verify presented_token against the resource token per
     step 3 of Section 6.7.2, which is the same check the PS made.  A
     person token's iss and an auth token's ps MUST be the PS that signed
     this request.  The errors are those of that step:
     invalid_presented_token, expired_presented_token, and
     invalid_resource_token for a mismatch.

     agent_token remains REQUIRED even though the resource never sees an
     agent identifier.  A resource deploys an AS because it wants policy
     evaluated, and an agent token MAY carry claims bearing on that
     decision — software attestation, platform integrity, secure enclave
     status, workload identity Section 5.3.1.  The resource enforces; the
     AS evaluates; posture goes to the evaluator.

     *Example request:*

     POST /token HTTP/1.1
     Host: as.resource.example
     Content-Type: application/json
     Signature-Key: sig=jwks_uri;id="https://ps.example";
         dwk="aauth-person.json";kid="key-1"

     {
       "resource_token": "eyJhbGc...",
       "agent_token": "eyJhbGc...",
       "presented_token": "eyJhbGc..."
     }
-/
def AsTokenRequestOk (now : Nat) (signedPost : Prop) (r : AsTokenRequest) : Prop :=
  signedPost ∧ r.resourceToken ∧ r.agentToken ∧ r.presentedToken ∧ now < r.presentedExp

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 9.1.1:
  9.1.1.  PS-to-AS Token Request

     The PS MUST make a signed POST to the AS's auth_token_endpoint.  The
     PS authenticates via an HTTP Sig Section 11.3.

     *Request parameters:*

     *  resource_token (REQUIRED): The resource token issued by the
        resource.
     *  agent_token (REQUIRED): The agent's agent token.  For a parent-
        mediated sub-agent authorization, this is the parent (top-level)
        agent's token.
     *  presented_token (REQUIRED): The token named by the resource
        token's presented_jti, passed through from the agent's token
        request Section 7.2.  A person token carries the identity the
        resource saw — sub, tenant, and mission_s256 when present — under
        the PS's signature; an auth token carries it under the signature
        of the server that issued it, which on a step-up in four-party is
        this AS.  Its exp bounds the auth token the AS issues
        Section 9.4.1.  A PS MUST NOT present an expired token; it rejects
        the agent's token request with expired_presented_token
        Section 11.9.3, and the agent obtains a fresh person token and a
        fresh resource token.
     *  subagent_token (OPTIONAL): A sub-agent's agent token, present when
        the PS federates a parent-mediated sub-agent authorization
        Section 10.2.  When present, the AS binds the issued auth token to
        the sub-agent, verifying resource_token's agent_jkt against the
        subagent_token's cnf.jwk.
     *  upstream_token (OPTIONAL): The upstream_token of the agent's token
        request, passed through Section 10.1.1.  The AS MUST verify it per
        Section 9.4.5. agent_token is then the intermediary's agent token.

     The resource token carries the person's identity as ps and sub
     Section 6.7.1, and the presented token carries the same identity
     under its issuer's signature, so the AS needs no separate identity
     parameter and requirement=claims Section 9.2 is reserved for claims
     beyond it.

     The AS MUST verify presented_token against the resource token per
     step 3 of Section 6.7.2, which is the same check the PS made.  A
     person token's iss and an auth token's ps MUST be the PS that signed
     this request.  The errors are those of that step:
     invalid_presented_token, expired_presented_token, and
     invalid_resource_token for a mismatch.

     agent_token remains REQUIRED even though the resource never sees an
     agent identifier.  A resource deploys an AS because it wants policy
     evaluated, and an agent token MAY carry claims bearing on that
     decision — software attestation, platform integrity, secure enclave
     status, workload identity Section 5.3.1.  The resource enforces; the
     AS evaluates; posture goes to the evaluator.

     *Example request:*

     POST /token HTTP/1.1
     Host: as.resource.example
     Content-Type: application/json
     Signature-Key: sig=jwks_uri;id="https://ps.example";
         dwk="aauth-person.json";kid="key-1"

     {
       "resource_token": "eyJhbGc...",
       "agent_token": "eyJhbGc...",
       "presented_token": "eyJhbGc..."
     }
-/
/-- §9.1.1: at the AS, "A person token's iss and an auth token's ps MUST be
the PS that signed this request." -/
def PresentedFromSigner (signer presentedPs : Nat) : Prop := presentedPs = signer

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 9.1.3:
  9.1.3.  Auth Token Delivery

     When the AS issues an auth token (200 response), the PS MUST verify
     the auth token before returning it to the agent:

     1.  Verify the auth token JWT signature using the AS's JWKS
         Section 11.4.
     2.  Verify iss matches the AS the PS sent the token request to.
     3.  Verify aud matches the resource identified by the resource
         token's iss.
     4.  Verify cnf.jwk matches the agent's signing key.
     5.  Verify sub matches the directed identifier the PS issues for this
         person at this resource.
     6.  Verify scope is consistent with what was requested — not broader
         than the scope in the resource token.
     7.  Verify exp does not exceed the exp of the presented_token the PS
         presented Section 9.1.1.

     After verification, the PS returns the auth token to the agent.  The
     agent presents the auth token to the resource via the Signature-Key
     header Section 9.4.2.  The resource verifies the auth token against
     the AS's JWKS Section 9.4.3.

     When the AS answers with a well-formed terminal error, the PS relays
     it: the response to the agent carries the AS's error value and status
     in the PS's own problem+json body Section 11.9.2, so that an AS

     denial and a federation failure are distinguishable.  When the PS
     cannot obtain a verifiable auth token at all — the AS is unreachable,
     times out, returns a malformed response, or returns an auth token
     that fails the verification above — the PS returns as_unreachable
     Section 11.9.3.  Either outcome reaches the agent on its pending
     request when the token request was deferred.

     The agent receives the auth token from its trusted PS, so signature
     verification is not strictly required.  However, agents SHOULD verify
     the auth token's signature to detect errors early.  Agents MUST
     verify that aud and cnf match their own values.
-/
/-- §9.1.3: "the PS MUST verify the auth token before returning it to the
agent"; "Agents MUST verify that aud and cnf match their own values." -/
def DeliveryOk (psVerified : Prop) (aud cnf ownAud ownKey : Nat) : Prop :=
  psVerified ∧ aud = ownAud ∧ cnf = ownKey

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 9.2:
  9.2.  Claims Required

     A server MUST use requirement=claims with a 202 Accepted response
     when it needs identity claims to process a request.  The response
     body MUST include a required_claims field containing an array of
     claim names.

     HTTP/1.1 202 Accepted
     Location: https://as.resource.example/token/pending/xyz
     Retry-After: 0
     Cache-Control: no-store
     AAuth-Requirement: requirement=claims
     Content-Type: application/json

     {
       "status": "pending",
       "required_claims": ["email", "tenant"]
     }

     The recipient MUST provide the requested claims by POSTing to the
     Location URL.  The person is already identified by the presented
     token Section 9.1.1: sub is a claim of every person token and auth
     token, never a requested one.  An AS MUST NOT request it, and a PS
     MUST NOT include it in the response.  The recipient MUST include an
     HTTP Sig Section 11.3 on the POST.  Claims not recognized by the
     recipient SHOULD be ignored.  This requirement is used by ASes to
     request identity claims from PSes during token issuance.
-/
/-- §9.2: "A server MUST use requirement=claims with a 202 Accepted response
when it needs identity claims to process a request. The response body MUST
include a required_claims field containing an array of claim names." -/
def ClaimsRequiredOk (status : Nat) (requirement : Option (List Char))
    (requiredClaims : Option (List (List Char))) : Prop :=
  status = 202 ∧ requirement = some "claims".toList ∧ requiredClaims.isSome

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
-/
/-- §9.4.1: auth tokens "MUST NOT have a lifetime exceeding 1 hour, MUST NOT
expire later than the agent token used to obtain them Section 7.9, and MUST
NOT expire later than the presented_token"; with `upstream_token` and with a
mission, not later than those either. -/
def AuthLifetimeOk (iat exp agentExp presentedExp : Nat) (upstreamExp missionExpires : Option Nat) :
    Prop :=
  exp ≤ iat + 3600 ∧ exp ≤ agentExp ∧ exp ≤ presentedExp ∧
    (∀ u, upstreamExp = some u → exp ≤ u) ∧ (∀ m, missionExpires = some m → exp ≤ m)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 9.4.5:
  9.4.5.  Upstream Token Verification

     An upstream_token is a person token or an auth token.  The recipient
     reads typ to tell which, and rejects any other typ with
     invalid_upstream_token.  Accepting a person token here does not stand
     it in for an auth token Section 13.11: the parameter is evidence of
     who the intermediary is acting for, and grants nothing by itself.

     The intermediary's agent token is the one that signed the request at
     the PS, presented in the Signature-Key header, and the agent_token
     parameter at the AS, where the PS signed the request Section 9.1.1.
     When the PS or AS receives an upstream_token parameter in a call
     chaining request:

     1.  Verify the upstream token per Person Token Verification
         Section 7.1.4 or Auth Token Verification Section 9.4.3, with
         these substitutions: aud MUST equal the intermediary's identifier
         rather than the verifier's own; cnf.jwk is the calling agent's
         key and is not compared with the key that signed this request,
         which is the intermediary's; and for an auth token the resource's
         record check on sub does not apply.  A token that fails is
         rejected with invalid_upstream_token, expired_upstream_token when
         only exp fails, or revoked_upstream_token when the recipient
         holds a revocation for it Section 11.12.
     2.  Verify the issuer.  At the PS: a person token's iss MUST be this
         PS; an auth token's ps MUST be this PS, and its iss MUST be this
         PS or an AS this PS presented a person token to for that token's
         aud and sub Section 9.1.1.  At the AS: a person token's iss, or
         an auth token's ps, MUST be the PS that signed the request.  The
         AS does not check an auth token's iss beyond verifying its
         signature; the PS has already done so.
     3.  Verify the upstream token's aud equals the iss of the
         intermediary's agent token.  The intermediary is its own agent
         provider Section 10.1.1.1, so this is the one comparison that
         ties the token the calling agent presented to the party now
         making the downstream request.  A mismatch is rejected with
         invalid_upstream_token.

     4.  At the PS, identify the calling agent from its own records: the
         agent it issued the upstream person token to, or the one it
         issued the person token to that the upstream auth token was
         obtained with.  If the PS has revoked that agent's agent token or
         its binding to the person Section 13.14, it MUST reject the
         request with revoked_upstream_token, whether or not it has
         revoked the upstream token itself.  A PS that cannot identify the
         calling agent MUST reject the request with
         invalid_upstream_token.
     5.  The PS evaluates the request against the mission and its
         supervision policy, based on the upstream token's claims and
         mission context.  The resulting downstream authorization is not
         required to be a subset of any upstream authorization — see
         Section 10.1.1.
-/
/-- §9.4.5 at the PS: "a person token's iss MUST be this PS; an auth token's
ps MUST be this PS, and its iss MUST be this PS or an AS this PS presented a
person token to for that token's aud and sub". -/
def UpstreamIssuerOk (thisPs : Nat) (presentedTo : Nat → Prop) (isPerson : Bool)
    (iss ps : Nat) : Prop :=
  if isPerson then iss = thisPs else ps = thisPs ∧ (iss = thisPs ∨ presentedTo iss)

/-! ## Delegation (§10) -/

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 10.1.1.2:
  10.1.1.2.  Directed Identifiers Across a Chain

     The sub of an auth token is a directed identifier: a PS SHOULD issue
     a pairwise pseudonymous value per resource, so that two resources
     serving the same person cannot correlate them by comparing tokens
     Section 9.4 and Section 14.1.  Identity is the pair (iss, sub) — a
     sub minted by one issuer for one audience carries no meaning under a
     different issuer for a different audience.

     A downstream issuer sees the upstream sub in the upstream_token it is
     handed.  It MUST NOT carry that value forward:

     1.  An issuer MUST NOT copy a directed sub from an upstream token
         into a token it issues.
     2.  The sub it issues is the directed identifier for the person at
         the downstream resource, taken from the downstream resource
         token, which the resource copied from the person token the PS
         issued for that resource.

     Because the intermediary obtains a person token for the downstream
     resource before calling it Section 7.1, the PS has already minted a
     downstream-directed identifier by the time the resource token exists.
     The chain never needs to carry a sub forward, and never leaves a
     downstream token without one.

     Copying instead would fail in both directions at once.  The value
     would be meaningless under the new issuer, so the downstream resource
     would either misidentify the person or key state to an identifier no
     one can resolve; and the same string appearing at two resources is
     exactly the correlation handle pairwise identifiers exist to prevent,
     handed to a party the user never consented to share it with.

     Note that downstream authorization is not required to be a subset of
     the upstream scopes.  A downstream resource may have capabilities
     that are orthogonal to the upstream resource — for example, a flight
     booking API that calls a payment processor needs the payment

     processor to charge a card, an operation the user and original agent
     could never perform directly.  The downstream resource's scope is
     constrained by its own AS policy and the PS's evaluation of the
     mission context, not by the upstream token's scope.  The PS provides
     the supervision constraint — it evaluates each hop independently and
     can deny requests that fall outside the mission or the user's intent
     — where a formal subset rule would prevent legitimate delegation
     chains.
-/
/-- Where a downstream issuer took the `sub` it put in a token (§10.1.1.2). -/
inductive SubSource where
  /-- Copied from the upstream token it was handed. -/
  | upstreamToken
  /-- Taken from the downstream resource token. -/
  | downstreamResourceToken
  deriving DecidableEq, Repr

/-- §10.1.1.2: "1. An issuer MUST NOT copy a directed sub from an upstream
token into a token it issues. 2. The sub it issues is the directed
identifier for the person at the downstream resource, taken from the
downstream resource token". The rule is about where the value comes from,
not its value: the issued `sub` is the downstream resource token's `sub`,
taken from that token. -/
def DirectedSubOk (source : SubSource) (resourceTokenSub issuedSub : Nat) : Prop :=
  source ≠ .upstreamToken ∧ source = .downstreamResourceToken ∧ issuedSub = resourceTokenSub

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 10.1.2:
  10.1.2.  Interaction Chaining

     When the PS or AS requires user interaction for the downstream
     access, it returns a 202 with requirement=interaction.  Resource 1
     chains the interaction back to the original agent by returning its
     own 202.

     When a resource acting as an agent receives a 202 Accepted response
     with AAuth-Requirement: requirement=interaction, and the resource
     needs to propagate this interaction requirement to its caller, it
     MUST return a 202 Accepted response to the original agent with its
     own AAuth-Requirement header containing requirement=interaction and
     its own interaction code.  The resource MUST provide its own Location
     URL for the original agent to poll.  When the user completes
     interaction and the resource obtains the downstream auth token, the
     resource completes the original request and returns the result at its
     pending URL.
-/
/-- §10.1.2: a resource propagating an interaction requirement "MUST return a
202 Accepted response to the original agent with its own AAuth-Requirement
header" and "MUST provide its own Location URL for the original agent to
poll". -/
def InteractionChainOk (status : Nat) (ownRequirement : Bool) (location ownOrigin : Text) : Prop :=
  status = 202 ∧ ownRequirement = true ∧ location.take ownOrigin.length = ownOrigin

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 10.2:
  10.2.  Sub-Agents

     Agent platforms increasingly spawn short-lived sub-agents — workers
     or tool-specific helpers — under an orchestrating parent agent.
     AAuth represents a sub-agent as an agent whose agent token carries a
     parent_agent claim identifying its parent.  The user consents to the
     parent; sub-agents operate under that consent without per-spawn re-
     prompting, while remaining individually identifiable for audit and
     revocation.
-/
/-- An agent token as the delegation rules read it (§10.2). -/
structure AgentToken where
  iss : Nat
  local_ : Text
  parentAgent : Option Text

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 10.2.1:
  10.2.1.  Sub-Agent Identity

     A sub-agent has its own agent identity — its own aauth:local@domain
     identifier and signing key, issued by its parent's agent provider,
     exactly like a top-level agent.  The iss of a sub-agent's agent token
     MUST equal the iss of its parent's, and a PS MUST reject a
     subagent_token whose iss differs from that of the signing agent's
     token with invalid_subagent_token.  Two things distinguish it:

     *  *parent_agent claim*: the sub-agent's agent token includes
        parent_agent set to the parent agent's identifier.  Its presence
        is the authoritative marker of sub-agent status.
     *  *Local-part naming*: the sub-agent's local part MUST be the
        parent's local part followed by + and a non-empty discriminator
        Section 5.2 — for example
        aauth:planner.7f3c+search1@vendor.example.  For protocol
        decisions, verifiers rely on parent_agent, not on parsing the
        local part; the naming is for operational readability (e.g.,
        logs).

     {
       "iss": "https://vendor.example",
       "dwk": "aauth-agent.json",
       "sub": "aauth:planner.7f3c+search1@vendor.example",
       "cnf": { "jwk": { "kty": "OKP", "crv": "Ed25519",
                         "x": "...", "alg": "Ed25519" } },
       "ps":  "https://ps.example",
       "parent_agent": "aauth:planner.7f3c@vendor.example"
     }

     Acquisition of a sub-agent token from the agent provider is platform-
     dependent and is described in [I-D.hardt-aauth-bootstrap], parallel
     to top-level agent token acquisition.

draft-hardt-oauth-aauth-protocol-11 10.2.2:
  10.2.2.  Single-Level Depth

     Delegation is at most one level deep: a top-level agent may have sub-
     agents, but a sub-agent MUST NOT have sub-agents of its own.  Two
     rules enforce this:

     *  A PS MUST reject a token request signed by an agent whose agent
        token has a parent_agent claim — a sub-agent cannot request
        authorization on its own behalf or on behalf of a further sub-
        agent.
     *  An agent provider MUST NOT issue a sub-agent token whose parent
        (parent_agent) is itself a sub-agent.

     For genuinely deeper workflows, AAuth already provides chained top-
     level agents Section 10.1.1: each hop is an independent principal
     with its own grant, rather than recursive sub-agent spawning.
-/
/-- §10.2.1: "The iss of a sub-agent's agent token MUST equal the iss of its
parent's", and the sub-agent's local part "MUST be the parent's local part
followed by + and a non-empty discriminator". §10.2.2: "a sub-agent MUST NOT
have sub-agents of its own". -/
def SubAgentOk (parent child : AgentToken) : Prop :=
  child.iss = parent.iss ∧ parent.parentAgent = none ∧
    ∃ d, d ≠ [] ∧ child.local_ = parent.local_ ++ '+' :: d

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 10.2.2:
  10.2.2.  Single-Level Depth

     Delegation is at most one level deep: a top-level agent may have sub-
     agents, but a sub-agent MUST NOT have sub-agents of its own.  Two
     rules enforce this:

     *  A PS MUST reject a token request signed by an agent whose agent
        token has a parent_agent claim — a sub-agent cannot request
        authorization on its own behalf or on behalf of a further sub-
        agent.
     *  An agent provider MUST NOT issue a sub-agent token whose parent
        (parent_agent) is itself a sub-agent.

     For genuinely deeper workflows, AAuth already provides chained top-
     level agents Section 10.1.1: each hop is an independent principal
     with its own grant, rather than recursive sub-agent spawning.

draft-hardt-oauth-aauth-protocol-11 10.2.3:
  10.2.3.  Parent-Mediated Authorization

     A sub-agent MUST NOT call the PS directly.  Instead, the parent
     obtains auth tokens on the sub-agent's behalf:

     1.  The parent obtains a person token for the sub-agent by POSTing to
         the PS's person_token_endpoint with subagent_token Section 7.1;
         the issued token's cnf is the sub-agent's key.  It passes the
         person token to the sub-agent out of band (for example, via IPC).
     2.  The sub-agent presents that person token at the resource and
         obtains a resource token bound to its own key Section 6, exactly
         as a top-level agent would.  It passes the resource token back to
         its parent.
     3.  The parent POSTs to the PS's auth_token_endpoint, signing the
         request with its own key and presenting its own agent token via
         the Signature-Key header.  The request body includes
         resource_token (the sub-agent's resource token), presented_token
         (the token the sub-agent presented to the resource: the person
         token from step 1, or the sub-agent's auth token on a step-up),
         and subagent_token (the sub-agent's agent token).
     4.  The PS processes this as an authorization request from the parent
         Section 7.2:
         *  It verifies the HTTP Message Signature against the parent's
            cnf.jwk.
         *  It verifies the subagent_token Section 5.3.3 and that its
            parent_agent names the parent — the agent that signed the
            request.
         *  It verifies the resource_token is bound to the sub-agent's
            key: agent_jkt matches the subagent_token's cnf.jwk, not the
            signing key Section 6.7.2.
         *  It evaluates the parent's grant for the requested scope,
            exactly as for a direct request from the parent.  If the user
            has already consented, the response is immediate; otherwise
            consent surfaces for the parent as usual.
     5.  On success the issuer — the PS in three-party, or the AS in four-
         party — issues an auth token bound to the sub-agent's key (cnf =
         the sub-agent's jwk).  In four-party, the PS federates by passing
         the parent as agent_token and the sub-agent as subagent_token to
         the AS Section 9.1, so the AS records the parent authoritatively
         from those tokens.  The parent passes the auth token to the sub-
         agent, which presents it to the resource signing with its own
         key.

     The sub-agent relationship is recorded by the PS, which issued both
     tokens and holds the parent_agent binding.  It does not appear in the
     tokens the resource sees.

     Because every sub-agent authorization passes through the parent, the
     parent retains control — it can refuse, attenuate, or rate-limit —
     and revocation propagates naturally: revoking the parent's grant
     causes the next sub-agent authorization to fail, while existing auth
     tokens expire normally (≤1 hour).
-/
/-- §10.2.2: "A PS MUST reject a token request signed by an agent whose agent
token has a parent_agent claim"; §10.2.3: "A sub-agent MUST NOT call the PS
directly." -/
def PsAcceptsSigner (signer : AgentToken) (accepted : Bool) : Prop :=
  signer.parentAgent.isSome → accepted = false

/-! ## Metadata documents (§11.2) and JWKS (§11.4) -/

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.2:
  11.2.  Metadata Documents

     Participants publish metadata at well-known URLs ([RFC8615]).

     When fetching a metadata document, implementations MUST verify that
     it contains an issuer member, and that the issuer value matches the
     URL the document was retrieved from (the URL minus the /.well-
     known/{dwk} suffix), compared by byte equality.  A document with no
     issuer MUST be rejected with issuer_missing; one whose issuer does
     not match MUST be rejected with issuer_mismatch
     ([I-D.hardt-httpbis-signature-key]).  This is the check [RFC8414],
     Section 3.3 requires of authorization server metadata, and it
     prevents a document hosted at one domain from claiming the issuer of
     another.

     The following fields are defined identically across all four metadata
     documents (aauth-agent.json, aauth-resource.json, aauth-person.json,
     aauth-access.json):

     +=====================+===========+====================================+
     |Field                |Requirement|Description                         |
     +=====================+===========+====================================+
     |issuer               |REQUIRED   |The server's HTTPS URL.  MUST match |
     |                     |           |the URL the document was fetched    |
     |                     |           |from.  Placed in the iss claim of   |
     |                     |           |JWTs issued by this server.         |
     +---------------------+-----------+------------------------------------+
     |jwks_uri             |REQUIRED   |URL to the server's JSON Web Key    |
     |                     |(see per-  |Set.                                |
     |                     |role)      |                                    |
     +---------------------+-----------+------------------------------------+
     |accept_signature_algs|OPTIONAL   |JSON array of fully-specified JWS   |
     |                     |           |algorithm identifiers the server's  |
     |                     |           |verifier accepts, exactly the set.  |
     |                     |           |Same semantics as the Accept-       |
     |                     |           |Signature-Alg response header       |
     |                     |           |([I-D.hardt-httpbis-signature-key]).|
     |                     |           |One list per server, covering every |
     |                     |           |endpoint.  A server MAY omit it.    |
     +---------------------+-----------+------------------------------------+
     |name                 |OPTIONAL   |Human-readable display name.        |
     +---------------------+-----------+------------------------------------+
     |description          |OPTIONAL   |Markdown string describing the      |
     |                     |           |server, for display at consent      |
     |                     |           |screens or dashboards.              |
     |                     |           |Implementations MUST sanitize before|
     |                     |           |rendering.                          |
     +---------------------+-----------+------------------------------------+
     |logo_uri             |OPTIONAL   |URL to the server's logo.  MUST use |
     |                     |           |https.                              |
     +---------------------+-----------+------------------------------------+
     |logo_dark_uri        |OPTIONAL   |URL to the server's logo for dark   |
     |                     |           |backgrounds.  MUST use https.       |
     +---------------------+-----------+------------------------------------+
     |documentation_uri    |OPTIONAL   |URL with developer documentation.   |
     |                     |           |MUST use https.                     |
     +---------------------+-----------+------------------------------------+
     |tos_uri              |OPTIONAL   |URL to terms of service.  MUST use  |
     |                     |           |https.                              |
     +---------------------+-----------+------------------------------------+
     |policy_uri           |OPTIONAL   |URL to privacy policy.  MUST use    |
     |                     |           |https.                              |
     +---------------------+-----------+------------------------------------+

                                    Table 12

     AAuth uses issuer rather than the resource field of RFC 9728, and
     unprefixed field names rather than RFC 9728's resource_-prefixed
     forms Appendix C.2.3.

     The per-role sections below list role-specific fields and role-
     specific requirement differences.
-/
/-- §11.2: "implementations MUST verify that it contains an issuer member, and
that the issuer value matches the URL the document was retrieved from (the URL
minus the /.well-known/{dwk} suffix), compared by byte equality"; otherwise
`issuer_missing` or `issuer_mismatch`. -/
inductive MetadataCheck where
  | ok
  | issuerMissing
  | issuerMismatch
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.2:
  11.2.  Metadata Documents

     Participants publish metadata at well-known URLs ([RFC8615]).

     When fetching a metadata document, implementations MUST verify that
     it contains an issuer member, and that the issuer value matches the
     URL the document was retrieved from (the URL minus the /.well-
     known/{dwk} suffix), compared by byte equality.  A document with no
     issuer MUST be rejected with issuer_missing; one whose issuer does
     not match MUST be rejected with issuer_mismatch
     ([I-D.hardt-httpbis-signature-key]).  This is the check [RFC8414],
     Section 3.3 requires of authorization server metadata, and it
     prevents a document hosted at one domain from claiming the issuer of
     another.

     The following fields are defined identically across all four metadata
     documents (aauth-agent.json, aauth-resource.json, aauth-person.json,
     aauth-access.json):

     +=====================+===========+====================================+
     |Field                |Requirement|Description                         |
     +=====================+===========+====================================+
     |issuer               |REQUIRED   |The server's HTTPS URL.  MUST match |
-/
def metadataCheck (fetchedFrom : Text) (issuer : Option Text) : MetadataCheck :=
  match issuer with
  | none => .issuerMissing
  | some i => if i = fetchedFrom then .ok else .issuerMismatch

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.2.1:
  11.2.1.  Agent Provider Metadata

     Published at /.well-known/aauth-agent.json:

     {
       "issuer": "https://agent.example",
       "jwks_uri": "https://agent.example/.well-known/jwks.json",
       "name": "Example AI Assistant",
       "description": "**Example AI Assistant** drafts and sends email on your behalf.",
       "logo_uri": "https://agent.example/logo.png",
       "logo_dark_uri": "https://agent.example/logo-dark.png",
       "documentation_uri": "https://agent.example/docs",
       "callback_endpoint": "https://agent.example/callback",
       "event_endpoint": "https://agent.example/events",
       "localhost_callback_allowed": true,
       "tos_uri": "https://agent.example/tos",
       "policy_uri": "https://agent.example/privacy"
     }

     Role-specific fields:

     *  issuer (REQUIRED): The agent provider's HTTPS URL (the domain in
        agent identifiers it issues).  Placed in the iss claim of agent
        tokens.
     *  jwks_uri (REQUIRED): URL to the agent provider's JSON Web Key Set.
     *  callback_endpoint (OPTIONAL): The agent's HTTPS callback endpoint
        URL Section 7.3.
     *  event_endpoint (OPTIONAL): HTTPS URL at which the AP receives
        event tokens from resources.  Required if the AP supports AAuth
        Events ([I-D.hardt-aauth-events]).
     *  localhost_callback_allowed (OPTIONAL): Boolean.  Default: false.
-/
/-- §§11.2.1 to 11.2.4: the REQUIRED members of each metadata document. -/
inductive Role where
  | agentProvider | personServer | accessServer | resource
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.2.1:
  11.2.1.  Agent Provider Metadata

     Published at /.well-known/aauth-agent.json:

     {
       "issuer": "https://agent.example",
       "jwks_uri": "https://agent.example/.well-known/jwks.json",
       "name": "Example AI Assistant",
       "description": "**Example AI Assistant** drafts and sends email on your behalf.",
       "logo_uri": "https://agent.example/logo.png",
       "logo_dark_uri": "https://agent.example/logo-dark.png",
       "documentation_uri": "https://agent.example/docs",
       "callback_endpoint": "https://agent.example/callback",
       "event_endpoint": "https://agent.example/events",
       "localhost_callback_allowed": true,
       "tos_uri": "https://agent.example/tos",
       "policy_uri": "https://agent.example/privacy"
     }

     Role-specific fields:

     *  issuer (REQUIRED): The agent provider's HTTPS URL (the domain in
        agent identifiers it issues).  Placed in the iss claim of agent
        tokens.
     *  jwks_uri (REQUIRED): URL to the agent provider's JSON Web Key Set.
     *  callback_endpoint (OPTIONAL): The agent's HTTPS callback endpoint
        URL Section 7.3.
     *  event_endpoint (OPTIONAL): HTTPS URL at which the AP receives
        event tokens from resources.  Required if the AP supports AAuth
        Events ([I-D.hardt-aauth-events]).
     *  localhost_callback_allowed (OPTIONAL): Boolean.  Default: false.

draft-hardt-oauth-aauth-protocol-11 11.2.2:
  11.2.2.  Person Server Metadata

     Published at /.well-known/aauth-person.json:

     {
       "issuer": "https://ps.example",
       "name": "Example Person Server",
       "description": "**Example Person Server** — manage which agents act for you and review what they do.",
       "logo_uri": "https://ps.example/logo.png",
       "logo_dark_uri": "https://ps.example/logo-dark.png",
       "documentation_uri": "https://ps.example/docs",
       "tos_uri": "https://ps.example/tos",
       "policy_uri": "https://ps.example/privacy",
       "auth_token_endpoint": "https://ps.example/token",
       "person_token_endpoint": "https://ps.example/person",
       "mission_endpoint": "https://ps.example/mission",
       "permission_endpoint": "https://ps.example/permission",
       "audit_endpoint": "https://ps.example/audit",
       "interaction_endpoint": "https://ps.example/interaction",
       "mission_control_endpoint": "https://ps.example/mission-control",
       "jwks_uri": "https://ps.example/.well-known/jwks.json"
     }

     Role-specific fields:

     *  issuer (REQUIRED): The PS's HTTPS URL.  Placed in the iss claim of
        JWTs issued by the PS.
     *  jwks_uri (REQUIRED): URL to the PS's JSON Web Key Set.
     *  auth_token_endpoint (REQUIRED): URL where agents send token
        requests Section 7.2.
     *  person_token_endpoint (REQUIRED): URL where agents request a
        person token for a resource Section 7.1.
     *  mission_endpoint (OPTIONAL): URL where an agent proposes, updates,
        and completes the missions it owns Section 8.  A mission's own URL
        is {mission_endpoint}/{mission_s256}.
     *  permission_endpoint (OPTIONAL): URL where agents request
        permission for actions not governed by a remote resource
        Section 7.7.
     *  audit_endpoint (OPTIONAL): URL where agents log actions performed
        Section 7.8.
     *  interaction_endpoint (OPTIONAL): URL where agents relay
        interactions to the user through the PS Section 7.6.
     *  mission_control_endpoint (OPTIONAL): URL of the PS's mission
        control plane, where parties other than the owning agent read and
        manage missions Section 8.6.  Its authentication model,
        operations, and responses are out of scope for this document.  A
        PS MAY also use it for a deployment's human-facing administrative
        interface. *Editor's note:* a mission control companion
        specification is TBD.
     *  revocation_endpoint (RECOMMENDED): URL where an agent provider
        revokes an agent token it issued, and where a resource revokes a
        resource token this PS holds Section 11.12.

     *  scopes_supported (RECOMMENDED): Array of scope values the PS
        supports, including identity scopes (e.g., openid, profile, email)
        and enterprise scopes (e.g., tenant, groups, roles).
     *  claims_supported (RECOMMENDED): Array of identity claim names the
        PS can provide (e.g., sub, email, name, tenant).

     The four REQUIRED fields (issuer, jwks_uri, auth_token_endpoint,
     person_token_endpoint) are the whole of what a conformant PS
     publishes.  The OPTIONAL endpoints add missions, permission checks,
     audit, and the relay channel to the person; they do not add
     conformance.

draft-hardt-oauth-aauth-protocol-11 11.2.3:
  11.2.3.  Access Server Metadata

     Published at /.well-known/aauth-access.json:

     {
       "issuer": "https://as.resource.example",
       "name": "Example Access Server",
       "description": "**Example Access Server** — issues access for the Example resource.",
       "logo_uri": "https://as.resource.example/logo.png",
       "logo_dark_uri": "https://as.resource.example/logo-dark.png",
       "documentation_uri": "https://as.resource.example/docs",
       "tos_uri": "https://as.resource.example/tos",
       "policy_uri": "https://as.resource.example/privacy",
       "auth_token_endpoint": "https://as.resource.example/token",
       "jwks_uri": "https://as.resource.example/.well-known/jwks.json"
     }

     Role-specific fields:

     *  issuer (REQUIRED): The AS's HTTPS URL.  Placed in the iss claim of
        auth tokens.
     *  jwks_uri (REQUIRED): URL to the AS's JSON Web Key Set.
     *  auth_token_endpoint (REQUIRED): URL where PSes send token requests
        Section 9.1.
     *  revocation_endpoint (RECOMMENDED): URL where a PS revokes a person
        token it presented to this AS, and where a resource revokes a
        resource token whose aud is this AS Section 11.12.

draft-hardt-oauth-aauth-protocol-11 11.2.4:
  11.2.4.  Resource Metadata

     Published at /.well-known/aauth-resource.json.  A resource MAY
     publish this document, and SHOULD point agents at it from pages they
     reach first Section 11.2.5.  A resource that publishes none can still
     verify identity-based access and issue resource tokens and
     interaction requirements via 401 responses.

     {
       "issuer": "https://resource.example",
       "jwks_uri": "https://resource.example/.well-known/jwks.json",
       "access_mode": "auth-token",
       "name": "Example Data Service",
       "description": "**Example Data Service** stores and serves your documents.",
       "logo_uri": "https://resource.example/logo.png",
       "logo_dark_uri": "https://resource.example/logo-dark.png",
       "documentation_uri": "https://resource.example/docs",
       "tos_uri": "https://resource.example/tos",
       "policy_uri": "https://resource.example/privacy",
       "authorization_endpoint": "https://resource.example/authorize",
       "scope_descriptions": {
         "data.read": "Read access to your data and documents",
         "data.write": "Create and update your data and documents",
         "data.delete": "Permanently delete your data and documents"
       },
       "additional_signature_components": ["content-type", "content-digest"]
     }

     Role-specific fields:

     *  issuer (REQUIRED): The resource's HTTPS URL.  Placed in the iss
        claim of resource tokens.
     *  jwks_uri (REQUIRED when the resource issues resource tokens or
        makes signed calls): URL to the resource's JSON Web Key Set. A
        resource that only verifies agent signatures has no keys to
        publish and MAY omit it.
     *  access_mode (OPTIONAL): The credential flow the resource expects,
        so an agent can plan its first call.  Values defined by this
        document: agent-token (the agent signs with its agent token),
        person-token (the agent signs with a person token), session-token
        (the agent completes the resource's interaction flow and receives
        a session token via AAuth-Access), and auth-token (the agent
        obtains an auth token from its PS using a resource token; the
        initial call MUST present a person token).  Default: agent-token.
        Extensions MAY define further values, recorded in the AAuth Access
        Mode Value Registry Section 15.11; R3 ([I-D.hardt-aauth-r3])
        defines per-call.  An agent that does not recognize a value
        proceeds as with no declaration.  The declaration is advisory: a
        resource MAY return any AAuth-Requirement at runtime Section 11.6
        and MAY apply different modes to different endpoints.  An agent
        MAY use access_mode to skip resources its setup cannot satisfy,
        for example a PS-less agent and auth-token.
     *  authorization_endpoint (OPTIONAL): URL where agents request
        authorization Section 6.6.  When absent, the resource issues
        resource tokens and interaction requirements via 401 responses.

     *  scope_descriptions (OPTIONAL): Object mapping scope values to
        Markdown strings for consent display Section 11.10.
     *  signature_window (OPTIONAL): Integer.  The signature validity
        window in seconds for the created timestamp Section 11.3.4.
        Default: 60.  A resource MAY advertise a larger value for agents
        with poor clock synchronization, or a smaller one.
     *  additional_signature_components (OPTIONAL): Array of HTTP message
        component identifiers ([RFC9421]) that agents MUST include in the
        Signature-Input covered components when signing requests to this
        resource, in addition to the base components Section 11.3.3.1.
     *  revocation_endpoint (RECOMMENDED for a resource that accepts
        person tokens): URL where the issuer of an auth token or person
        token for this resource revokes it Section 11.12.  A resource that
        accepts only agent tokens receives no revocations and need not
        publish one.
-/
def required : Role → List (List Char)
  | .agentProvider => ["issuer".toList, "jwks_uri".toList]
  | .personServer =>
    ["issuer".toList, "jwks_uri".toList, "auth_token_endpoint".toList,
      "person_token_endpoint".toList]
  | .accessServer => ["issuer".toList, "jwks_uri".toList, "auth_token_endpoint".toList]
  | .resource => ["issuer".toList]

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.2.1:
  11.2.1.  Agent Provider Metadata

     Published at /.well-known/aauth-agent.json:

     {
       "issuer": "https://agent.example",
       "jwks_uri": "https://agent.example/.well-known/jwks.json",
       "name": "Example AI Assistant",
       "description": "**Example AI Assistant** drafts and sends email on your behalf.",
       "logo_uri": "https://agent.example/logo.png",
       "logo_dark_uri": "https://agent.example/logo-dark.png",
       "documentation_uri": "https://agent.example/docs",
       "callback_endpoint": "https://agent.example/callback",
       "event_endpoint": "https://agent.example/events",
       "localhost_callback_allowed": true,
       "tos_uri": "https://agent.example/tos",
       "policy_uri": "https://agent.example/privacy"
     }

     Role-specific fields:

     *  issuer (REQUIRED): The agent provider's HTTPS URL (the domain in
        agent identifiers it issues).  Placed in the iss claim of agent
        tokens.
     *  jwks_uri (REQUIRED): URL to the agent provider's JSON Web Key Set.
     *  callback_endpoint (OPTIONAL): The agent's HTTPS callback endpoint
        URL Section 7.3.
     *  event_endpoint (OPTIONAL): HTTPS URL at which the AP receives
        event tokens from resources.  Required if the AP supports AAuth
        Events ([I-D.hardt-aauth-events]).
     *  localhost_callback_allowed (OPTIONAL): Boolean.  Default: false.

draft-hardt-oauth-aauth-protocol-11 11.2.2:
  11.2.2.  Person Server Metadata

     Published at /.well-known/aauth-person.json:

     {
       "issuer": "https://ps.example",
       "name": "Example Person Server",
       "description": "**Example Person Server** — manage which agents act for you and review what they do.",
       "logo_uri": "https://ps.example/logo.png",
       "logo_dark_uri": "https://ps.example/logo-dark.png",
       "documentation_uri": "https://ps.example/docs",
       "tos_uri": "https://ps.example/tos",
       "policy_uri": "https://ps.example/privacy",
       "auth_token_endpoint": "https://ps.example/token",
       "person_token_endpoint": "https://ps.example/person",
       "mission_endpoint": "https://ps.example/mission",
       "permission_endpoint": "https://ps.example/permission",
       "audit_endpoint": "https://ps.example/audit",
       "interaction_endpoint": "https://ps.example/interaction",
       "mission_control_endpoint": "https://ps.example/mission-control",
       "jwks_uri": "https://ps.example/.well-known/jwks.json"
     }

     Role-specific fields:

     *  issuer (REQUIRED): The PS's HTTPS URL.  Placed in the iss claim of
        JWTs issued by the PS.
     *  jwks_uri (REQUIRED): URL to the PS's JSON Web Key Set.
     *  auth_token_endpoint (REQUIRED): URL where agents send token
        requests Section 7.2.
     *  person_token_endpoint (REQUIRED): URL where agents request a
        person token for a resource Section 7.1.
     *  mission_endpoint (OPTIONAL): URL where an agent proposes, updates,
        and completes the missions it owns Section 8.  A mission's own URL
        is {mission_endpoint}/{mission_s256}.
     *  permission_endpoint (OPTIONAL): URL where agents request
        permission for actions not governed by a remote resource
        Section 7.7.
     *  audit_endpoint (OPTIONAL): URL where agents log actions performed
        Section 7.8.
     *  interaction_endpoint (OPTIONAL): URL where agents relay
        interactions to the user through the PS Section 7.6.
     *  mission_control_endpoint (OPTIONAL): URL of the PS's mission
        control plane, where parties other than the owning agent read and
        manage missions Section 8.6.  Its authentication model,
        operations, and responses are out of scope for this document.  A
        PS MAY also use it for a deployment's human-facing administrative
        interface. *Editor's note:* a mission control companion
        specification is TBD.
     *  revocation_endpoint (RECOMMENDED): URL where an agent provider
        revokes an agent token it issued, and where a resource revokes a
        resource token this PS holds Section 11.12.

     *  scopes_supported (RECOMMENDED): Array of scope values the PS
        supports, including identity scopes (e.g., openid, profile, email)
        and enterprise scopes (e.g., tenant, groups, roles).
     *  claims_supported (RECOMMENDED): Array of identity claim names the
        PS can provide (e.g., sub, email, name, tenant).

     The four REQUIRED fields (issuer, jwks_uri, auth_token_endpoint,
     person_token_endpoint) are the whole of what a conformant PS
     publishes.  The OPTIONAL endpoints add missions, permission checks,
     audit, and the relay channel to the person; they do not add
     conformance.

draft-hardt-oauth-aauth-protocol-11 11.2.3:
  11.2.3.  Access Server Metadata

     Published at /.well-known/aauth-access.json:

     {
       "issuer": "https://as.resource.example",
       "name": "Example Access Server",
       "description": "**Example Access Server** — issues access for the Example resource.",
       "logo_uri": "https://as.resource.example/logo.png",
       "logo_dark_uri": "https://as.resource.example/logo-dark.png",
       "documentation_uri": "https://as.resource.example/docs",
       "tos_uri": "https://as.resource.example/tos",
       "policy_uri": "https://as.resource.example/privacy",
       "auth_token_endpoint": "https://as.resource.example/token",
       "jwks_uri": "https://as.resource.example/.well-known/jwks.json"
     }

     Role-specific fields:

     *  issuer (REQUIRED): The AS's HTTPS URL.  Placed in the iss claim of
        auth tokens.
     *  jwks_uri (REQUIRED): URL to the AS's JSON Web Key Set.
     *  auth_token_endpoint (REQUIRED): URL where PSes send token requests
        Section 9.1.
     *  revocation_endpoint (RECOMMENDED): URL where a PS revokes a person
        token it presented to this AS, and where a resource revokes a
        resource token whose aud is this AS Section 11.12.

draft-hardt-oauth-aauth-protocol-11 11.2.4:
  11.2.4.  Resource Metadata

     Published at /.well-known/aauth-resource.json.  A resource MAY
     publish this document, and SHOULD point agents at it from pages they
     reach first Section 11.2.5.  A resource that publishes none can still
     verify identity-based access and issue resource tokens and
     interaction requirements via 401 responses.

     {
       "issuer": "https://resource.example",
       "jwks_uri": "https://resource.example/.well-known/jwks.json",
       "access_mode": "auth-token",
       "name": "Example Data Service",
       "description": "**Example Data Service** stores and serves your documents.",
       "logo_uri": "https://resource.example/logo.png",
       "logo_dark_uri": "https://resource.example/logo-dark.png",
       "documentation_uri": "https://resource.example/docs",
       "tos_uri": "https://resource.example/tos",
       "policy_uri": "https://resource.example/privacy",
       "authorization_endpoint": "https://resource.example/authorize",
       "scope_descriptions": {
         "data.read": "Read access to your data and documents",
         "data.write": "Create and update your data and documents",
         "data.delete": "Permanently delete your data and documents"
       },
       "additional_signature_components": ["content-type", "content-digest"]
     }

     Role-specific fields:

     *  issuer (REQUIRED): The resource's HTTPS URL.  Placed in the iss
        claim of resource tokens.
     *  jwks_uri (REQUIRED when the resource issues resource tokens or
        makes signed calls): URL to the resource's JSON Web Key Set. A
        resource that only verifies agent signatures has no keys to
        publish and MAY omit it.
     *  access_mode (OPTIONAL): The credential flow the resource expects,
        so an agent can plan its first call.  Values defined by this
        document: agent-token (the agent signs with its agent token),
        person-token (the agent signs with a person token), session-token
        (the agent completes the resource's interaction flow and receives
        a session token via AAuth-Access), and auth-token (the agent
        obtains an auth token from its PS using a resource token; the
        initial call MUST present a person token).  Default: agent-token.
        Extensions MAY define further values, recorded in the AAuth Access
        Mode Value Registry Section 15.11; R3 ([I-D.hardt-aauth-r3])
        defines per-call.  An agent that does not recognize a value
        proceeds as with no declaration.  The declaration is advisory: a
        resource MAY return any AAuth-Requirement at runtime Section 11.6
        and MAY apply different modes to different endpoints.  An agent
        MAY use access_mode to skip resources its setup cannot satisfy,
        for example a PS-less agent and auth-token.
     *  authorization_endpoint (OPTIONAL): URL where agents request
        authorization Section 6.6.  When absent, the resource issues
        resource tokens and interaction requirements via 401 responses.

     *  scope_descriptions (OPTIONAL): Object mapping scope values to
        Markdown strings for consent display Section 11.10.
     *  signature_window (OPTIONAL): Integer.  The signature validity
        window in seconds for the created timestamp Section 11.3.4.
        Default: 60.  A resource MAY advertise a larger value for agents
        with poor clock synchronization, or a smaller one.
     *  additional_signature_components (OPTIONAL): Array of HTTP message
        component identifiers ([RFC9421]) that agents MUST include in the
        Signature-Input covered components when signing requests to this
        resource, in addition to the base components Section 11.3.3.1.
     *  revocation_endpoint (RECOMMENDED for a resource that accepts
        person tokens): URL where the issuer of an auth token or person
        token for this resource revokes it Section 11.12.  A resource that
        accepts only agent tokens receives no revocations and need not
        publish one.
-/
def MetadataMembersOk (role : Role) (members : List (List Char)) : Prop :=
  ∀ m ∈ required role, m ∈ members

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.4:
  11.4.  JWKS Discovery and Caching

     All AAuth token verification requires discovering the issuer's
     signing keys via the {iss}/.well-known/{dwk} pattern defined in the
     HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).

     Every key an AAuth server publishes at its jwks_uri MUST carry a
     fully-specified alg member Section 11.3.1, even though [RFC7517]
     makes the member OPTIONAL; the Signature-Key header identifies a key
     without describing it, so the JWKS is the only channel for the
     algorithm.  Deployments reusing an existing JWKS need only ensure
     that the keys AAuth selects by kid carry alg.

     A verifier MUST select the key matching kid without requiring any
     other member of the JWKS to be usable, and MUST NOT fail because an
     unselected member names a key type or algorithm it does not
     implement.

     Implementations MUST cache JWKS responses and SHOULD respect HTTP
     cache headers (Cache-Control, Expires).  On an unknown kid in a JWT
     header, an implementation SHOULD refresh the cached JWKS for that
     issuer.  Implementations MUST NOT fetch a given issuer's JWKS more
     frequently than once per minute.  If a JWKS fetch fails,
     implementations SHOULD use the cached JWKS if available and SHOULD
     retry with exponential backoff.  Cached JWKS entries SHOULD be
     discarded after a maximum of 24 hours regardless of cache headers.

     If a cached key matching the JWT kid fails signature verification,
     the verifier SHOULD refresh the issuer's JWKS once and retry before
     returning unknown_key (if the key is then absent) or invalid_jwt (if
     verification still fails), subject to the once-per-minute floor.

     Before fetching any issuer metadata or jwks_uri, verifiers MUST apply
     egress admission per ([I-D.hardt-httpbis-signature-key]).
-/
/-- §11.4: "Every key an AAuth server publishes at its jwks_uri MUST carry a
fully-specified alg member"; "A verifier MUST select the key matching kid
without requiring any other member of the JWKS to be usable". -/
structure Jwk where
  kid : Text
  alg : Option Text

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.4:
  11.4.  JWKS Discovery and Caching

     All AAuth token verification requires discovering the issuer's
     signing keys via the {iss}/.well-known/{dwk} pattern defined in the
     HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).

     Every key an AAuth server publishes at its jwks_uri MUST carry a
     fully-specified alg member Section 11.3.1, even though [RFC7517]
     makes the member OPTIONAL; the Signature-Key header identifies a key
     without describing it, so the JWKS is the only channel for the
     algorithm.  Deployments reusing an existing JWKS need only ensure
     that the keys AAuth selects by kid carry alg.

     A verifier MUST select the key matching kid without requiring any
     other member of the JWKS to be usable, and MUST NOT fail because an
     unselected member names a key type or algorithm it does not
     implement.

     Implementations MUST cache JWKS responses and SHOULD respect HTTP
     cache headers (Cache-Control, Expires).  On an unknown kid in a JWT
     header, an implementation SHOULD refresh the cached JWKS for that
     issuer.  Implementations MUST NOT fetch a given issuer's JWKS more
     frequently than once per minute.  If a JWKS fetch fails,
     implementations SHOULD use the cached JWKS if available and SHOULD
     retry with exponential backoff.  Cached JWKS entries SHOULD be
     discarded after a maximum of 24 hours regardless of cache headers.

     If a cached key matching the JWT kid fails signature verification,
     the verifier SHOULD refresh the issuer's JWKS once and retry before
     returning unknown_key (if the key is then absent) or invalid_jwt (if
     verification still fails), subject to the once-per-minute floor.

     Before fetching any issuer metadata or jwks_uri, verifiers MUST apply
     egress admission per ([I-D.hardt-httpbis-signature-key]).
-/
def PublishedJwksOk (fullySpecified : Text → Prop) (keys : List Jwk) : Prop :=
  ∀ k ∈ keys, ∃ a, k.alg = some a ∧ fullySpecified a

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.4:
  11.4.  JWKS Discovery and Caching

     All AAuth token verification requires discovering the issuer's
     signing keys via the {iss}/.well-known/{dwk} pattern defined in the
     HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).

     Every key an AAuth server publishes at its jwks_uri MUST carry a
     fully-specified alg member Section 11.3.1, even though [RFC7517]
     makes the member OPTIONAL; the Signature-Key header identifies a key
     without describing it, so the JWKS is the only channel for the
     algorithm.  Deployments reusing an existing JWKS need only ensure
     that the keys AAuth selects by kid carry alg.

     A verifier MUST select the key matching kid without requiring any
     other member of the JWKS to be usable, and MUST NOT fail because an
     unselected member names a key type or algorithm it does not
     implement.

     Implementations MUST cache JWKS responses and SHOULD respect HTTP
     cache headers (Cache-Control, Expires).  On an unknown kid in a JWT
     header, an implementation SHOULD refresh the cached JWKS for that
     issuer.  Implementations MUST NOT fetch a given issuer's JWKS more
     frequently than once per minute.  If a JWKS fetch fails,
     implementations SHOULD use the cached JWKS if available and SHOULD
     retry with exponential backoff.  Cached JWKS entries SHOULD be
     discarded after a maximum of 24 hours regardless of cache headers.

     If a cached key matching the JWT kid fails signature verification,
     the verifier SHOULD refresh the issuer's JWKS once and retry before
     returning unknown_key (if the key is then absent) or invalid_jwt (if
     verification still fails), subject to the once-per-minute floor.

     Before fetching any issuer metadata or jwks_uri, verifiers MUST apply
     egress admission per ([I-D.hardt-httpbis-signature-key]).
-/
def selectKey (kid : Text) (keys : List Jwk) : Option Jwk := keys.find? (·.kid == kid)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.4:
  11.4.  JWKS Discovery and Caching

     All AAuth token verification requires discovering the issuer's
     signing keys via the {iss}/.well-known/{dwk} pattern defined in the
     HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).

     Every key an AAuth server publishes at its jwks_uri MUST carry a
     fully-specified alg member Section 11.3.1, even though [RFC7517]
     makes the member OPTIONAL; the Signature-Key header identifies a key
     without describing it, so the JWKS is the only channel for the
     algorithm.  Deployments reusing an existing JWKS need only ensure
     that the keys AAuth selects by kid carry alg.

     A verifier MUST select the key matching kid without requiring any
     other member of the JWKS to be usable, and MUST NOT fail because an
     unselected member names a key type or algorithm it does not
     implement.

     Implementations MUST cache JWKS responses and SHOULD respect HTTP
     cache headers (Cache-Control, Expires).  On an unknown kid in a JWT
     header, an implementation SHOULD refresh the cached JWKS for that
     issuer.  Implementations MUST NOT fetch a given issuer's JWKS more
     frequently than once per minute.  If a JWKS fetch fails,
     implementations SHOULD use the cached JWKS if available and SHOULD
     retry with exponential backoff.  Cached JWKS entries SHOULD be
     discarded after a maximum of 24 hours regardless of cache headers.

     If a cached key matching the JWT kid fails signature verification,
     the verifier SHOULD refresh the issuer's JWKS once and retry before
     returning unknown_key (if the key is then absent) or invalid_jwt (if
     verification still fails), subject to the once-per-minute floor.

     Before fetching any issuer metadata or jwks_uri, verifiers MUST apply
     egress admission per ([I-D.hardt-httpbis-signature-key]).
-/
/-- §11.4: "Implementations MUST NOT fetch a given issuer's JWKS more
frequently than once per minute." Fetch times for one issuer, in order. -/
def FetchRateOk : List Nat → Prop
  | [] | [_] => True
  | a :: b :: rest => a + 60 ≤ b ∧ FetchRateOk (b :: rest)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.4:
  11.4.  JWKS Discovery and Caching

     All AAuth token verification requires discovering the issuer's
     signing keys via the {iss}/.well-known/{dwk} pattern defined in the
     HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).

     Every key an AAuth server publishes at its jwks_uri MUST carry a
     fully-specified alg member Section 11.3.1, even though [RFC7517]
     makes the member OPTIONAL; the Signature-Key header identifies a key
     without describing it, so the JWKS is the only channel for the
     algorithm.  Deployments reusing an existing JWKS need only ensure
     that the keys AAuth selects by kid carry alg.

     A verifier MUST select the key matching kid without requiring any
     other member of the JWKS to be usable, and MUST NOT fail because an
     unselected member names a key type or algorithm it does not
     implement.

     Implementations MUST cache JWKS responses and SHOULD respect HTTP
     cache headers (Cache-Control, Expires).  On an unknown kid in a JWT
     header, an implementation SHOULD refresh the cached JWKS for that
     issuer.  Implementations MUST NOT fetch a given issuer's JWKS more
     frequently than once per minute.  If a JWKS fetch fails,
     implementations SHOULD use the cached JWKS if available and SHOULD
     retry with exponential backoff.  Cached JWKS entries SHOULD be
     discarded after a maximum of 24 hours regardless of cache headers.

     If a cached key matching the JWT kid fails signature verification,
     the verifier SHOULD refresh the issuer's JWKS once and retry before
     returning unknown_key (if the key is then absent) or invalid_jwt (if
     verification still fails), subject to the once-per-minute floor.

     Before fetching any issuer metadata or jwks_uri, verifiers MUST apply
     egress admission per ([I-D.hardt-httpbis-signature-key]).
-/
/-- §11.4: "Cached JWKS entries SHOULD be discarded after a maximum of 24
hours regardless of cache headers." -/
def CacheAgeRecommended (fetchedAt now : Nat) : Prop := now ≤ fetchedAt + 86400

end AAuth.Branches

module

public import AAuth.Branches.Part1

@[expose] public section

namespace AAuth.Branches

open Identifiers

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


end AAuth.Branches

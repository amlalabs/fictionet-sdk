module

public import AAuth.Proofs

@[expose] public section

namespace AAuth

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

draft-hardt-aauth-r3-00 8.3:
  8.3.  Caching

     The issuer is not required to retain R3 documents beyond their
     immediate use in token issuance.  Its audit log records r3_uri and
     r3_s256, which is enough to re-fetch and verify the document later.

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
/-- AAuth §9.4.1 and R3 §§8.3 and 10.2 over parsed claim values. -/
def IssuedClaimsAllowed (p : Profile) (s : Stamp) (agent : AgentClaims)
    (c : ResourceClaims f) (presentedExpiry : Time) (grant : Option Grant)
    (a : AuthClaims f) (expiresIn : Nat) (audit : Option Audit) : Prop :=
  jwtShape .auth .person a.common ∧ a.common.iss = p.personServer ∧ a.common.iat = s.now ∧
    a.bound = ⟨c.common.iss, agent.key, c.identity⟩ ∧ a.scope = c.scope ∧
    a.account = c.account ∧ a.grant = grant ∧ future s.now a.common.exp ∧
    lifetime 3600 a.common ∧ a.common.exp ≤ agent.common.exp ∧
    a.common.exp ≤ presentedExpiry ∧ expiresIn = a.common.exp.toNat - s.now.toNat ∧
    audit = c.r3.map (fun ref => ⟨ref, s.now, c.identity.ps, c.identity.sub, c.agentJkt, agent.sub⟩)

theorem issue_auth_refines_claims (p : Profile) (api : Interface f) (s : Stamp)
    (agent : AgentClaims) (c : ResourceClaims f) (presentedExpiry : Time) (grant : Option Grant)
    (token : Jwt f) (expiresIn : Nat) (audit : Option Audit)
    (issued : issueAuth p api s agent c presentedExpiry grant = .ok (.issued token expiresIn audit)) :
    ∃ a, token.claims = .auth a ∧ token.jose = api.signedAuth a ∧
      IssuedClaimsAllowed p s agent c presentedExpiry grant a expiresIn audit := by
  cases live : isLive s.now (grantExpiry s agent presentedExpiry) with
  | false => simp [issueAuth, live, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at issued
  | true =>
    simp [issueAuth, live, pure, Except.pure] at issued
    obtain ⟨rfl, rfl, rfl⟩ := issued
    obtain ⟨agentBound, presentedBound⟩ := grant_expiry_never_outlives_either s agent presentedExpiry
    have hour : (grantExpiry s agent presentedExpiry).toNat ≤ s.now.toNat + 3600 :=
      Nat.le_trans (UInt64.le_iff_toNat_le.mp (Std.min_le_left ..))
        (saturated_expiry_respects_duration s.now 3600)
    have active : future s.now (grantExpiry s agent presentedExpiry) := by
      simpa [future, isLive] using live
    exact ⟨_, rfl, rfl, ⟨⟨rfl, rfl, trivial⟩, rfl, rfl, rfl, rfl, rfl, rfl, active,
      hour, agentBound, presentedBound, rfl, rfl⟩⟩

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

draft-hardt-oauth-aauth-protocol-11 11.8.3:
  11.8.3.  Polling with GET

     After receiving a 202, the agent switches to GET for all subsequent
     requests to the Location URL and does not resend the original request
     body. *Exception*: during clarification chat, the agent uses POST to
     deliver a clarification response Section 7.5.2.

     The agent MUST respect Retry-After values.  If a Retry-After header
     is not present, the default polling interval is 5 seconds.  If the
     server responds with 429 Too Many Requests, the agent MUST increase
     its polling interval by 5 seconds (linear backoff, following
     [RFC8628], Section 3.5).  The Prefer: wait=N header ([RFC7240]) MAY
     be included on polling requests.
-/
/-- The grant commits to the proposal operation retrieved from the approved row. -/
def ApprovedPoll (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (pending : Name) (after : PersonServer f p)
    (token : Jwt f) (expiresIn : Nat) (audit : Option Audit) : Prop :=
  ∃ (agent : AgentClaims) (approval : Approval f) (ref : R3Ref) (a : AuthClaims f),
    validatePersonServerAgent p api ps s.now req .optional = .ok agent ∧
    approval ∈ ps.approvals.rows ∧ approval.pending = pending ∧
    approval.owner = agent.key ∧ approval.ownerSubject = agent.sub ∧
    approval.status = some .approve ∧ approval.challenge.r3 = some ref ∧
    isRevoked ps.revoked s.now approval.challenge.common.ref = false ∧
    future s.now approval.challenge.common.exp ∧
    (∀ row ∈ after.approvals.rows, row.pending ≠ pending) ∧
    token.claims = .auth a ∧ token.jose = api.signedAuth a ∧
    IssuedClaimsAllowed p s agent approval.challenge approval.presentedExpiry
      (some ⟨ref, ⟨approval.operation.vocabulary, [approval.operation.id]⟩, none⟩) a expiresIn audit ∧
    approval.withdrawal = none

theorem poll_approval_refines_issuance (p : Profile) (api : Interface f)
    (ps after : PersonServer f p) (s : Stamp) (req : Request f) (pending : Name)
    (token : Jwt f) (expiresIn : Nat) (audit : Option Audit)
    (issued : pollApproval p api ps s req pending = .ok (after, .issued token expiresIn audit)) :
    ApprovedPoll p api ps s req pending after token expiresIn audit := by
  simp only [pollApproval, pollApprovalScanning, agent_credential_unmetered,
    unmetered_visit_then, unmetered_except] at issued
  by_cases invalid : req.method ≠ .get ∨ req.rawBody.isSome ∨ req.target.path ≠ pending
  · simp [invalid, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at issued
  · simp [invalid, bind, Except.bind] at issued
    cases authenticated : validatePersonServerAgent p api ps s.now req .optional with
    | error error => simp [authenticated] at issued
    | ok agent =>
      simp only [authenticated] at issued
      cases found : ps.approvals.find (fun row => row.pending == pending) with
      | none => simp [found, throw, throwThe, MonadExceptOf.throw] at issued
      | some approval =>
        simp only [found] at issued
        by_cases wrongOwner : approval.owner ≠ agent.key ∨ approval.ownerSubject ≠ agent.sub
        · simp [wrongOwner, throw, throwThe, MonadExceptOf.throw] at issued
        · simp only [wrongOwner, ite_false] at issued
          obtain ⟨key, subject⟩ : approval.owner = agent.key ∧ approval.ownerSubject = agent.sub := by
            simpa using wrongOwner
          have withdrawal : approval.withdrawal = none := by
            cases h : approval.withdrawal with
            | none => rfl
            | some cause => simp [h, pure, Except.pure] at issued
          simp only [withdrawal] at issued
          cases revoked : isRevoked ps.revoked s.now approval.challenge.common.ref with
          | true => simp [revoked, pure, Except.pure] at issued
          | false =>
            simp only [revoked, Bool.false_eq_true, ite_false] at issued
            have originalLive : isLive s.now approval.presentedExpiry = true := by
              cases h : isLive s.now approval.presentedExpiry with
              | false => simp [h, pure, Except.pure] at issued
              | true => rfl
            simp only [originalLive] at issued
            cases decided : approval.status with
            | none => simp [decided, pure, Except.pure] at issued
            | some decision =>
              cases decision with
              | deny => simp [decided, pure, Except.pure] at issued
              | approve =>
                cases challengeLive : isLive s.now approval.challenge.common.exp <;>
                  simp [decided, challengeLive, pure, Except.pure] at issued
                cases referenced : approval.challenge.r3 with
                | none => simp [referenced, throw, throwThe, MonadExceptOf.throw] at issued
                | some ref =>
                  cases claim : issueAuth p api s agent approval.challenge approval.presentedExpiry
                      (some ⟨ref, ⟨approval.operation.vocabulary, [approval.operation.id]⟩, none⟩) with
                  | error error => simp [referenced, claim] at issued
                  | ok reply =>
                    simp [referenced, claim] at issued
                    obtain ⟨rfl, rfl⟩ := issued
                    obtain ⟨a, claims, envelope, allowed⟩ :=
                      issue_auth_refines_claims p api s agent approval.challenge _ _ token expiresIn audit claim
                    refine ⟨agent, approval, ref, a, authenticated, List.mem_of_find?_eq_some found,
                      by simpa using List.find?_some found, key, subject, decided, referenced,
                      revoked, by simpa [isLive, future] using challengeLive, ?_, claims, envelope, allowed,
                      withdrawal⟩
                    intro row retained
                    simpa using (List.mem_filter.mp retained).2

/-- R3 §10.2 returns a terminal error on an authenticated poll after the
    presented auth token expires, including while consent is still pending. -/
theorem poll_expired_presented_retires (p : Profile) (api : Interface f)
    (ps : PersonServer f p) (s : Stamp) (req : Request f) (pending : Name)
    (agent : AgentClaims) (approval : Approval f)
    (shape : ¬ (req.method ≠ .get ∨ req.rawBody.isSome ∨ req.target.path ≠ pending))
    (credential : validatePersonServerAgent p api ps s.now req .optional = .ok agent)
    (selected : ps.approvals.find (fun row => row.pending == pending) = some approval)
    (owner : approval.owner = agent.key) (subject : approval.ownerSubject = agent.sub)
    (withdrawal : approval.withdrawal = none)
    (unrevoked : isRevoked ps.revoked s.now approval.challenge.common.ref = false)
    (expired : ¬ future s.now approval.presentedExpiry) :
    pollApproval p api ps s req pending =
      .ok ({ps with approvals := ps.approvals.keep fun row => row.pending != pending},
        .failed .expiredPresentedToken) := by
  have expiredCheck : isLive s.now approval.presentedExpiry = false := by
    simpa [isLive, future] using expired
  simp [pollApproval, pollApprovalScanning, agent_credential_unmetered,
    shape, bind, Except.bind, credential, selected, owner, subject, withdrawal, unrevoked,
    expiredCheck, pure, Except.pure]

theorem person_poll_issuance_refines (p : Profile) (api : Interface f)
    (ps after : PersonServer f p) (s : Stamp) (req : Request f) (pending : Name)
    (token : Jwt f) (expiresIn : Nat) (audit : Option Audit)
    (poll : req.body = .personPoll pending)
    (issued : ps.step p api s req = (after, .issued token expiresIn audit)) :
    ApprovedPoll p api (ps.tick s.now) s req pending after token expiresIn audit := by
  let live := ps.tick s.now
  change (match personAction p api live s req with
    | .ok reply => reply
    | .error error => (live, .failed error)) = (after, .issued token expiresIn audit) at issued
  have success : personAction p api live s req = .ok (after, .issued token expiresIn audit) := by
    cases h : personAction p api live s req with
    | error error => simp [h] at issued
    | ok reply => exact congrArg Except.ok (by simpa only [h] using issued)
  simp only [personAction, personActionScanning, poll_unmetered, poll] at success
  split at success
  · contradiction
  · exact poll_approval_refines_issuance p api live after s req pending token expiresIn audit success

/-- Accepted auth claims are the ones in the signed presentation. -/
theorem authorized_claims_are_presented (p : Profile) (api : Interface f) (r : Resource f p)
    (now : Time) (req : Request f) (token : Jwt f) (issued received : AuthClaims f)
    (claims : token.claims = .auth issued)
    (verified : validateResourceCredential p api r now req token = .ok (.auth received)) :
    received = issued := by
  simp only [validateResourceCredential, validateResourceCredentialScanning,
    unmetered_visits, unmetered_except, claims, bind, Except.bind, pure, Except.pure] at verified
  cases accepted : validatePresented api now p.resource issued.bound.key token with
  | error error => simp [accepted] at verified
  | ok presented =>
    have same : presented = .auth issued := by
      simp only [validatePresented, claims, bind, Except.bind] at accepted
      cases checked : validateBoundJwt api now p.resource issued.bound.key .auth token issued.bound
      · simp [checked] at accepted
      · simpa [checked, pure, Except.pure] using accepted.symm
    subst presented
    simp only [accepted, Presented.common, Presented.bound] at verified
    by_cases issuer : issued.bound.identity.ps ≠ p.personServer
    · simp [issuer, throw, throwThe, MonadExceptOf.throw] at verified
    · cases active : checkRevoked r now issued.common.ref with
      | error error => simp [issuer, active] at verified
      | ok accepted =>
        cases http : validateHttp p api now req issued.bound.key p.additional .optional with
        | error error => simp [issuer, active, http] at verified
        | ok accepted => simpa [issuer, active, http] using verified.symm

/-- A successful completion carrying the token issued by an approved poll is
    for that approval's document and operation. The typed token equality is
    explicit, so the conclusion does not depend on uniqueness of `jti`. -/
theorem approval_binds_completed_call (p : Profile) (api : Interface f)
    (ps next : PersonServer f p) (issuedAt : Stamp) (poll : Request f) (pending : Name)
    (token : Jwt f) (expiresIn : Nat) (audit : Option Audit)
    (resource : Resource f p) (now : Time) (request : Request f) (a : AuthClaims f)
    (g : Grant) (job : Job f) (retry : Option (Call f))
    (issued : ApprovedPoll p api ps issuedAt poll pending next token expiresIn audit)
    (accepted : validateResourceCredential p api resource now request token = .ok (.auth a))
    (grant : a.grant = some g) (completed : CompletionAllowed api a g job retry) :
    ∃ approval ∈ ps.approvals.rows, approval.status = some .approve ∧
      approval.challenge.r3 = some job.document.reference ∧ approval.operation = job.call.operation ∧
      a.common.exp ≤ approval.presentedExpiry ∧
      ∀ actual ∈ retry, api.sameParameters actual job.document.call := by
  obtain ⟨agent, approval, ref, issued, _, present, _, _, _, approved, reference, _, _, _, claims, _, bound, _⟩ := issued
  have same := authorized_claims_are_presented p api resource now request token issued a claims accepted
  subst a
  obtain ⟨_, _, _, _, _, _, allowedGrant, _, _, _, expiry, _, _⟩ := bound
  have grantClaims : g = ⟨ref, ⟨approval.operation.vocabulary, [approval.operation.id]⟩, none⟩ :=
    Option.some.inj (grant.symm.trans allowedGrant)
  subst g
  obtain ⟨jobReference, _, _, _, _, operation, _, parameters⟩ := completed
  have matchingOperation : job.call.operation.vocabulary = approval.operation.vocabulary ∧
      job.call.operation.id = approval.operation.id := by
    simpa [approvedOperation, OperationSet.matches] using operation
  have operationEq : approval.operation = job.call.operation := by
    generalize approval.operation = proposed at matchingOperation ⊢
    generalize job.call.operation = actual at matchingOperation ⊢
    cases proposed
    cases actual
    exact Operation.mk.injEq .. |>.mpr ⟨matchingOperation.1.symm, matchingOperation.2.symm⟩
  exact ⟨approval, present, approved, jobReference ▸ reference, operationEq, expiry,
    fun actual included => (parameters actual included).2⟩

end AAuth

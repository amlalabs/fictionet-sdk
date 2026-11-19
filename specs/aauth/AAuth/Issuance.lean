module

public import AAuth.Proofs

@[expose] public section

namespace AAuth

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

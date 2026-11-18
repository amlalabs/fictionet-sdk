import AAuth.Agent

namespace AAuth

/-- The JWT checker refines these clauses over the parsed, authenticated envelope. -/
def JwtAccepted (api : Interface f) (now : Time) (kind : TokenKind) (metadata : Metadata)
    (j : Jwt f) : Prop :=
  let c := j.claims.common
  jwtShape kind metadata c ∧ api.validIssuer c.iss ∧ api.authenticJwt j ∧
    future now c.exp ∧ ((kind = .person ∨ kind = .auth) → lifetime 3600 c)

theorem jwt_check_exact (api : Interface f) (now : Time) (kind : TokenKind)
    (metadata : Metadata) (j : Jwt f) :
    validateJwt api now kind metadata j = .ok () ↔ JwtAccepted api now kind metadata j := by
  let c := j.claims.common
  haveI := api.issuerOK c.iss
  haveI := api.jwtOK j
  by_cases typ : c.typ = kind <;> by_cases dwk : c.dwk = metadata <;>
    by_cases alg : permittedAlgorithm c.alg <;> by_cases iss : api.validIssuer c.iss <;>
    by_cases sig : api.authenticJwt j <;> by_cases exp : future now c.exp <;>
    by_cases capped : kind = .person ∨ kind = .auth <;>
    by_cases dur : lifetime 3600 c <;>
    simp_all [validateJwt, JwtAccepted, jwtShape, c, future, lifetime]

/-- The resource-token handoff preserves the original context: subject, person server,
    tenant, mission digest, presented identifier and proof-of-possession thumbprint. -/
theorem challenge_copies_presented_context (p : Profile) (api : Interface f)
    (s : Stamp) (presented : Presented f) (r3 : Option R3Ref)
    (scope : Option f.Scope) (account : Option Name) :
    ∃ claims : ResourceClaims f,
      (makeChallenge p api s presented r3 scope account).claims = .resource claims ∧
      claims.aud = presented.bound.identity.ps ∧
      claims.identity = presented.bound.identity ∧ claims.presentedJti = presented.common.jti ∧
      claims.agentJkt = api.thumbprint presented.bound.key ∧ claims.r3 = r3 := by
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem grant_expiry_never_outlives_either (s : Stamp) (agent : AgentClaims)
    (presentedExpiry : Time) :
    grantExpiry s agent presentedExpiry ≤ agent.common.exp ∧
      grantExpiry s agent presentedExpiry ≤ presentedExpiry := by
  unfold grantExpiry
  exact ⟨Std.le_trans (Std.min_le_right ..) (Std.min_le_left ..),
    Std.le_trans (Std.min_le_right ..) (Std.min_le_right ..)⟩

theorem saturated_expiry_respects_duration (now : Time) (duration : Nat) :
    (expiresAt now duration).toNat ≤ now.toNat + duration := by
  rw [expiresAt, UInt64.toNat_ofNat']
  exact Nat.le_trans (Nat.mod_le ..) (Nat.min_le_left ..)

theorem revoked_ref_rejected (r : Resource f p) (now : Time) (ref : TokenRef)
    (revoked : isRevoked r.revoked now ref = true) :
    checkRevoked r now ref = .error .revokedJwt := by
  simp [checkRevoked, revoked]

theorem spent_grant_cannot_execute (p : Profile) (api : Interface f) (r : Resource f p)
    (s : Stamp) (a : AuthClaims f) (job : Job f) (retry : Option (Call f))
    (waiting : job.status = .waiting) (used : usedGrant r.jobs a.common.ref = true)
    (live : isLive s.now job.deadline = true) :
    consume p api r s a job retry = .error .gone := by
  simp [consume, waiting, used, live]

theorem completed_job_cannot_execute (p : Profile) (api : Interface f) (r : Resource f p)
    (s : Stamp) (a : AuthClaims f) (job : Job f) (retry : Option (Call f))
    (key : TokenRef) (exp retention : Time) (cached value : Name)
    (completed : job.status = .completed key exp retention cached) (next : Resource f p) :
    consume p api r s a job retry ≠ .ok (next, .result (.executed value)) := by
  simp only [consume, completed]
  split <;> simp

theorem execution_is_atomic (p : Profile) (api : Interface f) (r : Resource f p)
    (s : Stamp) (a : AuthClaims f) (job : Job f) (retry : Option (Call f))
    (next : Resource f p) (value : Name)
    (h : consume p api r s a job retry = .ok (next, .result (.executed value))) :
    job.status = .waiting ∧ isLive s.now job.deadline = true ∧
      usedGrant r.jobs a.common.ref = false ∧
      value = api.execute (retry.getD job.call) ∧
      ∃ retention, next.jobs = r.jobs.change
        (fun row => row.document.reference == job.document.reference)
        {job with status := .completed a.common.ref a.common.exp retention value} := by
  cases status : job.status with
  | expired => simp [consume, status] at h
  | completed key exp retention cached =>
    exact False.elim (completed_job_cannot_execute p api r s a job retry
      key exp retention cached value status next h)
  | waiting =>
    simp only [consume, status] at h
    split at h
    · simp at h
    · rename_i live
      split at h
      · contradiction
      · rename_i unused
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, by simpa using live, by simpa using unused, rfl, ⟨_, rfl⟩⟩

theorem execution_marks_grant_spent (p : Profile) (api : Interface f) (r : Resource f p)
    (s : Stamp) (a : AuthClaims f) (job : Job f) (retry : Option (Call f))
    (next : Resource f p) (value : Name) (present : job ∈ r.jobs.rows)
    (h : consume p api r s a job retry = .ok (next, .result (.executed value))) :
    usedGrant next.jobs a.common.ref = true := by
  obtain ⟨_, _, _, _, retention, jobs⟩ := execution_is_atomic p api r s a job retry next value h
  let updated : Job f := {job with status := .completed a.common.ref a.common.exp retention value}
  have recorded : updated ∈ next.jobs.rows := by
    rw [jobs]
    apply List.mem_map.mpr
    exact ⟨job, present, by simp [updated]⟩
  unfold usedGrant Table.find
  exact List.find?_isSome.mpr ⟨updated, recorded, by simp [updated]⟩

theorem live_grant_record_survives_tick (r : Resource f p) (now : Time) (job : Job f)
    (key : TokenRef) (exp retention : Time) (result : Name)
    (present : job ∈ r.jobs.rows) (completed : job.status = .completed key exp retention result)
    (live : now.toNat < exp.toNat) (parent : exp.toNat ≤ job.parentExpiry.toNat) :
    job ∈ (r.tick now).jobs.rows := by
  have beforeParent := Nat.lt_of_lt_of_le live parent
  simp [Resource.tick, Table.keep, List.mem_filter, present, completed, isLive, beforeParent]

/-- This is the resource-local check for an already authenticated per-call token.
    The retry branch must also match the held proposal's operation and parameters. -/
def CompletionAllowed (api : Interface f) (a : AuthClaims f) (g : Grant)
    (job : Job f) (retry : Option (Call f)) : Prop :=
  g.reference = job.document.reference ∧ a.bound.identity = job.identity ∧
    a.bound.key = job.signingKey ∧ a.account = job.account ∧
    a.common.exp.toNat ≤ job.parentExpiry.toNat ∧ approvedOperation g job.call.operation ∧
    acceptScope api a.scope job.call.operation = true ∧
    (∀ actual ∈ retry, actual.operation = job.call.operation ∧ api.sameParameters actual job.call)

theorem completion_check_sound (api : Interface f) (a : AuthClaims f) (g : Grant)
    (job : Job f) (retry : Option (Call f))
    (h : checkCompletion api a g job retry = .ok ()) :
    CompletionAllowed api a g job retry := by
  simp only [checkCompletion] at h
  split at h
  · contradiction
  · rename_i bind
    split at h
    · contradiction
    · rename_i allow
      simp at bind allow
      obtain ⟨href, hid, hkey, hacct, hexp⟩ := bind
      obtain ⟨hop, hscope⟩ := allow
      refine ⟨href, hid, hkey, hacct, hexp, hop, hscope, ?_⟩
      cases retry with
      | none => simp
      | some call =>
        haveI := api.parametersOK call job.call
        simp only at h
        simp only [Option.mem_def, Option.some.injEq]
        intro actual same
        subst actual
        split at h
        · contradiction
        · rename_i ok
          simpa using ok

theorem complete_refines_approved_execution (p : Profile) (api : Interface f)
    (r : Resource f p) (s : Stamp) (a : AuthClaims f) (g : Grant) (job : Job f)
    (retry : Option (Call f)) (next : Resource f p) (value : Name)
    (h : complete p api r s a g job retry = .ok (next, .result (.executed value))) :
    CompletionAllowed api a g job retry ∧ isRevoked r.revoked s.now job.base = false ∧
      job.status = .waiting ∧ isLive s.now job.deadline = true ∧
      usedGrant r.jobs a.common.ref = false := by
  cases check : checkCompletion api a g job retry with
  | error error => simp [complete, check, bind, Except.bind] at h
  | ok accepted =>
    cases accepted
    cases revoked : isRevoked r.revoked s.now job.base with
    | true => simp [complete, check, checkRevoked, revoked, bind, Except.bind] at h
    | false =>
      have executed := execution_is_atomic p api r s a job retry next value (by
        simpa [complete, check, checkRevoked, revoked, bind, Except.bind] using h)
      exact ⟨completion_check_sound api a g job retry check, rfl,
        executed.1, executed.2.1, executed.2.2.1⟩

end AAuth

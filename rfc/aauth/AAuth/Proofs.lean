module

public import AAuth.Machines

@[expose] public section

namespace AAuth

/- States no RFC rule: a property the proofs establish about the machines; states no rule of its own. -/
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
    simp_all [validateJwt, validateJwtClaims, validateExpiry, JwtAccepted, jwtShape, c,
      future, lifetime, bind, Except.bind]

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
    (s : Stamp) (a : AuthClaims f) (envelope : f.Jose) (job : Job f) (retry : Option (Call f))
    (waiting : job.status = .waiting) (used : usedGrant r.jobs a.common.ref = true)
    (live : isLive s.now job.deadline = true) :
    consume p api r s a envelope job retry = .error .gone := by
  simp [consume, consumeScanning, waiting, used, live, bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]

theorem completed_job_cannot_execute (p : Profile) (api : Interface f) (r : Resource f p)
    (s : Stamp) (a : AuthClaims f) (envelope : f.Jose) (job : Job f) (retry : Option (Call f))
    (key : TokenRef) (original : f.Jose) (exp retention : Time) (cached value : Name)
    (completed : job.status = .completed key original exp retention cached) (next : Resource f p) :
    consume p api r s a envelope job retry ≠ .ok (next, .result (.executed value)) := by
  simp only [consume, consumeScanning, completed]
  split <;> simp [pure, Except.pure]

/-- A completed proposal returns its retained result precisely to the same signed
    auth token, after the caller has passed the credential and proposal checks. -/
theorem retained_result_iff_same_token (p : Profile) (api : Interface f) (r : Resource f p)
    (s : Stamp) (a : AuthClaims f) (envelope : f.Jose) (job : Job f) (retry : Option (Call f))
    (key : TokenRef) (original : f.Jose) (exp retention : Time) (cached : Name)
    (completed : job.status = .completed key original exp retention cached) :
    consume p api r s a envelope job retry = .ok (r, .result (.retained cached)) ↔
      a.common.ref = key ∧ envelope = original ∧
        s.now.toNat ≤ retention.toNat := by
  simp only [consume, consumeScanning, completed]
  split
  · rename_i invalid
    constructor
    · intro returned
      contradiction
    · rintro ⟨sameKey, sameEnvelope, time⟩
      simp [sameKey, sameEnvelope, Nat.not_lt.mpr time] at invalid
  · simp_all [pure, Except.pure, not_or, Nat.not_lt]

theorem execution_is_atomic (p : Profile) (api : Interface f) (r : Resource f p)
    (s : Stamp) (a : AuthClaims f) (envelope : f.Jose) (job : Job f) (retry : Option (Call f))
    (next : Resource f p) (value : Name)
    (h : consume p api r s a envelope job retry = .ok (next, .result (.executed value))) :
    job.status = .waiting ∧ isLive s.now job.deadline = true ∧
      usedGrant r.jobs a.common.ref = false ∧
      value = api.execute (retry.getD job.call) ∧
      ∃ retention, next.jobs = r.jobs.change
        (fun row => row.document.reference == job.document.reference)
        {job with status := .completed a.common.ref envelope a.common.exp retention value} := by
  cases status : job.status with
  | expired => simp [consume, consumeScanning, status] at h
  | completed key original exp retention cached =>
    exact False.elim (completed_job_cannot_execute p api r s a envelope job retry
      key original exp retention cached value status next h)
  | waiting =>
    cases live : isLive s.now job.deadline <;> cases used : usedGrant r.jobs a.common.ref <;>
      simp [consume, consumeScanning, status, live, used, bind, Except.bind, pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, ⟨_, rfl⟩⟩

theorem execution_marks_grant_spent (p : Profile) (api : Interface f) (r : Resource f p)
    (s : Stamp) (a : AuthClaims f) (envelope : f.Jose) (job : Job f) (retry : Option (Call f))
    (next : Resource f p) (value : Name) (present : job ∈ r.jobs.rows)
    (h : consume p api r s a envelope job retry = .ok (next, .result (.executed value))) :
    usedGrant next.jobs a.common.ref = true := by
  obtain ⟨_, _, _, _, retention, jobs⟩ := execution_is_atomic p api r s a envelope job retry next value h
  let updated : Job f := {job with status := .completed a.common.ref envelope a.common.exp retention value}
  have recorded : updated ∈ next.jobs.rows := by
    rw [jobs]
    apply List.mem_map.mpr
    exact ⟨job, present, by simp [updated]⟩
  unfold usedGrant Table.find
  exact List.find?_isSome.mpr ⟨updated, recorded, by simp [updated]⟩

theorem live_grant_record_survives_tick (r : Resource f p) (now : Time) (job : Job f)
    (key : TokenRef) (original : f.Jose) (exp retention : Time) (result : Name)
    (present : job ∈ r.jobs.rows) (completed : job.status = .completed key original exp retention result)
    (live : now.toNat < exp.toNat) (parent : exp.toNat ≤ job.parentExpiry.toNat) :
    job ∈ (r.tick now).jobs.rows := by
  have beforeParent := Nat.lt_of_lt_of_le live parent
  simp [Resource.tick, Table.keep, List.mem_filter, present, Job.retainedAt, completed, isLive, beforeParent]

/- States no RFC rule: a property the proofs establish about the machines; states no rule of its own. -/
/-- The completed row records the issuer-scoped identifier and the expiry
    of the executed grant, bounded by the associated parent credential. -/
def RecordedGrant (jobs : Table (Job f) n) (key : TokenRef) (exp : Time) : Prop :=
  ∃ (job : Job f) (original : f.Jose) (retention : Time) (result : Name), job ∈ jobs.rows ∧
    job.status = .completed key original exp retention result ∧ exp.toNat ≤ job.parentExpiry.toNat

/- States no RFC rule: a property the proofs establish about the machines; states no rule of its own. -/
/-- This is the resource-local check for an already authenticated per-call token.
    The retry branch must also match the held proposal's operation and parameters. -/
def CompletionAllowed (api : Interface f) (a : AuthClaims f) (g : Grant)
    (job : Job f) (retry : Option (Call f)) : Prop :=
  g.reference = job.document.reference ∧ a.bound.identity = job.identity ∧
    a.bound.key = job.signingKey ∧ a.account = job.account ∧
    a.common.exp.toNat ≤ job.parentExpiry.toNat ∧ approvedOperation g job.call.operation ∧
    acceptScope api a.scope job.call.operation = true ∧
    (∀ actual ∈ retry,
      actual.operation = job.document.call.operation ∧ api.sameParameters actual job.document.call)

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
        haveI := api.parametersOK call job.document.call
        simp only at h
        simp only [Option.mem_def, Option.some.injEq]
        intro actual same
        subst actual
        split at h
        · contradiction
        · rename_i ok
          simpa using ok

theorem complete_refines_approved_execution (p : Profile) (api : Interface f)
    (r : Resource f p) (s : Stamp) (a : AuthClaims f) (envelope : f.Jose) (g : Grant) (job : Job f)
    (retry : Option (Call f)) (next : Resource f p) (value : Name)
    (h : complete p api r s a envelope g job retry = .ok (next, .result (.executed value))) :
    CompletionAllowed api a g job retry ∧ isRevoked r.revoked s.now job.base = false ∧
      job.status = .waiting ∧ isLive s.now job.deadline = true ∧
      usedGrant r.jobs a.common.ref = false := by
  cases check : checkCompletion api a g job retry with
  | error error => simp [complete, completeScanning, check, bind, Except.bind] at h
  | ok accepted =>
    cases accepted
    cases revoked : isRevoked r.revoked s.now job.base with
    | true => simp [complete, completeScanning, check, checkRevoked, revoked, bind, Except.bind] at h
    | false =>
      have executed := execution_is_atomic p api r s a envelope job retry next value (by
        simpa [complete, completeScanning, consume_unmetered, check, checkRevoked, revoked,
          bind, Except.bind] using h)
      exact ⟨completion_check_sound api a g job retry check, rfl,
        executed.1, executed.2.1, executed.2.2.1⟩

/-- A completed invocation records its use in the same transition that executes it. -/
theorem complete_execution_records (p : Profile) (api : Interface f)
    (r : Resource f p) (s : Stamp) (a : AuthClaims f) (envelope : f.Jose) (g : Grant) (job : Job f)
    (retry : Option (Call f)) (next : Resource f p) (value : Name)
    (present : job ∈ r.jobs.rows)
    (h : complete p api r s a envelope g job retry = .ok (next, .result (.executed value))) :
    value = api.execute (retry.getD job.call) ∧ usedGrant next.jobs a.common.ref = true ∧
    RecordedGrant next.jobs a.common.ref a.common.exp ∧ usedGrant r.jobs a.common.ref = false := by
  obtain ⟨allowed, activeParent, _, _, unused⟩ :=
    complete_refines_approved_execution p api r s a envelope g job retry next value h
  have consumed : consume p api r s a envelope job retry = .ok (next, .result (.executed value)) := by
    cases check : checkCompletion api a g job retry with
    | error error => simp [complete, completeScanning, check, bind, Except.bind] at h
    | ok accepted =>
      cases accepted
      simpa [complete, completeScanning, consume_unmetered, check, checkRevoked, activeParent,
        bind, Except.bind] using h
  obtain ⟨_, _, _, result, retention, jobs⟩ :=
    execution_is_atomic p api r s a envelope job retry next value consumed
  let recorded : Job f := {job with status := .completed a.common.ref envelope a.common.exp retention value}
  refine ⟨result, execution_marks_grant_spent p api r s a envelope job retry next value present consumed,
    ⟨recorded, envelope, retention, value, ?_, rfl, allowed.2.2.2.2.1⟩, unused⟩
  rw [jobs]
  exact List.mem_map.mpr ⟨job, present, by simp [recorded]⟩

theorem executed_resource_reply (p : Profile) (api : Interface f)
    (r after : Resource f p) (s : Stamp) (req : Request f) (value : Name)
    (executed : Resource.step p api r s req = (after, .result (.executed value))) :
    resourceAction p api (r.tick s.now) s req = .ok (after, .result (.executed value)) := by
  change (match resourceAction p api (r.tick s.now) s req with
    | .ok reply => reply
    | .error error => (r.tick s.now, .failed error)) = (after, .result (.executed value)) at executed
  cases h : resourceAction p api (r.tick s.now) s req with
  | error error => simp [h] at executed
  | ok reply => exact congrArg Except.ok (by simpa only [h] using executed)

/-- A fresh result at the held-resource poll entry point comes from a verified
    auth token and the matching live proposal. The result is for the held call,
    and the returned state records the grant as used. -/
theorem held_poll_execution_refines (p : Profile) (api : Interface f)
    (r after : Resource f p) (s : Stamp) (req : Request f) (pending value : Name)
    (poll : req.body = .resourcePoll pending)
    (executed : Resource.step p api r s req = (after, .result (.executed value))) :
    ∃ (token : Jwt f) (a : AuthClaims f) (g : Grant) (ready : Resource f p) (job : Job f),
      jwtKey req = .ok token ∧
      validateResourceCredential p api (r.tick s.now) s.now req token = .ok (.auth a) ∧
      a.grant = some g ∧
      rememberSubject (r.tick s.now) a.bound.identity = .ok ready ∧
      job ∈ ready.jobs.rows ∧ job.delivery = .hold202 ∧ job.pending = pending ∧
      CompletionAllowed api a g job none ∧ isRevoked ready.revoked s.now job.base = false ∧
      job.status = .waiting ∧ isLive s.now job.deadline = true ∧
      value = api.execute job.call ∧ usedGrant after.jobs a.common.ref = true ∧
      RecordedGrant after.jobs a.common.ref a.common.exp ∧ usedGrant ready.jobs a.common.ref = false := by
  let live := r.tick s.now
  have action := executed_resource_reply p api r after s req value executed
  change resourceAction p api live s req = _ at action
  simp only [resourceAction, resourceActionScanning, unmetered_visit_then, unmetered_except,
    credential_unmetered, subject_unmetered, poll] at action
  split at action
  · contradiction
  · split at action
    · contradiction
    · cases tokenCheck : jwtKey req with
      | error error => simp [tokenCheck, bind, Except.bind] at action
      | ok token =>
        cases cred : validateResourceCredential p api live s.now req token with
        | error error => simp [tokenCheck, cred, bind, Except.bind] at action
        | ok credential =>
          cases credential with
          | person person => simp [tokenCheck, cred, bind, Except.bind] at action
          | auth auth =>
            cases saved : rememberSubject live auth.bound.identity with
            | error error => simp [tokenCheck, cred, saved, bind, Except.bind] at action
            | ok ready =>
              cases grantEq : auth.grant with
              | none => simp [tokenCheck, cred, saved, grantEq, bind, Except.bind] at action
              | some g =>
                cases lookup : ready.jobs.find
                    (fun row => row.delivery == .hold202 && row.pending == pending) with
                | none =>
                  simp only [tokenCheck, cred, saved, grantEq, lookup, bind, Except.bind] at action
                  split at action <;> contradiction
                | some job =>
                  simp only [tokenCheck, cred, saved, grantEq, bind, Except.bind] at action
                  have completed : complete p api ready s auth token.jose g job none =
                      .ok (after, .result (.executed value)) := by
                    split at action
                    · contradiction
                    · rw [lookup] at action
                      exact action
                  have present := List.mem_of_find?_eq_some lookup
                  have selected := List.find?_some lookup
                  obtain ⟨hold, location⟩ : job.delivery = .hold202 ∧ job.pending = pending := by
                    simpa using selected
                  obtain ⟨allowed, activeParent, waiting, deadline, _⟩ :=
                    complete_refines_approved_execution p api ready s auth token.jose g job none after value completed
                  obtain ⟨result, spent, recorded, unused⟩ :=
                    complete_execution_records p api ready s auth token.jose g job none after value present completed
                  exact ⟨token, auth, g, ready, job, rfl, cred, grantEq, saved, present,
                    hold, location, allowed, activeParent, waiting, deadline, result, spent, recorded, unused⟩

/-- Sections 9.1 and 10.2 of R3 distinguish a class grant from a stored proposal.
    Here a per-call token is one whose R3 reference differs from the class reference. -/
theorem retried_call_execution_refines (p : Profile) (api : Interface f)
    (r after : Resource f p) (s : Stamp) (req : Request f) (call : Call f)
    (token : Jwt f) (a : AuthClaims f) (g : Grant) (value : Name)
    (invoke : req.body = .invoke call) (presented : jwtKey req = .ok token)
    (verified : validateResourceCredential p api (r.tick s.now) s.now req token = .ok (.auth a))
    (grant : a.grant = some g) (perCall : p.classReference ≠ some g.reference)
    (executed : Resource.step p api r s req = (after, .result (.executed value))) :
    ∃ (ready : Resource f p) (job : Job f),
      rememberSubject (r.tick s.now) a.bound.identity = .ok ready ∧
      job ∈ ready.jobs.rows ∧ job.delivery = .retry401 ∧
      CompletionAllowed api a g job (some call) ∧ isRevoked ready.revoked s.now job.base = false ∧
      job.status = .waiting ∧ isLive s.now job.deadline = true ∧
      value = api.execute call ∧ usedGrant after.jobs a.common.ref = true ∧
      RecordedGrant after.jobs a.common.ref a.common.exp ∧ usedGrant ready.jobs a.common.ref = false := by
  have action := executed_resource_reply p api r after s req value executed
  simp only [resourceAction, resourceActionScanning, unmetered_visit_then, unmetered_except,
    credential_unmetered, subject_unmetered, invoke] at action
  split at action
  · contradiction
  · simp only [presented, verified, bind, Except.bind] at action
    cases saved : rememberSubject (r.tick s.now) a.bound.identity with
    | error error => simp [saved] at action
    | ok ready =>
      simp only [saved] at action
      split at action
      · contradiction
      · simp only [grant] at action
        split at action
        · contradiction
        · split at action
          · rename_i job lookup
            split at action
            · contradiction
            · rename_i delivery
              have present := List.mem_of_find?_eq_some lookup
              obtain ⟨allowed, activeParent, waiting, deadline, _⟩ :=
                complete_refines_approved_execution p api ready s a token.jose g job (some call) after value action
              obtain ⟨result, spent, recorded, unused⟩ :=
                complete_execution_records p api ready s a token.jose g job (some call) after value present action
              exact ⟨ready, job, rfl, present, by simpa using delivery, allowed, activeParent,
                waiting, deadline, result, spent, recorded, unused⟩
          · contradiction

end AAuth

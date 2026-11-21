module

public import AAuth.Origin

@[expose] public section

namespace AAuth

variable {f : Formats} {p : Profile}

/- States no RFC rule: history relation used by the proofs; states no rule of its own. -/
/-- Resource proposals have distinct references while they occupy the table. -/
def DistinctProposals (jobs : Table (Job f) n) : Prop :=
  ∀ a : Job f, a ∈ jobs.rows → ∀ b : Job f, b ∈ jobs.rows →
    a.document.reference = b.document.reference → a = b

/- States no RFC rule: history relation used by the proofs; states no rule of its own. -/
private inductive JobUpdate {f : Formats} {n : Nat} :
    Table (Job f) n → Table (Job f) n → Prop where
  | same (rows : Table (Job f) n) : JobUpdate rows rows
  | insert (old next : Table (Job f) n) (job : Job f) :
    next.rows = job :: old.rows →
    (∀ row : Job f, row ∈ old.rows → row.document.reference ≠ job.document.reference) →
    JobUpdate old next
  | settle (old : Table (Job f) n) (job : Job f) (status : WorkState f) :
    job ∈ old.rows → job.status = .waiting →
    JobUpdate old (old.change (fun row => row.document.reference == job.document.reference)
      {job with status})

private theorem JobUpdate.distinct {old next : Table (Job f) n}
    (change : JobUpdate old next) (distinct : DistinctProposals old) :
    DistinctProposals next := by
  cases change with
  | same => exact distinct
  | insert next job rows fresh =>
    intro a aMem b bMem ref
    rw [rows, List.mem_cons] at aMem bMem
    rcases aMem with rfl | aMem <;> rcases bMem with rfl | bMem
    · rfl
    · exact False.elim (fresh b bMem ref.symm)
    · exact False.elim (fresh a aMem ref)
    · exact distinct a aMem b bMem ref
  | settle job status _ _ =>
    intro a aMem b bMem ref
    simp only [Table.change, List.mem_map] at aMem bMem
    obtain ⟨a, aMem, rfl⟩ := aMem
    obtain ⟨b, bMem, rfl⟩ := bMem
    have unchanged (row : Job f) :
        (if row.document.reference == job.document.reference then {job with status} else row
          : Job f).document.reference = row.document.reference := by
      split <;> simp_all
    rw [unchanged, unchanged] at ref
    rw [distinct a aMem b bMem ref]

private theorem JobUpdate.keeps_completed {old next : Table (Job f) n} (change : JobUpdate old next)
    (distinct : DistinctProposals old) (row : Job f) (member : row ∈ old.rows)
    (status : row.status = .completed key original exp retention value) : row ∈ next.rows := by
  cases change with
  | same => exact member
  | insert _ _ rows _ => rw [rows]; exact List.mem_cons_of_mem _ member
  | settle job _ selected waiting =>
    have different : row.document.reference ≠ job.document.reference := by
      intro same
      have equal := congrArg Job.status (distinct row member job selected same)
      rw [status, waiting] at equal
      contradiction
    exact List.mem_map.mpr ⟨row, member, by simp [different]⟩

private theorem tick_distinct (r : Resource f p) (now : Time) (distinct : DistinctProposals r.jobs) :
    DistinctProposals (r.tick now).jobs :=
  fun _ aMem _ bMem same => distinct _ (List.mem_filter.mp aMem).1 _ (List.mem_filter.mp bMem).1 same

private theorem subject_jobs (r ready : Resource f p) (identity : Identity)
    (h : rememberSubject r identity = .ok ready) : ready.jobs = r.jobs := by
  simp only [rememberSubject, rememberSubjectScanning, unmetered_visit_then] at h
  split at h
  · cases h; rfl
  · cases add : r.subjects.add identity.subject <;> simp [add, bind, Except.bind, pure, Except.pure] at h
    subst ready
    rfl

private theorem after_subject {r ready next : Resource f p} {identity : Identity}
    (saved : rememberSubject r identity = .ok ready) (update : JobUpdate ready.jobs next.jobs) :
    JobUpdate r.jobs next.jobs := subject_jobs r ready identity saved ▸ update

private theorem subject_reply {r ready next : Resource f p} {identity : Identity}
    {reply sent : ResourceReply f} (saved : rememberSubject r identity = .ok ready)
    (h : (Except.ok (ready, sent) : Except Error _) = .ok (next, reply)) :
    JobUpdate r.jobs next.jobs := by
  cases h
  exact after_subject saved (.same _)

private theorem added_jobs (api : Interface f) (r next : Resource f p) (s : Stamp)
    (a : AuthClaims f) (call : Call f) (delivery : Delivery) (reply : ResourceReply f)
    (h : addProposal p api r s a call delivery = .ok (next, reply)) : JobUpdate r.jobs next.jobs := by
  simp only [addProposal, addProposalScanning, unmetered_except, unmetered_visit_then] at h
  split at h <;> try contradiction
  rename_i document _
  cases valid : checkDocument api document.reference document <;> simp [valid, bind, Except.bind] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i fresh
  split at h <;> try contradiction
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.1]
  rename_i jobs add
  have addRows (row : Job f) (added : r.jobs.add row = .ok jobs) :
      jobs.rows = row :: r.jobs.rows := by
    simp only [Table.add] at added
    split at added <;> first | cases added; rfl | contradiction
  have rows := addRows _ add
  apply JobUpdate.insert _ _ _ rows
  intro row member same
  have found : (r.jobs.find fun row => row.document.reference.digest == document.reference.digest ||
      row.document.reference.uri == document.reference.uri ||
      (delivery == .hold202 && row.delivery == .hold202 && row.pending == s.pending)).isSome := by
    exact List.find?_isSome.mpr ⟨row, member, by simp [same]⟩
  exact fresh found

private theorem completed_jobs (api : Interface f) (r next : Resource f p) (s : Stamp)
    (a : AuthClaims f) (envelope : f.Jose) (g : Grant) (job : Job f) (retry : Option (Call f))
    (reply : ResourceReply f)
    (member : job ∈ r.jobs.rows)
    (h : complete p api r s a envelope g job retry = .ok (next, reply)) : JobUpdate r.jobs next.jobs := by
  cases checked : checkCompletion api a g job retry <;>
    simp [complete, completeScanning, checked, bind, Except.bind] at h
  cases parent : checkRevoked r s.now job.base <;> simp [parent] at h
  simp only [consumeScanning] at h
  cases status : job.status <;> simp only [status] at h
  · split at h
    · cases h
      exact .settle _ _ _ member status
    · split at h <;> try contradiction
      cases h
      exact .settle _ _ _ member status
  · contradiction
  · split at h <;> try contradiction
    cases h
    exact .same _

private theorem authorized_jobs (api : Interface f) (r next : Resource f p) (s : Stamp)
    (req : Request f) (requested : Option OperationSet) (scope : Option f.Scope)
    (account : Option Name) (reply : ResourceReply f)
    (h : authorizeResource p api r s req requested scope account = .ok (next, reply)) :
    JobUpdate r.jobs next.jobs := by
  simp only [authorizeResource, authorizeResourceScanning, credential_unmetered, subject_unmetered,
    unmetered_except, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' first
    | contradiction
    | (rename (rememberSubject r _ = .ok _) => saved
       exact subject_reply saved h)
    | split at h

set_option maxHeartbeats 600000 in
private theorem action_jobs (api : Interface f) (r next : Resource f p) (s : Stamp)
    (req : Request f) (reply : ResourceReply f)
    (h : resourceAction p api r s req = .ok (next, reply)) : JobUpdate r.jobs next.jobs := by
  simp only [resourceAction, resourceActionScanning, credential_unmetered, subject_unmetered,
    complete_unmetered, unmetered_visits, unmetered_except, bind, Except.bind,
    pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h <;> try contradiction
  cases body : req.body <;> simp only [body] at h
  case revoke notice =>
    cases revoked : (receiveRevocationScanning p api r s req notice : Except Error _) with
    | error error => simp [revoked] at h
    | ok updated =>
      simp [revoked] at h
      rw [← h.1]
      simp only [receiveRevocationScanning, revocation_unmetered,
        bind, Except.bind, pure, Except.pure] at revoked
      split at revoked <;> try contradiction
      cases revoked
      exact .same _
  case fetch uri =>
    repeat' first | contradiction | (cases h; exact .same _) | split at h
  case authorize scope account => exact authorized_jobs api r next s req none scope account reply h
  case authorizeOperations ops scope account =>
    exact authorized_jobs api r next s req (some ops) scope account reply h
  case invoke call =>
    repeat' first | contradiction | split at h
    all_goals
      rename (rememberSubject r _ = .ok _) => saved
      first
      | exact subject_reply saved h
      | exact after_subject saved (added_jobs api _ next s _ _ _ reply h)
      | rename (Table.find _ _ = some (_ : Job f)) => selected
        exact after_subject saved (completed_jobs api _ next s _ _ _ _ (some call) reply
          (List.mem_of_find?_eq_some selected) h)
  case resourcePoll pending =>
    repeat' first | contradiction | split at h
    rename (rememberSubject r _ = .ok _) => saved
    rename (Table.find _ _ = some (_ : Job f)) => selected
    exact after_subject saved (completed_jobs api _ next s _ _ _ _ none reply
      (List.mem_of_find?_eq_some selected) h)
  all_goals contradiction

private theorem step_jobs (api : Interface f) (r : Resource f p) (s : Stamp) (req : Request f) :
    JobUpdate (r.tick s.now).jobs (r.step p api s req).1.jobs := by
  cases accepted : resourceAction p api (r.tick s.now) s req with
  | error error => simpa only [Resource.step, accepted] using JobUpdate.same (r.tick s.now).jobs
  | ok result =>
    obtain ⟨after, reply⟩ := result
    simpa only [Resource.step, accepted] using action_jobs api _ after s req reply accepted

private theorem scheduled_jobs (api : Interface f) (before after : Servers f p) (s : Stamp)
    (event : ServerEvent f) (reply : Option (ServerReply f))
    (step : before.step p api s event = .ok (after, reply)) :
    after.now = s.now ∧ JobUpdate (before.resource.tick s.now).jobs after.resource.jobs := by
  simp only [Servers.step] at step
  split at step
  · contradiction
  · cases event with
    | tick =>
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj step)
      exact ⟨rfl, .same _⟩
    | decide pending decision =>
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj step)
      exact ⟨rfl, .same _⟩
    | deliver outbound =>
      cases outbound with
      | person req =>
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj step)
        exact ⟨rfl, .same _⟩
      | resource req =>
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj step)
        exact ⟨rfl, step_jobs api before.resource s req⟩

variable {api : Interface f} {initial final : Servers f p}
variable {entries : List (ServerTransition f p)}

theorem ServerHistory.distinct_proposals (history : ServerHistory api initial entries final)
    (distinct : DistinctProposals initial.resource.jobs) : DistinctProposals final.resource.jobs := by
  induction history with
  | empty => exact distinct
  | deliver entry rest last step tail ih =>
    have update := (scheduled_jobs api _ _ _ _ _ step).2
    exact ih (update.distinct (tick_distinct entry.before.resource entry.stamp.now distinct))

theorem ServerHistory.empty_distinct_proposals (history : ServerHistory api ({} : Servers f p) entries final) :
    DistinctProposals final.resource.jobs :=
  history.distinct_proposals (by simp [DistinctProposals, Table.empty])

/-- A completed grant is recorded across timer steps and unrelated requests
    throughout a finite history ending before the grant expires. -/
theorem ServerHistory.keeps_live_grant (history : ServerHistory api initial entries final)
    (distinct : DistinctProposals initial.resource.jobs) (key : TokenRef) (expiry : Time)
    (spent : RecordedGrant initial.resource.jobs key expiry) (live : future final.now expiry) :
    RecordedGrant final.resource.jobs key expiry := by
  induction history with
  | empty => exact spent
  | deliver entry rest last step tail ih =>
    obtain ⟨time, update⟩ := scheduled_jobs api _ _ _ _ _ step
    have distinctTick := tick_distinct entry.before.resource entry.stamp.now distinct
    obtain ⟨job, envelope, retention, value, member, completed, parent⟩ := spent
    have beforeExpiry : future entry.stamp.now expiry := by
      rw [← time]
      exact Nat.lt_of_le_of_lt tail.monotone live
    have kept := live_grant_record_survives_tick entry.before.resource entry.stamp.now
      job key envelope expiry retention value member completed beforeExpiry parent
    exact ih (update.distinct distinctTick)
      ⟨job, envelope, retention, value, update.keeps_completed distinctTick job kept completed,
        completed, parent⟩ live

private theorem recorded_is_used (r : Resource f p) (now expiry : Time) (key : TokenRef)
    (spent : RecordedGrant r.jobs key expiry) (live : future now expiry) :
    usedGrant (r.tick now).jobs key = true := by
  obtain ⟨job, envelope, retention, value, member, completed, parent⟩ := spent
  have kept := live_grant_record_survives_tick r now
    job key envelope expiry retention value member completed live parent
  exact List.find?_isSome.mpr ⟨job, kept, by simp [completed]⟩

private theorem validated_token_live (api : Interface f) (now : Time) (aud : Name) (key : Key)
    (token : Jwt f) (a : AuthClaims f)
    (accepted : validatePresented api now aud key token = .ok (.auth a)) : future now a.common.exp := by
  cases claims : token.claims <;> simp only [validatePresented, claims, bind, Except.bind,
    pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at accepted
  case person person => repeat' first | contradiction | split at accepted | cases accepted
  case auth issued =>
    cases checked : validateBoundJwt api now aud key .auth token issued.bound with
    | error error => simp [checked] at accepted
    | ok _ =>
      have same : issued = a := by simpa [checked] using accepted
      subst a
      by_cases live : now.toNat < issued.common.exp.toNat
      · exact live
      · cases jwt : validateJwtClaims api .auth .person token <;>
          cases binding : validateBinding api aud key issued.bound <;>
          by_cases issuer : issued.common.iss = issued.bound.identity.ps <;>
          simp [validateBoundJwt, claims, Claims.common, jwt, binding, issuer,
            validateExpiry, live, bind, Except.bind] at checked
  all_goals contradiction

private theorem accepted_token_live (api : Interface f) (r : Resource f p)
    (now : Time) (req : Request f) (token : Jwt f) (a : AuthClaims f)
    (verified : validateResourceCredential p api r now req token = .ok (.auth a)) :
    future now a.common.exp := by
  simp only [validateResourceCredential, validateResourceCredentialScanning, unmetered_visits,
    unmetered_except, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at verified
  repeat' first
    | contradiction
    | (cases verified; apply validated_token_live api now p.resource _ token; assumption)
    | split at verified

/- States no RFC rule: history relation used by the proofs; states no rule of its own. -/
/-- An authenticated per-call presentation uses either a held URL or an
    invocation retry carrying a proposal reference in place of a class grant. -/
def PerCallPresentation (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) (a : AuthClaims f) : Prop :=
  ∃ token, jwtKey req = .ok token ∧
    validateResourceCredential p api (r.tick s.now) s.now req token = .ok (.auth a) ∧
    ((∃ pending, req.body = .resourcePoll pending) ∨
      (∃ call grant, req.body = .invoke call ∧ a.grant = some grant ∧
        p.classReference ≠ some grant.reference))

theorem PerCallPresentation.execution_records_grant (api : Interface f) (r after : Resource f p)
    (s : Stamp) (req : Request f) (a : AuthClaims f) (value : Name)
    (presented : PerCallPresentation api r s req a)
    (executed : r.step p api s req = (after, .result (.executed value))) :
    RecordedGrant after.jobs a.common.ref a.common.exp ∧
    usedGrant (r.tick s.now).jobs a.common.ref = false ∧ future s.now a.common.exp := by
  obtain ⟨token, key, verified, poll | retry⟩ := presented
  · obtain ⟨pending, body⟩ := poll
    obtain ⟨polled, claims, _, ready, _, signed, accepted, _, saved, _, _, _, _, _, _, _, _, _,
      recorded, unused⟩ := held_poll_execution_refines p api r after s req pending value body executed
    have sameToken := Except.ok.inj (signed.symm.trans key)
    subst polled
    have sameClaims := Presented.auth.inj (Except.ok.inj (accepted.symm.trans verified))
    subst claims
    rw [subject_jobs _ ready _ saved] at unused
    exact ⟨recorded, unused, accepted_token_live api _ s.now req token a verified⟩
  · obtain ⟨call, grant, body, bound, perCall⟩ := retry
    obtain ⟨ready, _, saved, _, _, _, _, _, _, _, _, recorded, unused⟩ :=
      retried_call_execution_refines p api r after s req call token a grant value
        body key verified bound perCall executed
    rw [subject_jobs _ ready _ saved] at unused
    exact ⟨recorded, unused, accepted_token_live api _ s.now req token a verified⟩

/-- A later presentation of an executed grant cannot execute, on either
    delivery route, after any finite sequence of admitted server events. -/
theorem ServerHistory.no_second_per_call_execution (history : ServerHistory api initial entries final)
    (distinct : DistinctProposals initial.resource.jobs)
    (a : AuthClaims f) (spent : RecordedGrant initial.resource.jobs a.common.ref a.common.exp)
    (after : Resource f p) (s : Stamp) (req : Request f) (value : Name)
    (clock : final.now.toNat ≤ s.now.toNat)
    (presented : PerCallPresentation api final.resource s req a) :
    final.resource.step p api s req ≠ (after, .result (.executed value)) := by
  intro executed
  obtain ⟨_, unused, live⟩ := presented.execution_records_grant api final.resource after s req a value executed
  have kept := history.keeps_live_grant distinct a.common.ref a.common.exp spent (Nat.lt_of_le_of_lt clock live)
  have used := recorded_is_used final.resource s.now a.common.exp a.common.ref kept live
  rw [used] at unused
  contradiction

/-- Any two successful executions of the same authenticated per-call claims
    in a monotone schedule would violate the resource's single-use check. -/
theorem ServerHistory.per_call_executes_at_most_once (history : ServerHistory api initial entries final)
    (before : Servers f p) (first last : Stamp) (firstReq lastReq : Request f)
    (firstValue lastValue : Name) (a : AuthClaims f) (after : Resource f p)
    (distinct : DistinctProposals before.resource.jobs)
    (firstPresentation : PerCallPresentation api before.resource first firstReq a)
    (lastPresentation : PerCallPresentation api final.resource last lastReq a)
    (firstStep : before.step p api first (.deliver (.resource firstReq)) =
      .ok (initial, some (.resource (.result (.executed firstValue)))))
    (clock : final.now.toNat ≤ last.now.toNat) :
    final.resource.step p api last lastReq ≠ (after, .result (.executed lastValue)) := by
  have update := (scheduled_jobs api _ _ _ _ _ firstStep).2
  have firstExecution : before.resource.step p api first firstReq =
      (initial.resource, .result (.executed firstValue)) := by
    simp only [Servers.step] at firstStep
    split at firstStep
    · contradiction
    · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq, ServerReply.resource.injEq] at firstStep
      exact Prod.ext (congrArg Servers.resource firstStep.1) firstStep.2
  have spent := (firstPresentation.execution_records_grant api _ _ _ _ _ _ firstExecution).1
  exact history.no_second_per_call_execution
    (update.distinct (tick_distinct before.resource first.now distinct))
    a spent after last lastReq lastValue clock lastPresentation

end AAuth

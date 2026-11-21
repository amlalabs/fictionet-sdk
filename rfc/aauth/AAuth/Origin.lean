module

public import AAuth.Issuance
public import AAuth.Trace

@[expose] public section

namespace AAuth

variable {f : Formats} {p : Profile}

/- States no RFC rule: history relation used by the proofs; states no rule of its own. -/
structure ServerTransition (f : Formats) (p : Profile) where
  before : Servers f p
  stamp : Stamp
  event : ServerEvent f
  after : Servers f p
  reply : Option (ServerReply f)

/- States no RFC rule: history relation used by the proofs; states no rule of its own. -/
/-- A chronological finite history, with an actual scheduler step at each entry. -/
inductive ServerHistory (api : Interface f) :
    Servers f p → List (ServerTransition f p) → Servers f p → Prop where
  | empty (state) : ServerHistory api state [] state
  | deliver (entry : ServerTransition f p) (rest : List (ServerTransition f p)) (last) :
    entry.before.step p api entry.stamp entry.event = .ok (entry.after, entry.reply) →
    ServerHistory api entry.after rest last →
    ServerHistory api entry.before (entry :: rest) last

variable {api : Interface f} {initial final : Servers f p}
variable {entries : List (ServerTransition f p)}

/-- Every successful finite run admits a history carrying the actual replies. -/
theorem Servers.run_has_history (inputs : List (Stamp × ServerEvent f))
    (ran : Servers.run p api initial inputs = .ok final) :
    ∃ entries, ServerHistory api initial entries final := by
  induction inputs generalizing initial with
  | nil =>
    simp only [Servers.run, Except.ok.injEq] at ran
    subst final
    exact ⟨[], .empty initial⟩
  | cons input inputs ih =>
    obtain ⟨stamp, event⟩ := input
    simp only [Servers.run, bind, Except.bind] at ran
    cases step : initial.step p api stamp event with
    | error reason => simp [step] at ran
    | ok transition =>
      obtain ⟨next, reply⟩ := transition
      obtain ⟨rest, later⟩ := ih (by simpa only [step] using ran)
      let entry : ServerTransition f p := ⟨initial, stamp, event, next, reply⟩
      exact ⟨entry :: rest, .deliver entry rest final step later⟩

theorem ServerHistory.transition (history : ServerHistory api initial entries final)
    (entry : ServerTransition f p) (present : entry ∈ entries) :
    entry.before.step p api entry.stamp entry.event = .ok (entry.after, entry.reply) := by
  induction history with
  | empty => simp at present
  | deliver first rest last step _ ih =>
    rcases List.mem_cons.mp present with same | later
    · subst entry
      exact step
    · exact ih later

theorem ServerHistory.monotone (history : ServerHistory api initial entries final) :
    initial.now.toNat ≤ final.now.toNat := by
  induction history with
  | empty => exact Nat.le_refl _
  | deliver first rest last step _ ih =>
    exact Nat.le_trans
      (scheduling_never_rewinds p api first.before first.after first.stamp first.event first.reply step)
      ih

theorem ServerHistory.time (history : ServerHistory api initial entries final)
    (entry : ServerTransition f p) (present : entry ∈ entries) :
    entry.stamp.now.toNat ≤ final.now.toNat := by
  induction history with
  | empty => simp at present
  | deliver first rest last step tail ih =>
    rcases List.mem_cons.mp present with same | later
    · subst entry
      have time : first.after.now = first.stamp.now := by
        simp only [Servers.step] at step
        split at step
        · contradiction
        · split at step <;>
            exact (congrArg (fun r : Servers f p × Option (ServerReply f) => r.1.now)
              (Except.ok.inj step)).symm
      rw [← time]
      exact tail.monotone
    · exact ih later

/- States no RFC rule: history relation used by the proofs; states no rule of its own. -/
/-- The wire boundary traces a verified per-call presentation to a preceding
    reply on the corresponding Person Server's approval poll. Imported class
    tokens are outside this contract. Equality covers the envelope and every
    parsed claim, including the issuer and key, so a matching ID alone is
    insufficient. The finite prefix is a proof input, separate from server state. -/
def GrantOrigin (entries : List (ServerTransition f p)) (token : Jwt f) : Prop :=
  ∃ (entry : ServerTransition f p) (poll : Request f) (pending : Name)
      (expiresIn : Nat) (audit : Option Audit),
    entry ∈ entries ∧ entry.event = .deliver (.person poll) ∧
    poll.body = .personPoll pending ∧ entry.reply = some (.person (.issued token expiresIn audit))

/- States no RFC rule: history relation used by the proofs; states no rule of its own. -/
/-- What a trace identifies at execution, derived from the recorded transition
    and the machine's approval and completion checks. -/
def PriorApproval (entries : List (ServerTransition f p)) (now : Time) (a : AuthClaims f)
    (job : Job f) (actual : Option (Call f)) (api : Interface f) : Prop :=
  ∃ (entry : ServerTransition f p) (approval : Approval f),
    entry ∈ entries ∧ entry.stamp.now.toNat ≤ now.toNat ∧
    approval ∈ (entry.before.person.tick entry.stamp.now).approvals.rows ∧
    approval.status = some .approve ∧ approval.challenge.r3 = some job.document.reference ∧
    approval.operation = job.call.operation ∧ a.common.exp ≤ approval.presentedExpiry ∧
    ∀ call ∈ actual, api.sameParameters call job.document.call

theorem ServerHistory.approved_poll (history : ServerHistory api initial entries final)
    (entry : ServerTransition f p) (present : entry ∈ entries) (req : Request f) (pending : Name)
    (token : Jwt f) (expiresIn : Nat) (audit : Option Audit)
    (event : entry.event = .deliver (.person req)) (poll : req.body = .personPoll pending)
    (reply : entry.reply = some (.person (.issued token expiresIn audit))) :
    ApprovedPoll p api (entry.before.person.tick entry.stamp.now) entry.stamp req pending
      entry.after.person token expiresIn audit := by
  have step := history.transition entry present
  simp only [Servers.step, event, reply] at step
  split at step
  · contradiction
  · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq, ServerReply.person.injEq] at step
    have issued := congrArg Servers.person step.1
    exact person_poll_issuance_refines p api entry.before.person entry.after.person entry.stamp
      req pending token expiresIn audit poll
        (Prod.ext (by simpa using issued) step.2)

theorem ServerHistory.bind_approval (history : ServerHistory api initial entries final)
    (resource : Resource f p) (now : Time) (req : Request f) (token : Jwt f)
    (a : AuthClaims f) (g : Grant) (job : Job f) (actual : Option (Call f))
    (origin : GrantOrigin entries token)
    (clock : final.now.toNat ≤ now.toNat)
    (verified : validateResourceCredential p api resource now req token = .ok (.auth a))
    (grant : a.grant = some g) (allowed : CompletionAllowed api a g job actual) :
    PriorApproval entries now a job actual api := by
  obtain ⟨entry, poll, pending, expiresIn, audit, present, event, body, reply⟩ := origin
  have issued := history.approved_poll entry present poll pending token expiresIn audit event body reply
  obtain ⟨approval, member, approved, reference, operation, expiry, parameters⟩ :=
    approval_binds_completed_call p api (entry.before.person.tick entry.stamp.now) entry.after.person
      entry.stamp poll pending token expiresIn audit resource now req a g job actual issued verified
      grant allowed
  exact ⟨entry, approval, present, Nat.le_trans (history.time entry present) clock,
    member, approved, reference, operation, expiry, parameters⟩

/-- Fresh 202 completion in a finite history uses an earlier approval and
    marks the grant used in the same transition. -/
theorem held_execution_has_prior_approval (history : ServerHistory api initial entries final)
    (after : Resource f p) (s : Stamp) (req : Request f) (pending value : Name)
    (poll : req.body = .resourcePoll pending)
    (clock : final.now.toNat ≤ s.now.toNat)
    (origin : ∀ token, jwtKey req = .ok token → GrantOrigin entries token)
    (executed : final.resource.step p api s req = (after, .result (.executed value))) :
    ∃ (a : AuthClaims f) (job : Job f),
      PriorApproval entries s.now a job none api ∧ value = api.execute job.call ∧
      usedGrant after.jobs a.common.ref = true := by
  obtain ⟨token, a, g, _, job, key, verified, grant, _, _, _, _, allowed, _, _, _, result, spent, _⟩ :=
    held_poll_execution_refines p api final.resource after s req pending value poll executed
  exact ⟨a, job, history.bind_approval _ s.now req token a g job none
    (origin token key) clock verified grant allowed, result, spent⟩

/-- Fresh 401 execution checks the retry parameters against the proposal
    identified in an earlier approval and marks the grant used. -/
theorem retried_execution_has_prior_approval (history : ServerHistory api initial entries final)
    (after : Resource f p) (s : Stamp) (req : Request f) (call : Call f)
    (token : Jwt f) (a : AuthClaims f) (g : Grant) (value : Name)
    (invoke : req.body = .invoke call) (key : jwtKey req = .ok token)
    (verified : validateResourceCredential p api (final.resource.tick s.now) s.now req token =
      .ok (.auth a))
    (grant : a.grant = some g) (perCall : p.classReference ≠ some g.reference)
    (origin : GrantOrigin entries token)
    (clock : final.now.toNat ≤ s.now.toNat)
    (executed : final.resource.step p api s req = (after, .result (.executed value))) :
    ∃ job : Job f, PriorApproval entries s.now a job (some call) api ∧ value = api.execute call ∧
      usedGrant after.jobs a.common.ref = true := by
  obtain ⟨_, job, _, _, _, allowed, _, _, _, result, spent, _⟩ :=
    retried_call_execution_refines p api final.resource after s req call token a g value invoke
      key verified grant perCall executed
  exact ⟨job, history.bind_approval _ s.now req token a g job (some call) origin clock
    verified grant allowed, result, spent⟩

/-- A successful fetch authenticates the designated PS and selects either
    the stored proposal or a validated copy of the configured class document. -/
theorem signed_fetch_refines (p : Profile) (api : Interface f)
    (before after : Resource f p) (s : Stamp) (req : Request f) (uri : Name)
    (document : Document f) (fetch : req.body = .fetch uri)
    (served : before.step p api s req = (after, .document document)) :
    checkServer p api s.now req .person .optional = .ok p.personServer ∧
      after = before.tick s.now ∧
      (match (before.tick s.now).jobs.find (fun row => row.document.reference.uri == uri) with
      | some job => document = job.document.toDocument
      | none => ∃ reference, p.classReference = some reference ∧ reference.uri = uri ∧
          api.loadDocument reference = some document ∧ checkDocument api reference document = .ok ()) := by
  let live := before.tick s.now
  have action : resourceAction p api live s req = .ok (after, .document document) := by
    change (match resourceAction p api live s req with
      | .ok reply => reply
      | .error error => (live, .failed error)) = (after, .document document) at served
    cases outcome : resourceAction p api live s req with
    | error reason => simp [outcome] at served
    | ok reply => exact congrArg Except.ok (by simpa only [outcome] using served)
  simp only [resourceAction, resourceActionScanning, unmetered_visit_then, unmetered_except,
    fetch] at action
  split at action
  · contradiction
  · split at action
    · contradiction
    · cases authenticated : checkServer p api s.now req .person .optional with
      | error reason => simp [authenticated, bind, Except.bind] at action
      | ok issuer =>
        simp only [authenticated, bind, Except.bind] at action
        split at action
        · contradiction
        · rename_i entitled
          have actual : issuer = p.personServer := by simpa using entitled
          constructor
          · rw [actual]
          · change after = live ∧ _
            cases selected : live.jobs.find (fun row => row.document.reference.uri == uri) with
            | some job =>
              have payload : live = after ∧ job.document.toDocument = document := by
                simpa [selected, pure, Except.pure] using action
              exact ⟨payload.1.symm, payload.2.symm⟩
            | none =>
              simp only [selected] at action
              cases configured : p.classReference with
              | none => simp [configured, throw, throwThe, MonadExceptOf.throw] at action
              | some ref =>
                simp only [configured] at action
                by_cases path : ref.uri = uri
                · cases loaded : api.loadDocument ref with
                  | none => simp [path, loaded, throw, throwThe, MonadExceptOf.throw] at action
                  | some doc =>
                    cases verified : checkDocument api ref doc with
                    | error reason => simp [path, loaded, verified] at action
                    | ok success =>
                      cases success
                      simp [path, loaded, verified, pure, Except.pure] at action
                      obtain ⟨rfl, rfl⟩ := action
                      exact ⟨rfl, ref, rfl, path, loaded, verified⟩
                · simp [path, throw, throwThe, MonadExceptOf.throw] at action

theorem signed_fetch_serves_stored_proposal (p : Profile) (api : Interface f)
    (before after : Resource f p) (s : Stamp) (req : Request f) (uri : Name)
    (job : Job f) (document : Document f) (fetch : req.body = .fetch uri)
    (selected : (before.tick s.now).jobs.find (fun row => row.document.reference.uri == uri) =
      some job)
    (served : before.step p api s req = (after, .document document)) :
    checkServer p api s.now req .person .optional = .ok p.personServer ∧
      after = before.tick s.now ∧ document = job.document.toDocument := by
  simpa only [selected] using signed_fetch_refines p api before after s req uri document fetch served

end AAuth

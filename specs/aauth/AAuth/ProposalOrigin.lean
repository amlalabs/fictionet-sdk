module

public import AAuth.Origin

@[expose] public section

namespace AAuth

/-- The consent row retains the exact parsed proposal and bytes returned by the
    document adapter, together with the challenge that selected them. -/
def Approval.Loaded (api : Interface f) (approval : Approval f) : Prop :=
  approval.challenge.r3 = some approval.proposal.reference ∧
    api.loadDocument approval.proposal.reference = some approval.proposal.toDocument ∧
    api.validDocument approval.proposal.toDocument

theorem make_grant_checks_document (p : Profile) (api : Interface f) (ref : R3Ref)
    (doc : Document f) (grant : Grant) (valid : makeGrant p api ref doc = .ok grant) :
    doc.reference = ref ∧ api.validDocument doc := by
  simp only [makeGrant, bind, Except.bind] at valid
  have checked : checkDocument api ref doc = .ok () := by
    cases h : checkDocument api ref doc with
    | error reason => simp [h] at valid
    | ok result => cases result; rfl
  unfold checkDocument at checked
  split at checked
  · contradiction
  · rename_i passed
    simpa using passed

private theorem issuance_is_not_pending (p : Profile) (api : Interface f) (s : Stamp)
    (agent : AgentClaims) (challenge : ResourceClaims f) (expiry : Time) (grant : Option Grant)
    (poll : Pending) : issueAuth p api s agent challenge expiry grant ≠ .ok (.pending poll) := by
  cases live : isLive s.now (grantExpiry s agent expiry) <;>
    simp [issueAuth, live, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem person_issue_stores_loaded_proposal (p : Profile) (api : Interface f)
    (before after : PersonServer f p) (s : Stamp) (req : Request f) (issue : Issue f)
    (poll : Pending) (body : req.body = .issue issue)
    (pending : before.step p api s req = (after, .pending poll)) :
    ∃ approval, after.approvals.rows = approval :: (before.tick s.now).approvals.rows ∧
      approval.pending = poll.location ∧ approval.status = none ∧ approval.Loaded api := by
  let live := before.tick s.now
  have accepted : personAction p api live s req = .ok (after, .pending poll) := by
    change (match personAction p api live s req with
      | .ok reply => reply
      | .error error => (live, .failed error)) = (after, .pending poll) at pending
    cases action : personAction p api live s req with
    | error reason => simp [action] at pending
    | ok result => exact congrArg Except.ok (by simpa only [action] using pending)
  simp only [personAction, body] at accepted
  split at accepted
  · contradiction
  simp only [personIssue, bind, Except.bind] at accepted
  cases context : issueContext p api live s req issue with
  | error reason => simp [context] at accepted
  | ok values =>
    obtain ⟨agent, challenge, parent⟩ := values
    simp only [context] at accepted
    cases reference : challenge.r3 with
    | none =>
      simp only [reference] at accepted
      cases issuance : issueAuth p api s agent challenge parent.common.exp none with
      | error reason => simp [issuance] at accepted
      | ok reply =>
        simp only [issuance, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at accepted
        exact (issuance_is_not_pending p api s agent challenge parent.common.exp none poll
          (issuance.trans (congrArg Except.ok accepted.2))).elim
    | some ref =>
      simp only [reference] at accepted
      cases fetched : api.loadDocument ref with
      | none => simp [fetched, throw, throwThe, MonadExceptOf.throw] at accepted
      | some doc =>
        simp only [fetched] at accepted
        cases allowed : makeGrant p api ref doc with
        | error reason => simp [allowed] at accepted
        | ok grant =>
          simp only [allowed] at accepted
          cases description : doc.description with
          | «class» source =>
            simp only [description] at accepted
            split at accepted
            · contradiction
            cases issuance : issueAuth p api s agent challenge parent.common.exp (some grant) with
            | error reason => simp [issuance] at accepted
            | ok reply =>
              simp only [issuance, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at accepted
              exact (issuance_is_not_pending p api s agent challenge parent.common.exp (some grant) poll
                (issuance.trans (congrArg Except.ok accepted.2))).elim
          | release _ _ => simp [description, throw, throwThe, MonadExceptOf.throw] at accepted
          | proposal call =>
            simp only [description] at accepted
            split at accepted
            · contradiction
            cases parent with
            | person claims => simp [throw, throwThe, MonadExceptOf.throw] at accepted
            | auth auth =>
              cases original : auth.grant with
              | none => simp [original, throw, throwThe, MonadExceptOf.throw] at accepted
              | some prior =>
                simp only [original] at accepted
                split at accepted
                · contradiction
                split at accepted
                · contradiction
                simp only [Table.add] at accepted
                split at accepted
                · contradiction
                · rename_i _ updated inserted
                  split at inserted
                  · have sameTable := Except.ok.inj inserted
                    subst updated
                    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
                      PersonReply.pending.injEq] at accepted
                    obtain ⟨rfl, rfl⟩ := accepted
                    obtain ⟨sameReference, validDoc⟩ := make_grant_checks_document p api ref doc grant allowed
                    have snapshot : (Proposal.toDocument ⟨doc.reference, doc.bytes, call⟩) = doc := by
                      cases doc
                      simp_all [Proposal.toDocument]
                    refine ⟨_, rfl, rfl, rfl, ?_⟩
                    refine ⟨reference.trans (congrArg some sameReference.symm), ?_, ?_⟩
                    · change api.loadDocument doc.reference = some (Proposal.toDocument ⟨_, _, _⟩)
                      rw [snapshot, sameReference]
                      exact fetched
                    · simpa only [snapshot] using validDoc
                  · contradiction

theorem tick_keeps_loaded_proposals (api : Interface f) (before : PersonServer f p) (now : Time)
    (loaded : ∀ row ∈ before.approvals.rows, row.Loaded api) :
    ∀ row ∈ (before.tick now).approvals.rows, row.Loaded api := by
  intro row retained
  exact loaded row (List.mem_filter.mp retained).1

theorem decision_keeps_loaded_proposals (api : Interface f) (before : PersonServer f p)
    (now : Time) (pending : Name) (decision : Decision)
    (loaded : ∀ row ∈ before.approvals.rows, row.Loaded api) :
    ∀ row ∈ (before.decide now pending decision).approvals.rows, row.Loaded api := by
  have live := tick_keeps_loaded_proposals api before now loaded
  simp only [PersonServer.decide]
  split
  · rename_i row selected
    split
    · exact live
    · intro retained present
      obtain ⟨old, member, eq⟩ := List.mem_map.mp present
      split at eq
      · subst retained
        exact live row (List.mem_of_find?_eq_some selected)
      · exact eq ▸ live old member
  · exact live

/-- At the fetch boundary the adapter must deliver the authenticated reply
    associated with this reference and invocation. The approval and resource
    then agree on the exact bytes and parsed parameters, even if some other
    document has the same digest. -/
theorem approval_matches_signed_fetch (p : Profile) (api : Interface f)
    (before after : Resource f p) (s : Stamp) (req : Request f) (uri : Name)
    (job : Job f) (document : Document f) (approval : Approval f)
    (fetch : req.body = .fetch uri)
    (selected : (before.tick s.now).jobs.find (fun row => row.document.reference.uri == uri) =
      some job)
    (served : before.step p api s req = (after, .document document))
    (loaded : approval.Loaded api)
    (reference : approval.proposal.reference = job.document.reference)
    (delivered : api.loadDocument job.document.reference = some document) :
    checkServer p api s.now req .person .optional = .ok p.personServer ∧
      approval.proposal = job.document := by
  obtain ⟨authenticated, _, snapshot⟩ :=
    signed_fetch_serves_stored_proposal p api before after s req uri job document fetch selected served
  have same : approval.proposal.toDocument = job.document.toDocument := by
    rw [← snapshot]
    exact Option.some.inj
      (loaded.2.1.symm.trans (by simpa only [reference] using delivered))
  refine ⟨authenticated, ?_⟩
  generalize approval.proposal = approved at same ⊢
  generalize job.document = held at same ⊢
  cases approved
  cases held
  simpa [Proposal.toDocument] using same

end AAuth

module

public import AAuth.Origin

@[expose] public section

namespace AAuth

/- States no RFC rule: history relation used by the proofs; states no rule of its own. -/
/-- The consent row retains the exact parsed proposal and bytes returned by the
    document adapter, together with the challenge that selected them. -/
def Approval.Loaded (api : Interface f) (approval : Approval f) : Prop :=
  approval.challenge.r3 = some approval.proposal.reference ∧
    api.loadDocument approval.proposal.reference = some approval.proposal.toDocument ∧
    api.validDocument approval.proposal.toDocument

theorem make_grant_checks_document (p : Profile) (api : Interface f) (ref : R3Ref)
    (doc : Document f) (grant : Grant) (valid : makeGrant p api ref doc = .ok grant) :
    doc.reference = ref ∧ api.validDocument doc := by
  simp only [makeGrant, makeGrantScanning, unmetered_except, bind, Except.bind] at valid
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

private theorem person_issue_approval_effect (p : Profile) (api : Interface f)
    (live after : PersonServer f p) (s : Stamp) (req : Request f) (issue : Issue f)
    (reply : PersonReply f) (accepted : personIssue p api live s req issue = .ok (after, reply)) :
    (after.approvals.rows = live.approvals.rows ∧ ∀ poll, reply ≠ .pending poll) ∨
    (∃ approval poll, reply = .pending poll ∧ after.approvals.rows = approval :: live.approvals.rows ∧
      approval.pending = poll.location ∧ approval.status = none ∧ approval.Loaded api) := by
  simp only [personIssue, personIssueScanning, unmetered_visits, unmetered_except,
    context_unmetered, grant_unmetered, bind, Except.bind] at accepted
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
      | ok granted =>
        simp only [issuance, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at accepted
        obtain ⟨rfl, rfl⟩ := accepted
        exact .inl ⟨rfl, fun poll same =>
          issuance_is_not_pending p api s agent challenge parent.common.exp none poll
            (issuance.trans (congrArg Except.ok same))⟩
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
            | ok granted =>
              simp only [issuance, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at accepted
              obtain ⟨rfl, rfl⟩ := accepted
              exact .inl ⟨rfl, fun poll same =>
                issuance_is_not_pending p api s agent challenge parent.common.exp (some grant) poll
                  (issuance.trans (congrArg Except.ok same))⟩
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
                    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at accepted
                    obtain ⟨rfl, rfl⟩ := accepted
                    obtain ⟨sameReference, validDoc⟩ := make_grant_checks_document p api ref doc grant allowed
                    have snapshot : (Proposal.toDocument ⟨doc.reference, doc.bytes, call⟩) = doc := by
                      cases doc
                      simp_all [Proposal.toDocument]
                    refine .inr ⟨_, _, rfl, rfl, rfl, rfl, ?_⟩
                    refine ⟨reference.trans (congrArg some sameReference.symm), ?_, ?_⟩
                    · change api.loadDocument doc.reference = some (Proposal.toDocument ⟨_, _, _⟩)
                      rw [snapshot, sameReference]
                      exact fetched
                    · simpa only [snapshot] using validDoc
                  · contradiction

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
  simp only [personAction, personActionScanning, issue_unmetered, body] at accepted
  split at accepted
  · contradiction
  cases person_issue_approval_effect p api live after s req issue (.pending poll) accepted with
  | inl unchanged => exact (unchanged.2 poll rfl).elim
  | inr inserted =>
    obtain ⟨approval, pending, same, rows, location, status, loaded⟩ := inserted
    cases same
    exact ⟨approval, rows, location, status, loaded⟩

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

private theorem poll_keeps_approval_rows (p : Profile) (api : Interface f)
    (before after : PersonServer f p) (s : Stamp) (req : Request f) (pending : Name)
    (reply : PersonReply f)
    (accepted : pollApproval p api before s req pending = .ok (after, reply)) :
    ∀ row ∈ after.approvals.rows, row ∈ before.approvals.rows := by
  let remaining := before.approvals.keep fun row => row.pending != pending
  have filtered (rows : after.approvals = remaining) :
      ∀ row ∈ after.approvals.rows, row ∈ before.approvals.rows := by
    intro row present
    rw [rows] at present
    exact (List.mem_filter.mp present).1
  simp only [pollApproval, pollApprovalScanning, unmetered_visits, unmetered_except,
    agent_credential_unmetered, bind, Except.bind] at accepted
  split at accepted
  · contradiction
  cases authenticated : validatePersonServerAgent p api before s.now req .optional with
  | error reason => simp [authenticated] at accepted
  | ok agent =>
    simp only [authenticated] at accepted
    cases selected : before.approvals.find (fun row => row.pending == pending) with
    | none => simp [selected, throw, throwThe, MonadExceptOf.throw] at accepted
    | some approval =>
      simp only [selected] at accepted
      split at accepted
      · contradiction
      split at accepted
      · exact filtered ((congrArg PersonServer.approvals
          (congrArg Prod.fst (Except.ok.inj accepted))).symm)
      split at accepted
      · exact filtered ((congrArg PersonServer.approvals
          (congrArg Prod.fst (Except.ok.inj accepted))).symm)
      split at accepted
      · exact filtered ((congrArg PersonServer.approvals
          (congrArg Prod.fst (Except.ok.inj accepted))).symm)
      cases decided : approval.status with
      | none =>
        simp only [decided, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at accepted
        obtain ⟨rfl, _⟩ := accepted
        exact fun _ present => present
      | some decision =>
        cases decision with
        | deny =>
          simp only [decided, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at accepted
          exact filtered ((congrArg PersonServer.approvals accepted.1).symm)
        | approve =>
          simp only [decided] at accepted
          split at accepted
          · exact filtered ((congrArg PersonServer.approvals
              (congrArg Prod.fst (Except.ok.inj accepted))).symm)
          cases reference : approval.challenge.r3 with
          | none => simp [reference, throw, throwThe, MonadExceptOf.throw] at accepted
          | some ref =>
            simp only [reference] at accepted
            cases issued : issueAuth p api s agent approval.challenge approval.presentedExpiry
                (some ⟨ref, ⟨approval.operation.vocabulary, [approval.operation.id]⟩, none⟩) with
            | error reason => simp [issued] at accepted
            | ok result =>
              simp only [issued, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at accepted
              exact filtered ((congrArg PersonServer.approvals accepted.1).symm)

private theorem revocation_keeps_loaded_proposals (p : Profile) (api : Interface f)
    (before after : PersonServer f p) (now : Time) (req : Request f) (notice : Revocation)
    (accepted : receivePersonServerRevocation p api before now req notice = .ok after)
    (loaded : ∀ row ∈ before.approvals.rows, row.Loaded api) :
    ∀ row ∈ after.approvals.rows, row.Loaded api := by
  simp only [receivePersonServerRevocation, receivePersonServerRevocationScanning,
    revocation_unmetered, bind, Except.bind] at accepted
  cases endpoint : p.personRevokeEndpoint with
  | none => simp [endpoint, throw, throwThe, MonadExceptOf.throw] at accepted
  | some target =>
    simp only [endpoint] at accepted
    cases signed : req.signature with
    | none => simp [signed, throw, throwThe, MonadExceptOf.throw] at accepted
    | some input =>
      simp only [signed] at accepted
      cases key : input.key with
      | jwt | unsupported => simp [key, throw, throwThe, MonadExceptOf.throw] at accepted
      | server id metadata kid =>
        cases metadata <;>
          simp [key, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at accepted
        all_goals
          split at accepted
          · contradiction
          · have rows := (congrArg (fun ps => ps.approvals.rows) (Except.ok.inj accepted)).symm
            intro row present
            rw [rows] at present
            obtain ⟨old, member, rfl⟩ := List.mem_map.mp present
            dsimp only [Approval.withdraw]
            split <;> exact loaded old member

theorem person_step_keeps_loaded_proposals (p : Profile) (api : Interface f)
    (before : PersonServer f p) (s : Stamp) (req : Request f)
    (loaded : ∀ row ∈ before.approvals.rows, row.Loaded api) :
    ∀ row ∈ (before.step p api s req).1.approvals.rows, row.Loaded api := by
  let live := before.tick s.now
  have liveLoaded := tick_keeps_loaded_proposals api before s.now loaded
  change ∀ row ∈ (match personAction p api live s req with
    | .ok reply => reply
    | .error error => (live, .failed error)).1.approvals.rows, row.Loaded api
  cases action : personAction p api live s req with
  | error reason => exact liveLoaded
  | ok transitioned =>
    obtain ⟨after, reply⟩ := transitioned
    simp only [personAction, personActionScanning, poll_unmetered, issue_unmetered,
    person_revocation_unmetered] at action
    split at action
    · contradiction
    cases body : req.body <;> simp only [body, bind, Except.bind] at action
    case issue issue =>
      cases person_issue_approval_effect p api live after s req issue reply action with
      | inl unchanged => simpa only [unchanged.1] using liveLoaded
      | inr inserted =>
        obtain ⟨approval, _, _, rows, _, _, checked⟩ := inserted
        intro row present
        rw [rows] at present
        rcases List.mem_cons.mp present with rfl | later
        · exact checked
        · exact liveLoaded _ later
    case personPoll pending =>
      exact fun row present =>
        liveLoaded row (poll_keeps_approval_rows p api live after s req pending reply action row present)
    case revoke notice =>
      split at action
      · contradiction
      · rename_i updated updatedBy
        have same : updated = after := congrArg Prod.fst (Except.ok.inj action)
        subst after
        exact revocation_keeps_loaded_proposals p api live updated s.now req notice updatedBy liveLoaded
    all_goals contradiction

private theorem proposal_of_equal_document {left right : Proposal f}
    (same : left.toDocument = right.toDocument) : left = right := by
  cases left
  cases right
  simpa [Proposal.toDocument] using same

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
  exact ⟨authenticated, proposal_of_equal_document same⟩

/-- With the synchronous typed transport, every attempt to load a selected
    proposal goes through the authenticated fetch endpoint. A PS approval
    for that reference retains the resource's exact proposal. -/
theorem person_issue_stores_signed_proposal (p : Profile) (api : Interface f)
    (resource : Resource f p) (before after : PersonServer f p) (s : Stamp)
    (sign : Time → Request f → Option (SignatureInput f))
    (req : Request f) (issue : Issue f) (poll : Pending) (body : req.body = .issue issue)
    (pending : before.step p (api.withResourceFetch p resource s.now sign) s req =
      (after, .pending poll)) :
    ∃ approval, after.approvals.rows = approval :: (before.tick s.now).approvals.rows ∧
      approval.pending = poll.location ∧ approval.status = none ∧
      checkServer p api s.now (documentFetchRequest p s.now sign approval.proposal.reference)
        .person .optional = .ok p.personServer ∧
      ∀ job,
        (resource.tick s.now).jobs.find (fun row =>
          row.document.reference.uri == approval.proposal.reference.uri) = some job →
        approval.proposal = job.document := by
  obtain ⟨approval, rows, location, status, loaded⟩ :=
    person_issue_stores_loaded_proposal p _ before after s req issue poll body pending
  refine ⟨approval, rows, location, status, ?_⟩
  let fetch := documentFetchRequest p s.now sign approval.proposal.reference
  let fetchStamp : Stamp := ⟨s.now, 0, 0, 0⟩
  have fromResource : (match (resource.step p api fetchStamp fetch).2 with
    | .document document => some document
    | _ => none) = some approval.proposal.toDocument := loaded.2.1
  cases reply : resource.step p api fetchStamp fetch with
  | mk next result =>
    cases result <;> simp only [reply, Option.some.injEq, reduceCtorEq] at fromResource
    case document returned =>
      obtain ⟨authenticated, _, snapshot⟩ :=
        signed_fetch_refines p api resource next fetchStamp fetch
          approval.proposal.reference.uri returned rfl reply
      refine ⟨authenticated, fun job selected => proposal_of_equal_document ?_⟩
      have equality : returned = job.document.toDocument := by
        simpa only [show fetchStamp.now = s.now from rfl, selected] using snapshot
      exact fromResource.symm.trans equality

private theorem server_step_preserves_loaded (api : Interface f) (entry : ServerTransition f p)
    (step : entry.before.step p api entry.stamp entry.event = .ok (entry.after, entry.reply))
    (loaded : ∀ row ∈ entry.before.person.approvals.rows, row.Loaded api) :
    ∀ row ∈ entry.after.person.approvals.rows, row.Loaded api := by
  simp only [Servers.step] at step
  split at step
  · contradiction
  · split at step
    · have person : entry.after.person = entry.before.person.tick entry.stamp.now :=
        (congrArg (fun pair => (Prod.fst pair).person) (Except.ok.inj step)).symm
      rw [person]
      exact tick_keeps_loaded_proposals api entry.before.person entry.stamp.now loaded
    · rename_i req _
      have person : entry.after.person = (entry.before.person.step p api entry.stamp req).1 :=
        (congrArg (fun pair => (Prod.fst pair).person) (Except.ok.inj step)).symm
      rw [person]
      exact person_step_keeps_loaded_proposals p api entry.before.person entry.stamp req loaded
    · rename_i pending decision _
      have person : entry.after.person = entry.before.person.decide entry.stamp.now pending decision :=
        (congrArg (fun pair => (Prod.fst pair).person) (Except.ok.inj step)).symm
      rw [person]
      exact decision_keeps_loaded_proposals api entry.before.person entry.stamp.now pending decision loaded
    · have person : entry.after.person = entry.before.person.tick entry.stamp.now :=
        (congrArg (fun pair => (Prod.fst pair).person) (Except.ok.inj step)).symm
      rw [person]
      exact tick_keeps_loaded_proposals api entry.before.person entry.stamp.now loaded

variable {f : Formats} {p : Profile} {api : Interface f} {initial final : Servers f p}
variable {entries : List (ServerTransition f p)}

theorem ServerHistory.loaded_at (history : ServerHistory api initial entries final)
    (loaded : ∀ row ∈ initial.person.approvals.rows, row.Loaded api)
    (entry : ServerTransition f p) (present : entry ∈ entries) :
    ∀ row ∈ (entry.before.person.tick entry.stamp.now).approvals.rows, row.Loaded api := by
  induction history with
  | empty => simp at present
  | deliver first rest last step _ ih =>
    rcases List.mem_cons.mp present with same | later
    · subst entry
      exact tick_keeps_loaded_proposals api first.before.person first.stamp.now loaded
    · exact ih (server_step_preserves_loaded api first step loaded) later

/- States no RFC rule: history relation used by the proofs; states no rule of its own. -/
/-- A wire adapter matches the PS's document load to the signed resource
    reply for this particular invocation. The resource-selected snapshot is
    stated explicitly so a reused URI or digest cannot stand in for it. -/
def ProposalFetchOrigin (api : Interface f) (entries : List (ServerTransition f p))
    (job : Job f) : Prop :=
  ∃ (entry : ServerTransition f p) (request : Request f) (document : Document f),
    entry ∈ entries ∧ entry.event = .deliver (.resource request) ∧
    request.body = .fetch job.document.reference.uri ∧
    (entry.before.resource.tick entry.stamp.now).jobs.find (fun row =>
      row.document.reference.uri == job.document.reference.uri) = some job ∧
    entry.reply = some (.resource (.document document)) ∧
    api.loadDocument job.document.reference = some document

theorem prior_approval_identifies_exact_proposal (history : ServerHistory api initial entries final)
    (loaded : ∀ row ∈ initial.person.approvals.rows, row.Loaded api)
    (now : Time) (a : AuthClaims f) (job : Job f) (retry : Option (Call f))
    (approval : PriorApproval entries now a job retry api)
    (fetch : ProposalFetchOrigin api entries job) :
    ∃ (entry : ServerTransition f p) (row : Approval f),
      entry ∈ entries ∧ entry.stamp.now.toNat ≤ now.toNat ∧
      row ∈ (entry.before.person.tick entry.stamp.now).approvals.rows ∧
      row.status = some .approve ∧ row.proposal = job.document ∧
      ∀ actual ∈ retry, api.sameParameters actual row.proposal.call := by
  obtain ⟨issued, row, issuedMember, time, rowMember, approved, reference, _, _, parameters⟩ :=
    approval
  obtain ⟨served, request, document, servedMember, event, body, selected, reply, delivered⟩ := fetch
  have rowLoaded := history.loaded_at loaded issued issuedMember row rowMember
  have refMatches := Option.some.inj (rowLoaded.1.symm.trans reference)
  have step := history.transition served servedMember
  simp only [Servers.step, event, reply] at step
  split at step
  · contradiction
  · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq, ServerReply.resource.injEq] at step
    have replied : served.before.resource.step p api served.stamp request =
        (served.after.resource, .document document) :=
      Prod.ext (congrArg Servers.resource step.1) step.2
    have same := (approval_matches_signed_fetch p api served.before.resource served.after.resource
      served.stamp request job.document.reference.uri job document row body selected replied rowLoaded
      refMatches delivered).2
    exact ⟨issued, row, issuedMember, time, rowMember, approved, same, by simpa only [same] using parameters⟩

end AAuth

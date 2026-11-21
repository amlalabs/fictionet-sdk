module

public import AAuth.Work

@[expose] public section

namespace AAuth

variable {f : Formats} {p : Profile}

private theorem except_bind (value : Except Error α) (next : α → Except Error β) :
    (value >>= next) = value.bind next := rfl

private theorem except_map (value : Except Error α) (next : α → β) :
    (next <$> value) = value.map next := rfl

private theorem except_pure (value : α) : (pure value : Except Error α) = .ok value := rfl

private theorem except_throw (reason : Error) : (throw reason : Except Error α) = .error reason := rfl

attribute [local simp] except_bind except_map except_pure except_throw Except.bind Except.map

private theorem remember_subject_result (r : Resource f p) (identity : Identity) :
    (rememberSubjectScanning r identity : Charged _).result = rememberSubject r identity := by
  simp only [rememberSubject, rememberSubjectScanning, Charged.result_bind, Charged.result_visit,
    Charged.result_ite, Charged.result_pure, Charged.result_except]
  rfl

private theorem record_revocation_result (api : Interface f) (rows : Table Revoked p.limits.entries)
    (now : Time) (req : Request f) (notice : Revocation) (target : Target)
    (issuer : Name) (metadata : Metadata) :
    (recordRevocationScanning p api rows now req notice target issuer metadata : Charged _).result =
      recordRevocation p api rows now req notice target issuer metadata := by
  simp only [recordRevocation, recordRevocationScanning, Charged.result_bind, Charged.result_visit,
    Charged.result_ite, Charged.result_pure, Charged.result_throw, Charged.result_except]
  rfl

private theorem consume_result (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (envelope : f.Jose) (job : Job f) (retry : Option (Call f)) :
    (consumeScanning p api r s a envelope job retry : Charged _).result = consume p api r s a envelope job retry := by
  cases status : job.status <;>
    simp only [consume, consumeScanning, status, Charged.result_bind, Charged.result_visit,
      Charged.result_ite, Charged.result_pure, Charged.result_throw] <;> rfl

private theorem credential_result (api : Interface f) (r : Resource f p) (now : Time)
    (req : Request f) (token : Jwt f) :
    (validateResourceCredentialScanning p api r now req token : Charged _).result =
      validateResourceCredential p api r now req token := by
  cases claims : token.claims <;>
    simp only [validateResourceCredential, validateResourceCredentialScanning, claims,
      Charged.result_bind, Charged.result_visit, Charged.result_ite, Charged.result_pure,
      Charged.result_throw, Charged.result_except] <;> rfl

private theorem complete_result (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (envelope : f.Jose) (g : Grant) (job : Job f) (retry : Option (Call f)) :
    (completeScanning p api r s a envelope g job retry : Charged _).result = complete p api r s a envelope g job retry := by
  simp only [complete, completeScanning, Charged.result_bind, Charged.result_visit,
    Charged.result_except, consume_result]
  rfl

private theorem remember_subject_visits (r : Resource f p) (identity : Identity) :
    (rememberSubjectScanning r identity : Charged _).visits ≤ 2 * p.limits.entries := by
  have bounded := r.subjects.bounded
  simp [rememberSubjectScanning, Charged.visits_bind]
  repeat' first | omega | split

private theorem record_revocation_visits (api : Interface f) (rows : Table Revoked p.limits.entries)
    (now : Time) (req : Request f) (notice : Revocation) (target : Target)
    (issuer : Name) (metadata : Metadata) :
    (recordRevocationScanning p api rows now req notice target issuer metadata : Charged _).visits ≤
      httpRequestVisitBound p.limits.components + 2 * p.limits.entries := by
  have bounded := rows.bounded
  simp [recordRevocationScanning, Charged.visits_bind]
  repeat' first | omega | split

private theorem consume_visits (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (envelope : f.Jose) (job : Job f) (retry : Option (Call f)) :
    (consumeScanning p api r s a envelope job retry : Charged _).visits ≤ 2 * p.limits.entries := by
  have bounded := r.jobs.bounded
  cases status : job.status <;> simp [consumeScanning, status, Charged.visits_bind]
  all_goals repeat' first | omega | split

private theorem credential_visits (api : Interface f) (r : Resource f p) (now : Time)
    (req : Request f) (token : Jwt f) :
    (validateResourceCredentialScanning p api r now req token : Charged _).visits ≤
      httpRequestVisitBound p.limits.components + p.limits.entries := by
  have bounded := r.revoked.bounded
  cases claims : token.claims <;>
    simp [validateResourceCredentialScanning, claims, Charged.visits_bind]
  all_goals repeat' first | omega | split

private theorem complete_visits (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (envelope : f.Jose) (g : Grant) (job : Job f) (retry : Option (Call f))
    (admitted : grantBound p g) :
    (completeScanning p api r s a envelope g job retry : Charged _).visits ≤
      p.limits.operations + 3 * p.limits.entries := by
  have granted := admitted.1
  change g.granted.operations.length ≤ p.limits.operations at granted
  have bounded := r.revoked.bounded
  have consumed := consume_visits api r s a envelope job retry
  simp [completeScanning, Charged.visits_bind]
  repeat' first | omega | split

private theorem add_proposal_result (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (call : Call f) (delivery : Delivery) :
    (addProposalScanning p api r s a call delivery : Charged _).result =
      addProposal p api r s a call delivery := by
  cases doc : api.createProposal call with
  | none => simp [addProposal, addProposalScanning, doc]
  | some document =>
    cases kind : document.description <;>
      simp [addProposal, addProposalScanning, doc, kind] <;> rfl

private theorem add_proposal_visits (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (call : Call f) (delivery : Delivery) :
    (addProposalScanning p api r s a call delivery : Charged _).visits ≤ 2 * p.limits.entries := by
  have bounded := r.jobs.bounded
  simp [addProposalScanning]
  repeat' first | omega | (split <;> (try simp [Charged.visits_bind]))

private theorem receive_revocation_result (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) (notice : Revocation) :
    (receiveRevocationScanning p api r s req notice : Charged _).result =
      receiveRevocation p api r s req notice := by
  simp [receiveRevocation, receiveRevocationScanning, record_revocation_result]
  rfl

private theorem receive_revocation_visits (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) (notice : Revocation) :
    (receiveRevocationScanning p api r s req notice : Charged _).visits ≤
      httpRequestVisitBound p.limits.components + 2 * p.limits.entries := by
  have bounded := record_revocation_visits api r.revoked s.now req notice p.revokeEndpoint p.personServer .person
  simp [receiveRevocationScanning, Charged.visits_bind]
  repeat' first | omega | split

private theorem requested_operations_visits (p : Profile) (api : Interface f) (ops : OperationSet) :
    (checkRequestedOperationsScanning p api ops : Charged Unit).visits ≤
      2 * (p.limits.operations + 1) + 2 * narrowingVisitBound p.limits.operations := by
  simp [checkRequestedOperationsScanning, Charged.visits_bind]
  repeat' first | omega | (split <;> (try simp [Charged.visits_bind]))

private theorem authorize_visits (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) (requested : Option OperationSet) (scope : Option f.Scope)
    (account : Option Name) :
    (authorizeResourceScanning p api r s req requested scope account : Charged _).visits ≤
      httpRequestVisitBound p.limits.components + 3 * p.limits.entries +
        2 * (p.limits.operations + 1) + 2 * narrowingVisitBound p.limits.operations := by
  cases requested <;> simp [authorizeResourceScanning, Charged.visits_bind]
  all_goals
    repeat' first
      | omega
      | (solve | grind only [credential_visits, remember_subject_visits, requested_operations_visits])
      | (split <;> (try simp [Charged.visits_bind]))

private theorem agent_credential_visits (api : Interface f) (ps : PersonServer f p)
    (now : Time) (req : Request f) (body : BodyCoverage) :
    (validatePersonServerAgentScanning p api ps now req body : Charged _).visits ≤
      httpRequestVisitBound p.limits.components + p.limits.entries := by
  have bounded := ps.revoked.bounded
  simp [validatePersonServerAgentScanning, Charged.visits_bind]
  repeat' first | omega | split

private theorem grant_visits (api : Interface f) (reference : R3Ref) (d : Document f) :
    (makeGrantScanning p api reference d : Charged _).visits ≤
      3 * (p.limits.operations + 1) + 2 * narrowingVisitBound p.limits.operations := by
  cases description : d.description <;> simp [makeGrantScanning, description, Charged.visits_bind]
  all_goals repeat' first | omega | split

private theorem issue_context_visits (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (issue : Issue f) :
    (issueContextScanning p api ps s req issue : Charged _).visits ≤
      httpRequestVisitBound p.limits.components + 2 * p.limits.entries := by
  have auth := agent_credential_visits api ps s.now req .mandatory
  have bounded := ps.revoked.bounded
  simp [issueContextScanning, Charged.visits_bind]
  repeat' first | omega | (split <;> (try simp [Charged.visits_bind]))

/- States no RFC rule: work bound of the model. -/
/-- Local list visits for a routed request, before the scheduler and role expiry
    scans. Parser, cryptographic, policy and operation callbacks have separate costs. -/
def requestVisitBound (p : Profile) : Nat :=
  httpRequestVisitBound p.limits.components + 7 * p.limits.entries +
    6 * (p.limits.operations + 1) + 2 * narrowingVisitBound p.limits.operations

private theorem poll_visits (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (pending : Name) :
    (pollApprovalScanning p api ps s req pending : Charged _).visits ≤
      httpRequestVisitBound p.limits.components + 4 * p.limits.entries := by
  have credential := agent_credential_visits api ps s.now req .optional
  have approvals := ps.approvals.bounded
  have revoked := ps.revoked.bounded
  simp [pollApprovalScanning, Charged.visits_bind]
  repeat' first | omega | (split <;> (try simp [Charged.visits_bind]))

private theorem person_issue_visits (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (issue : Issue f) :
    (personIssueScanning p api ps s req issue : Charged _).visits ≤ requestVisitBound p := by
  have context := issue_context_visits api ps s req issue
  have approvals := ps.approvals.bounded
  simp [personIssueScanning, Charged.visits_bind, requestVisitBound]
  repeat' first
    | omega
    | (solve | grind only [grant_visits])
    | (split <;> (try simp [Charged.visits_bind]))

private theorem person_revocation_visits (api : Interface f) (ps : PersonServer f p) (now : Time)
    (req : Request f) (notice : Revocation) :
    (receivePersonServerRevocationScanning p api ps now req notice : Charged _).visits ≤
      httpRequestVisitBound p.limits.components + 3 * p.limits.entries := by
  have approvals := ps.approvals.bounded
  simp [receivePersonServerRevocationScanning]
  repeat' first
    | omega
    | (solve | grind only [record_revocation_visits])
    | (split <;> (try simp [Charged.visits_bind]))

private theorem person_action_visits (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) :
    (personActionScanning p api ps s req : Charged _).visits ≤ requestVisitBound p := by
  cases body : req.body <;> simp [personActionScanning, body]
  all_goals
    repeat' first
      | omega
      | (solve | grind only [person_issue_visits, poll_visits, person_revocation_visits, requestVisitBound])
      | (split <;> (try simp [Charged.visits_bind]))

private theorem resource_action_visits (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) :
    (resourceActionScanning p api r s req : Charged _).visits ≤ requestVisitBound p := by
  have jobs := r.jobs.bounded
  cases body : req.body <;> simp [resourceActionScanning, body, Charged.visits_bind, requestVisitBound]
  all_goals
    repeat' first
      | omega
      | (solve | grind only [credential_visits, remember_subject_visits, receive_revocation_visits,
          authorize_visits, add_proposal_visits, complete_visits, Table.bounded])
      | (split <;> (try simp [Charged.visits_bind]))

private theorem agent_credential_result (api : Interface f) (ps : PersonServer f p)
    (now : Time) (req : Request f) (body : BodyCoverage) :
    (validatePersonServerAgentScanning p api ps now req body : Charged _).result =
      validatePersonServerAgent p api ps now req body := by
  simp [validatePersonServerAgent, validatePersonServerAgentScanning]

private theorem grant_result (api : Interface f) (reference : R3Ref) (d : Document f) :
    (makeGrantScanning p api reference d : Charged _).result = makeGrant p api reference d := by
  cases description : d.description <;> simp [makeGrant, makeGrantScanning, description] <;> rfl

private theorem issue_context_result (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (issue : Issue f) :
    (issueContextScanning p api ps s req issue : Charged _).result = issueContext p api ps s req issue := by
  simp [issueContext, issueContextScanning, agent_credential_result, agent_credential_unmetered]
  repeat' first | rfl | (split <;> (try simp_all))

private theorem poll_result (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (pending : Name) :
    (pollApprovalScanning p api ps s req pending : Charged _).result = pollApproval p api ps s req pending := by
  simp [pollApproval, pollApprovalScanning, agent_credential_result, agent_credential_unmetered]
  repeat' first | rfl | (split <;> (try simp_all))

private theorem person_revocation_result (api : Interface f) (ps : PersonServer f p) (now : Time)
    (req : Request f) (notice : Revocation) :
    (receivePersonServerRevocationScanning p api ps now req notice : Charged _).result =
      receivePersonServerRevocation p api ps now req notice := by
  cases endpoint : p.personRevokeEndpoint <;> cases signature : req.signature <;>
    simp [receivePersonServerRevocation, receivePersonServerRevocationScanning, endpoint, signature]
  all_goals
    repeat' first | rfl | (split <;> (try simp_all [record_revocation_result, revocation_unmetered]))

private theorem person_issue_result (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (issue : Issue f) :
    (personIssueScanning p api ps s req issue : Charged _).result = personIssue p api ps s req issue := by
  simp [personIssue, personIssueScanning, issue_context_result, context_unmetered]
  repeat' first | rfl | (split <;> (try simp_all [grant_result, grant_unmetered]))

private theorem person_action_result (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) :
    (personActionScanning p api ps s req : Charged _).result = personAction p api ps s req := by
  cases body : req.body <;>
    simp [personAction, personActionScanning, body, poll_result, poll_unmetered, person_issue_result,
      issue_unmetered, person_revocation_result, person_revocation_unmetered] <;> rfl

private theorem requested_operations_result (p : Profile) (api : Interface f) (ops : OperationSet) :
    (checkRequestedOperationsScanning p api ops : Charged Unit).result =
      (checkRequestedOperationsScanning p api ops : Except Error Unit) := by
  simp [checkRequestedOperationsScanning]
  repeat' first | rfl | (split <;> (try simp_all))

private theorem authorize_result (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) (requested : Option OperationSet) (scope : Option f.Scope)
    (account : Option Name) :
    (authorizeResourceScanning p api r s req requested scope account : Charged _).result =
      authorizeResource p api r s req requested scope account := by
  cases requested <;>
    simp [authorizeResource, authorizeResourceScanning, credential_result, credential_unmetered]
  all_goals
    repeat' first | rfl | (split <;> (try simp_all [remember_subject_result, subject_unmetered,
      requested_operations_result]))

private theorem resource_action_result (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) :
    (resourceActionScanning p api r s req : Charged _).result = resourceAction p api r s req := by
  cases body : req.body <;>
    simp [resourceAction, resourceActionScanning, body, receive_revocation_result, authorize_result,
      credential_result, credential_unmetered]
  all_goals
    repeat' first | rfl | (split <;> (try simp_all [remember_subject_result, subject_unmetered,
      complete_result, complete_unmetered, add_proposal_result]))

/- States no RFC rule: work bound of the model. -/
def Resource.stepWithWork (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) : (Resource f p × ResourceReply f) × Nat :=
  let live := r.tick s.now
  let charged : Charged _ := resourceActionScanning p api live s req
  let reply := match charged.result with
    | .ok reply => reply
    | .error reason => (live, .failed reason)
  (reply, r.jobs.rows.length + r.revoked.rows.length + charged.visits)

/- States no RFC rule: work bound of the model. -/
def PersonServer.stepWithWork (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) : (PersonServer f p × PersonReply f) × Nat :=
  let live := ps.tick s.now
  let charged : Charged _ := personActionScanning p api live s req
  let reply := match charged.result with
    | .ok reply => reply
    | .error reason => (live, .failed reason)
  (reply, ps.approvals.rows.length + ps.revoked.rows.length + charged.visits)

theorem resource_step_work (api : Interface f) (r : Resource f p) (s : Stamp) (req : Request f) :
    (r.stepWithWork p api s req).1 = r.step p api s req ∧
      (r.stepWithWork p api s req).2 ≤ 2 * p.limits.entries + requestVisitBound p := by
  constructor
  · simp [Resource.stepWithWork, Resource.step, resource_action_result] <;> rfl
  · have jobs := r.jobs.bounded
    have revoked := r.revoked.bounded
    have action := resource_action_visits api (r.tick s.now) s req
    simp only [Resource.stepWithWork]
    omega

theorem person_step_work (api : Interface f) (ps : PersonServer f p) (s : Stamp) (req : Request f) :
    (ps.stepWithWork p api s req).1 = ps.step p api s req ∧
      (ps.stepWithWork p api s req).2 ≤ 2 * p.limits.entries + requestVisitBound p := by
  constructor
  · simp [PersonServer.stepWithWork, PersonServer.step, person_action_result] <;> rfl
  · have approvals := ps.approvals.bounded
    have revoked := ps.revoked.bounded
    have action := person_action_visits api (ps.tick s.now) s req
    simp only [PersonServer.stepWithWork]
    omega

/- States no RFC rule: work bound of the model. -/
/-- Charge each scan reached by the transition, including expiry scans and scans
    before a logical error. The charge for a reached short-circuit traversal may
    use its full length or admitted cap. -/
def Servers.stepWithWork (p : Profile) (api : Interface f) (servers : Servers f p)
    (s : Stamp) (event : ServerEvent f) :
    Except Error (Servers f p × Option (ServerReply f)) × Nat :=
  if s.now.toNat < servers.now.toNat then (.error .clockSkew, 0)
  else
    let live := servers.tick s.now
    let expiry := servers.tickVisits s.now
    match event with
    | .deliver (.resource req) =>
      let ((resource, reply), visits) := servers.resource.stepWithWork p api s req
      (.ok ({ live with resource }, some (.resource reply)), expiry + visits)
    | .deliver (.person req) =>
      let ((person, reply), visits) := servers.person.stepWithWork p api s req
      (.ok ({ live with person }, some (.person reply)), expiry + visits)
    | .decide pending decision =>
      let (person, visits) := servers.person.decideWithWork s.now pending decision
      (.ok ({ live with person }, none), expiry + visits)
    | .tick => (.ok (live, none), expiry)

theorem charged_step_bound (api : Interface f) (servers : Servers f p) (s : Stamp)
    (event : ServerEvent f) :
    (servers.stepWithWork p api s event).1 = servers.step p api s event ∧
      (servers.stepWithWork p api s event).2 ≤ 6 * p.limits.entries + requestVisitBound p := by
  by_cases back : s.now.toNat < servers.now.toNat
  · simp [Servers.stepWithWork, Servers.step, back]
  have clock := Nat.le_of_not_gt back
  have expiry := (tick_visits_bounded p api servers s clock).2.2.2.2.2
  cases event with
  | tick => simp [Servers.stepWithWork, Servers.step, back]; omega
  | decide pending decision =>
    obtain ⟨state, visits⟩ := decision_work_bound servers.person s.now pending decision
    simp [Servers.stepWithWork, Servers.step, back, state]
    unfold requestVisitBound
    omega
  | deliver message =>
    cases message with
    | resource req =>
      obtain ⟨state, visits⟩ := resource_step_work api servers.resource s req
      simp [Servers.stepWithWork, Servers.step, back, state]
      omega
    | person req =>
      obtain ⟨state, visits⟩ := person_step_work api servers.person s req
      simp [Servers.stepWithWork, Servers.step, back, state]
      omega

end AAuth

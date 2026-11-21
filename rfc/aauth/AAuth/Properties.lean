module

public import AAuth.Examples
public import AAuth.Wire
import all AAuth.Examples
import all AAuth.Trace
import all AAuth.Machines
import all AAuth.Agent

/-!
# Properties of the AAuth specification by itself

The specification is three deterministic machines (`Resource.step`,
`PersonServer.step`, the agent functions) over an `Interface` of typed
verification inputs, driven by `Servers.step`. An implementation meets it by
being equal to the step functions. This file proves, with no engine:

* Satisfiable. The end-to-end flow of `AAuth.Examples` does real work: the
  agent calls the resource, is challenged, asks the person server, waits
  for the person's approval, receives the auth token and the resource
  executes the call (`satisfiable`).
* The do-nothing behaviours fail. A resource that answers every request with
  a failure, and a person server that does, never let the flow deliver a
  result (`idleResource_never_executes`, `idlePersonServer_never_executes`),
  so neither equals the specification (`idleResource_differs`,
  `idlePersonServer_differs`).
* Never stuck. At any time not before the servers' clock, every event is
  taken (`servers_never_stuck`); the agent can always abandon an exchange
  (`AgentState.cancel`).
* Liveness. Under the timers the drafts assume (a tick at every later time
  is taken: `tick_can_advance`), a pending approval whose deadline has
  passed is retired, and so are held jobs and revocation records past
  their times (`approval_retired`, `job_retired`, `revoked_retired`). The
  premise holds: the example flow has a pending approval
  (`flow_has_pending_approval`).
-/

public section

namespace AAuth.Properties

open AAuth AAuth.Examples

/-! ## Satisfiable -/

/-- The flow of `AAuth.Examples` delivers the executed call, with the person
server holding the request until the person approves (202) and with the
resource answering 401 first. -/
theorem satisfiable : execute .hold202 = .ok (.executed 72) ∧ execute .retry401 = .ok (.executed 72) :=
  ⟨held_call_executes, retried_call_executes⟩

/-! ## The do-nothing behaviours -/

/-- The example flow with the resource's step given. -/
def executeWith (step : Resource fixture profile → Stamp → Request fixture →
    Resource fixture profile × ResourceReply fixture) (delivery : Delivery) : Except Error Result := do
  let p ← prepare delivery
  let (_, reply) := step p.resourceState ⟨27, 0, 0, 0⟩ p.request
  let (.complete result, none) ← agentResourceReply profile interface (config sender) 27 p.agentState reply
    | throw .invalidInput
  return result

private theorem executeWith_spec (delivery : Delivery) :
    executeWith (Resource.step profile interface) delivery = execute delivery := rfl

/-- A resource that answers every request with a failure. -/
def idleResource (r : Resource fixture profile) (_ : Stamp) (_ : Request fixture) :
    Resource fixture profile × ResourceReply fixture :=
  (r, .failed .invalidInput)

private theorem agentResourceReply_failed (state : AgentState fixture) (error : Error) :
    ∀ result, agentResourceReply profile interface (config sender) 27 state (.failed error) ≠
      .ok result := by
  intro result h
  unfold agentResourceReply at h
  split at h <;> simp_all [throw, throwThe, MonadExceptOf.throw]

theorem idleResource_never_executes (delivery : Delivery) (result : Result) :
    executeWith idleResource delivery ≠ .ok result := by
  unfold executeWith
  cases prepared : prepare delivery with
  | error e => simp [bind, Except.bind]
  | ok p =>
    simp only [bind, Except.bind, idleResource]
    cases replied : agentResourceReply profile interface (config sender) 27 p.agentState
        (.failed .invalidInput) with
    | error e => simp
    | ok value => exact absurd replied (agentResourceReply_failed _ _ _)

/-- The resource that never answers with anything but a failure is not the
specification's resource. -/
theorem idleResource_differs : idleResource ≠ Resource.step profile interface := by
  intro same
  have := idleResource_never_executes .hold202 (.executed 72)
  rw [same, executeWith_spec] at this
  exact this held_call_executes

/-- The example flow's preparation with the person server's step given. -/
def prepareWith (step : Interface fixture → PersonServer fixture profile → Stamp → Request fixture →
    PersonServer fixture profile × PersonReply fixture) (delivery : Delivery) : Except Error Prepared := do
  let (resourceState, awaitPerson, issue) ← beginPerCall delivery interface
  let (personState, pending) :=
    step (withResourceFetch resourceState 21 interface) {} ⟨21, 0, 110, 132⟩ issue
  let (waitPerson, none) ← agentPersonReply profile interface (config sender) 22 awaitPerson pending
    | throw .invalidInput
  let (afterPoll, some (.person poll)) ← agentPoll (config sender) 24 waitPerson
    | throw .invalidInput
  let approved := personState.decide 23 132 .approve
  let (_, issued) := step interface approved ⟨24, 133, 110, 0⟩ poll
  let .issued grant _ (some audit) := issued | throw .missingGrant
  if audit.reference ≠ callRef then throw .invalidDocument
  let (next, outbound) ← agentPersonReply profile interface (config sender) 25 afterPoll issued
  match next, outbound with
  | state, some (.resource request) => return ⟨resourceState, grant, request, state⟩
  | state, none =>
    let (completionState, some (.resource request)) ← agentPoll (config sender) 27 state
      | throw .invalidInput
    return ⟨resourceState, grant, request, completionState⟩
  | _, _ => throw .invalidInput

private theorem prepareWith_spec (delivery : Delivery) :
    prepareWith (fun api => PersonServer.step profile api) delivery = prepare delivery := rfl

/-- A person server that answers every request with a failure. -/
def idlePersonServer (_ : Interface fixture) (ps : PersonServer fixture profile) (_ : Stamp)
    (_ : Request fixture) : PersonServer fixture profile × PersonReply fixture :=
  (ps, .failed .invalidInput)

theorem idlePersonServer_never_prepares (delivery : Delivery) (prepared : Prepared) :
    prepareWith idlePersonServer delivery ≠ .ok prepared := by
  unfold prepareWith
  cases begun : beginPerCall delivery interface with
  | error e => simp [bind, Except.bind]
  | ok value =>
    obtain ⟨resourceState, awaitPerson, issue⟩ := value
    simp only [bind, Except.bind, idlePersonServer]
    cases replied : agentPersonReply profile interface (config sender) 22 awaitPerson
        (.failed .invalidInput) with
    | error e => simp
    | ok value =>
      exfalso
      unfold agentPersonReply at replied
      split at replied <;> simp_all [throw, throwThe, MonadExceptOf.throw]

/-- With the idle person server the flow never delivers a result. -/
theorem idlePersonServer_never_executes (delivery : Delivery) (result : Result) :
    (do
      let p ← prepareWith idlePersonServer delivery
      let (_, reply) := Resource.step profile interface p.resourceState ⟨27, 0, 0, 0⟩ p.request
      let (.complete result, none) ←
          agentResourceReply profile interface (config sender) 27 p.agentState reply
        | throw .invalidInput
      return result : Except Error Result) ≠ .ok result := by
  cases prepared : prepareWith idlePersonServer delivery with
  | error e => simp [bind, Except.bind]
  | ok p => exact absurd prepared (idlePersonServer_never_prepares _ _)

/-- The person server that never answers with anything but a failure is
not the specification's person server. -/
theorem idlePersonServer_differs :
    idlePersonServer ≠ fun api => PersonServer.step profile api := by
  intro same
  have := idlePersonServer_never_executes .hold202 (.executed 72)
  rw [same] at this
  apply this
  have := held_call_executes
  unfold execute at this
  rw [← prepareWith_spec] at this
  exact this

/-! ## Never stuck -/

/-- Every event is taken at any time not before the servers' clock: the only
refusal of `Servers.step` is a clock that runs backwards. -/
theorem servers_never_stuck (p : Profile) (api : Interface f) (servers : Servers f p) (stamp : Stamp)
    (event : ServerEvent f) (forward : servers.now.toNat ≤ stamp.now.toNat) :
    ∃ next reply, servers.step p api stamp event = .ok (next, reply) := by
  unfold Servers.step
  simp only [show ¬ (stamp.now.toNat < servers.now.toNat) from Nat.not_lt_of_ge forward, ↓reduceIte]
  cases event with
  | deliver message => cases message <;> exact ⟨_, _, rfl⟩
  | decide pending decision => exact ⟨_, _, rfl⟩
  | tick => exact ⟨_, _, rfl⟩

/-! ## Liveness under timers -/

/-- A tick at time `now` keeps only approvals whose deadline is after
`now`. -/
theorem tick_keeps_live (ps : PersonServer f p) (now : Time) :
    ∀ approval ∈ (ps.tick now).approvals.rows, now.toNat < approval.deadline.toNat := by
  intro approval member
  simp only [PersonServer.tick, Table.keep, List.mem_filter] at member
  simpa [isLive] using member.2

/-- A pending approval is retired once a timer fires at or after its
deadline. -/
theorem approval_retired (p : Profile) (api : Interface f) (servers : Servers f p) (time : Time)
    (forward : servers.now.toNat ≤ time.toNat) (approval : Approval f)
    (due : approval.deadline.toNat ≤ time.toNat) :
    servers.step p api ⟨time, 0, 0, 0⟩ .tick = .ok (servers.tick time, none) ∧
      approval ∉ (servers.tick time).person.approvals.rows := by
  refine ⟨tick_can_advance p api servers time forward, fun member => ?_⟩
  have := tick_keeps_live servers.person time approval member
  omega

/-- A held job is retired once a timer fires at or after both its parent
token's expiry and its retention time. -/
theorem job_retired (r : Resource f p) (now : Time) (job : Job f)
    (expired : job.parentExpiry.toNat ≤ now.toNat)
    (retained : ∀ a b c retention d, job.status = .completed a b c retention d →
      retention.toNat < now.toNat) :
    job ∉ (r.tick now).jobs.rows := by
  intro member
  simp only [Resource.tick, Table.keep, List.mem_filter] at member
  have kept := member.2
  unfold Job.retainedAt at kept
  split at kept
  · simp [isLive] at kept; omega
  · simp [isLive] at kept; omega
  · rename_i a b c retention d status
    have := retained a b c retention d status
    simp [isLive] at kept
    omega

/-- A revocation record is dropped once a timer fires after its time. -/
theorem revoked_retired (r : Resource f p) (now : Time) (row : Revoked)
    (over : row.untilTime < now.toNat) : row ∉ (r.tick now).revoked.rows := by
  intro member
  simp only [Resource.tick, Table.keep, List.mem_filter] at member
  have := member.2
  simp [Revoked.retainedAt] at this
  omega

/-- The premise of `approval_retired` holds: the example flow's person
server holds a pending approval after the agent's request. -/
theorem flow_has_pending_approval :
    (match beginPerCall .hold202 interface with
      | .ok (resourceState, _, issue) =>
        ((PersonServer.step profile (withResourceFetch resourceState 21 interface) {} ⟨21, 0, 110, 132⟩
          issue).1.approvals.rows.isEmpty)
      | .error _ => true) = false := by
  rfl

end AAuth.Properties

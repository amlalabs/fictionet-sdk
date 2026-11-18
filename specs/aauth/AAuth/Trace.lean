module

public import AAuth.Agent

@[expose] public section

namespace AAuth

inductive ServerReply (f : Formats) where
  | resource (reply : ResourceReply f)
  | person (reply : PersonReply f)

structure Servers (f : Formats) (p : Profile) where
  now : Time := 0
  resource : Resource f p := {}
  person : PersonServer f p := {}

inductive ServerEvent (f : Formats) where
  | deliver (message : AgentOutbound f)
  | decide (pending : Name) (decision : Decision)
  | tick

def Servers.tick (servers : Servers f p) (now : Time) : Servers f p :=
  ⟨now, servers.resource.tick now, servers.person.tick now⟩

/-- A regressive timestamp is an input error, distinct from peer protocol failure.
    The environment's schedule is a finite list of events, including local timer events. -/
def Servers.step (p : Profile) (api : Interface f) (servers : Servers f p) (stamp : Stamp)
    (event : ServerEvent f) : Except Error (Servers f p × Option (ServerReply f)) :=
  if stamp.now.toNat < servers.now.toNat then .error .clockSkew
  else
    let live := servers.tick stamp.now
    match event with
    | .deliver (.resource req) =>
      let (state, reply) := servers.resource.step p api stamp req
      .ok ({live with resource := state}, some (.resource reply))
    | .deliver (.person req) =>
      let (state, reply) := servers.person.step p api stamp req
      .ok ({live with person := state}, some (.person reply))
    | .decide pending decision =>
      .ok ({live with person := servers.person.decide stamp.now pending decision}, none)
    | .tick => .ok (live, none)

def Servers.run (p : Profile) (api : Interface f) :
    Servers f p → List (Stamp × ServerEvent f) → Except Error (Servers f p)
  | servers, [] => .ok servers
  | servers, (stamp, event) :: tail => do
    let (next, _) ← servers.step p api stamp event
    Servers.run p api next tail

/-- The agent transport consumes replies of either role through its public entry points. -/
def receiveReply (p : Profile) (api : Interface f) (cfg : AgentConfig f) (now : Time)
    (state : AgentState f) (reply : ServerReply f) :
    Except Error (AgentState f × Option (AgentOutbound f)) :=
  match reply with
  | .resource r => agentResourceReply p api cfg now state r
  | .person r => agentPersonReply p api cfg now state r

/-- Abandoning a local exchange releases the agent slot even if a peer is silent.
    The server's held invocation and consent records follow their own deadlines. -/
def AgentState.cancel (_state : AgentState f) : AgentState f := .idle

def Servers.slots (servers : Servers f p) : Nat :=
  servers.resource.jobs.rows.length + servers.resource.revoked.rows.length +
    servers.resource.subjects.rows.length + servers.person.approvals.rows.length +
    servers.person.revoked.rows.length

theorem server_slot_bound (servers : Servers f p) :
    servers.slots ≤ 5 * p.limits.entries := by
  have jobs := servers.resource.jobs.bounded
  have resourceRevoked := servers.resource.revoked.bounded
  have subjects := servers.resource.subjects.bounded
  have approvals := servers.person.approvals.bounded
  have personRevoked := servers.person.revoked.bounded
  unfold Servers.slots
  omega

theorem finite_run_memory_bound (p : Profile) (api : Interface f) (initial final : Servers f p)
    (inputs : List (Stamp × ServerEvent f)) (_h : Servers.run p api initial inputs = .ok final) :
    final.slots ≤ 5 * p.limits.entries := server_slot_bound final

theorem tick_enabled (p : Profile) (api : Interface f) (servers : Servers f p) :
    servers.step p api ⟨servers.now, 0, 0, 0⟩ .tick =
      .ok (servers.tick servers.now, none) := by
  simp [Servers.step]

theorem tick_can_advance (p : Profile) (api : Interface f) (servers : Servers f p)
    (time : Time) (h : servers.now.toNat ≤ time.toNat) :
    servers.step p api ⟨time, 0, 0, 0⟩ .tick = .ok (servers.tick time, none) := by
  simp [Servers.step, Nat.not_lt_of_ge h]

theorem resource_delivery_agrees (p : Profile) (api : Interface f) (servers : Servers f p)
    (s : Stamp) (req : Request f) (h : servers.now.toNat ≤ s.now.toNat) :
    ∃ next reply, servers.step p api s (.deliver (.resource req)) =
      .ok (next, some (.resource reply)) := by
  simp only [Servers.step, Nat.not_lt_of_ge h, ite_false]
  exact ⟨_, _, rfl⟩

theorem person_delivery_agrees (p : Profile) (api : Interface f) (servers : Servers f p)
    (s : Stamp) (req : Request f) (h : servers.now.toNat ≤ s.now.toNat) :
    ∃ next reply, servers.step p api s (.deliver (.person req)) =
      .ok (next, some (.person reply)) := by
  simp only [Servers.step, Nat.not_lt_of_ge h, ite_false]
  exact ⟨_, _, rfl⟩

theorem scheduling_never_rewinds (p : Profile) (api : Interface f) (servers next : Servers f p)
    (s : Stamp) (event : ServerEvent f) (reply : Option (ServerReply f))
    (h : servers.step p api s event = .ok (next, reply)) :
    servers.now.toNat ≤ next.now.toNat := by
  unfold Servers.step at h
  split at h
  · contradiction
  · rename_i forward
    have clock : servers.now.toNat ≤ s.now.toNat := Nat.le_of_not_gt forward
    cases event with
    | tick =>
      simp at h
      rw [← h.1]
      exact clock
    | decide pending decision =>
      simp at h
      rw [← h.1]
      exact clock
    | deliver message =>
      cases message <;> simp at h <;> rw [← h.1] <;> exact clock

/-- The number of operation identifiers in untrusted parsed input. Other atomic
    fields are bounded handles. Opaque adapter work is accounted separately. -/
def grantUnits (g : Grant) : Nat :=
  g.granted.operations.length + (g.perCall.map fun ops => ops.operations.length).getD 0

def jwtUnits (token : Jwt f) : Nat :=
  match token.claims with
  | .auth a => (a.grant.map grantUnits).getD 0
  | _ => 0

def requestUnits (req : Request f) : Nat :=
  let signature := req.signature.map fun s =>
    s.covered.length + match s.key with
      | .jwt token => jwtUnits token
      | _ => 0
  let body := match req.body with
    | .issue e => jwtUnits e.challenge + jwtUnits e.presented
    | .authorizeOperations operations .. => operations.operations.length
    | _ => 0
  signature.getD 0 + body

def eventUnits : ServerEvent f → Nat
  | .deliver (.resource request) | .deliver (.person request) => requestUnits request
  | _ => 0

/-- Structural scan allowance per scheduled event. A unit is a local row or list
    inspection. The fixed allowance covers scalar checks; nested membership checks
    can scan one bounded operation set per candidate or the HTTP input per component.
    Callbacks and the physical wire representation have their own bounds. -/
def Servers.work (servers : Servers f p) (event : ServerEvent f) : Nat :=
  32 + 8 * servers.slots + (p.limits.components + 12) * eventUnits event +
    8 * (p.limits.operations + 1) * (p.limits.operations + 1)

/-- Annotated entry point for a scheduled transition. The annotation is an
    upper charge, independent of early exit, for local structural processing. -/
def Servers.stepWithWork (p : Profile) (api : Interface f) (servers : Servers f p)
    (s : Stamp) (event : ServerEvent f) :
    Except Error (Servers f p × Option (ServerReply f)) × Nat :=
  (servers.step p api s event, servers.work event)

theorem work_bound (servers : Servers f p) (event : ServerEvent f) :
    servers.work event ≤ 32 + 40 * p.limits.entries +
      (p.limits.components + 12) * eventUnits event +
      8 * (p.limits.operations + 1) * (p.limits.operations + 1) := by
  have h := Nat.mul_le_mul_left 8 (server_slot_bound servers)
  unfold Servers.work
  omega

theorem charged_step_bound (p : Profile) (api : Interface f) (servers : Servers f p)
    (s : Stamp) (event : ServerEvent f) :
    (servers.stepWithWork p api s event).2 ≤ 32 + 40 * p.limits.entries +
      (p.limits.components + 12) * eventUnits event +
      8 * (p.limits.operations + 1) * (p.limits.operations + 1) :=
  work_bound servers event

/-- Count the predicates inspected by the table find used by both server roles. -/
def findWithWork (predicate : α → Bool) : List α → Option α × Nat
  | [] => (none, 0)
  | row :: tail =>
    if predicate row then (some row, 1)
    else let (found, work) := findWithWork predicate tail
         (found, work + 1)

theorem find_work_refines_table (table : Table α n) (predicate : α → Bool) :
    (findWithWork predicate table.rows).1 = table.find predicate ∧
      (findWithWork predicate table.rows).2 ≤ n := by
  have scan (rows : List α) :
      (findWithWork predicate rows).1 = rows.find? predicate ∧
        (findWithWork predicate rows).2 ≤ rows.length := by
    induction rows with
    | nil => simp [findWithWork]
    | cons row tail ih =>
      cases yes : predicate row <;>
        simp [findWithWork, yes, ih.1, ih.2]
  exact ⟨(scan table.rows).1, Nat.le_trans (scan table.rows).2 table.bounded⟩

theorem expired_approval_leaves_queue (ps : PersonServer f p) (approval : Approval f)
    (now : Time) (expired : approval.deadline.toNat ≤ now.toNat) :
    approval ∉ (ps.tick now).approvals.rows := by
  simp [PersonServer.tick, Table.keep, List.mem_filter, isLive, Nat.not_lt_of_ge expired]

theorem expired_waiting_job_leaves_queue (r : Resource f p) (job : Job f) (now : Time)
    (waiting : job.status = .waiting) (expired : job.parentExpiry.toNat ≤ now.toNat) :
    job ∉ (r.tick now).jobs.rows := by
  simp [Resource.tick, Table.keep, List.mem_filter, Job.retainedAt, waiting, isLive,
    Nat.not_lt_of_ge expired]

end AAuth
